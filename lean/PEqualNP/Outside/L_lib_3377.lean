import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3377

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev W (n : ℕ) := Fin n → Bool

private def leavesFn {n : ℕ} (S : Finset (Fin n)) : Multiset (W n → Bool) :=
  S.val.map (fun i => fun x : W n => x i)

private def treeP {n : ℕ} (s : Multiset (W n → Bool)) (h : W n → Bool) : Prop :=
  ∀ M : Multiset (W n → Bool) → (W n → Bool) → Prop,
    (∀ g, M {g} g) →
    (∀ a b u v, M a u → M b v →
      M (a + b) (fun x => u x && v x) ∧ M (a + b) (fun x => u x || v x)) →
    M s h

private def stree {n : ℕ} (s : Multiset (Bool × (W n → Bool))) (h : W n → Bool) : Prop :=
  ∀ M : Multiset (Bool × (W n → Bool)) → (W n → Bool) → Prop,
    (∀ (b : Bool) (g : W n → Bool), M {(b, g)} (fun x => xor b (g x))) →
    (∀ a b u v, M a u → M b v →
      M (a + b) (fun x => u x && v x) ∧ M (a + b) (fun x => u x || v x)) →
    M s h

private lemma xor_not_left (b c : Bool) : xor (!b) c = !(xor b c) := by
  cases b <;> cases c <;> rfl

private lemma xor_false_left (c : Bool) : xor false c = c := by
  cases c <;> rfl

private lemma xor_true_left (c : Bool) : xor true c = !c := by
  cases c <;> rfl

private lemma stree_neg {n : ℕ} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) : stree (s.map fun p => (!p.1, p.2)) (fun x => !(h x)) := by
  apply hs (fun s' h' => stree (s'.map fun p => (!p.1, p.2)) (fun x => !(h' x)))
  · intro b g M hL _
    simpa [xor_not_left] using hL (!b) g
  · intro a b u v hu hv
    constructor
    · intro M hL hS
      have h1 := hu M hL hS
      have h2 := hv M hL hS
      simpa [Multiset.map_add, Bool.not_and] using (hS _ _ _ _ h1 h2).2
    · intro M hL hS
      have h1 := hu M hL hS
      have h2 := hv M hL hS
      simpa [Multiset.map_add, Bool.not_or] using (hS _ _ _ _ h1 h2).1

private lemma stree_all_pos {n : ℕ} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) (hpos : ∀ p ∈ s, p.1 = false) : treeP (s.map Prod.snd) h := by
  have hgen : (∀ p ∈ s, p.1 = false) → treeP (s.map Prod.snd) h := by
    apply hs (fun s' h' => (∀ p ∈ s', p.1 = false) → treeP (s'.map Prod.snd) h')
    · intro b g hp
      have hb : b = false := hp (b, g) (Multiset.mem_singleton_self _)
      subst hb
      intro M hL _
      simpa [xor_false_left] using hL g
    · intro a b u v hu hv
      constructor
      · intro hp M hL hS
        have ha := hu (fun p hp' => hp p (Multiset.mem_add.mpr (Or.inl hp'))) M hL hS
        have hb := hv (fun p hp' => hp p (Multiset.mem_add.mpr (Or.inr hp'))) M hL hS
        simpa [Multiset.map_add] using (hS _ _ _ _ ha hb).1
      · intro hp M hL hS
        have ha := hu (fun p hp' => hp p (Multiset.mem_add.mpr (Or.inl hp'))) M hL hS
        have hb := hv (fun p hp' => hp p (Multiset.mem_add.mpr (Or.inr hp'))) M hL hS
        simpa [Multiset.map_add] using (hS _ _ _ _ ha hb).2
  exact hgen hpos

private lemma stree_subst {n : ℕ} {s c : Multiset (Bool × (W n → Bool))} {u h : W n → Bool}
    {sg : Bool} (hc : stree c u) (hs : stree s h) :
    ∀ a, s = a + {(sg, u)} →
      stree (a + if sg then c.map (fun p => (!p.1, p.2)) else c) h := by
  have hc' : stree (if sg then c.map (fun p => (!p.1, p.2)) else c) (fun x => xor sg (u x)) := by
    cases sg
    · simpa [xor_false_left] using hc
    · simpa [xor_true_left] using stree_neg hc
  have hgen : stree s h ∧ ∀ a, s = a + {(sg, u)} →
      stree (a + if sg then c.map (fun p => (!p.1, p.2)) else c) h := by
    apply hs (fun s' h' => stree s' h' ∧ ∀ a, s' = a + {(sg, u)} →
      stree (a + if sg then c.map (fun p => (!p.1, p.2)) else c) h')
    · intro b g
      refine ⟨fun M hL _ => hL b g, fun a ha => ?_⟩
      have hcard := congrArg Multiset.card ha
      simp only [Multiset.card_singleton, Multiset.card_add] at hcard
      have ha0 : a = 0 := Multiset.card_eq_zero.mp (by omega)
      subst ha0
      simp only [zero_add] at ha ⊢
      have hbg : (b, g) = (sg, u) := Multiset.singleton_inj.mp ha
      rcases Prod.mk.inj hbg with ⟨rfl, rfl⟩
      exact hc'
    · intro s1 s2 u1 u2 ⟨hs1, hu1⟩ ⟨hs2, hu2⟩
      have hstep : ∀ (fn : Bool → Bool → Bool) (isOr : Bool)
          (hfn : ∀ {M : Multiset (Bool × (W n → Bool)) → (W n → Bool) → Prop},
            (∀ a b x y, M a x → M b y → M (a + b) (fun w => x w && y w) ∧ M (a + b) (fun w => x w || y w)) →
            ∀ a b x y, M a x → M b y → M (a + b) (fun w => fn (x w) (y w))),
          stree (s1 + s2) (fun w => fn (u1 w) (u2 w)) ∧
          ∀ a, s1 + s2 = a + {(sg, u)} →
            stree (a + if sg then c.map (fun p => (!p.1, p.2)) else c) (fun w => fn (u1 w) (u2 w)) := by
        intro fn _ hfn
        refine ⟨fun M hL hS => hfn hS s1 s2 u1 u2 (hs1 M hL hS) (hs2 M hL hS), fun a ha => ?_⟩
        have hmem : (sg, u) ∈ s1 + s2 := ha ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · obtain ⟨s1', hs1'⟩ := Multiset.exists_cons_of_mem h1
          have hs1a : s1 = s1' + {(sg, u)} := by rw [hs1', add_comm, Multiset.singleton_add]
          have ha' : a = s1' + s2 := by
            have : a + {(sg, u)} = (s1' + s2) + {(sg, u)} := by
              rw [← ha, hs1a]; simp [add_assoc, add_comm]
            exact add_right_cancel this
          have hsub := hu1 s1' hs1a
          rw [ha']
          have hrearr : s1' + s2 + (if sg then c.map (fun p => (!p.1, p.2)) else c) =
              (s1' + if sg then c.map (fun p => (!p.1, p.2)) else c) + s2 := by
            simp [add_assoc, add_comm]
          rw [hrearr]
          exact fun M hL hS => hfn hS _ _ _ _ (hsub M hL hS) (hs2 M hL hS)
        · obtain ⟨s2', hs2'⟩ := Multiset.exists_cons_of_mem h2
          have hs2a : s2 = s2' + {(sg, u)} := by rw [hs2', add_comm, Multiset.singleton_add]
          have ha' : a = s1 + s2' := by
            have : a + {(sg, u)} = (s1 + s2') + {(sg, u)} := by
              rw [← ha, hs2a]; simp [add_assoc]
            exact add_right_cancel this
          have hsub := hu2 s2' hs2a
          rw [ha', add_assoc]
          exact fun M hL hS => hfn hS _ _ _ _ (hs1 M hL hS) (hsub M hL hS)
      exact ⟨hstep (· && ·) false (fun hS a b x y ha hb => (hS a b x y ha hb).1),
             hstep (· || ·) true (fun hS a b x y ha hb => (hS a b x y ha hb).2)⟩
  exact hgen.2

private def evalGates (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init

private lemma evalGates_append (g1 g2 : List Gate) (init : List Bool) :
    evalGates (g1 ++ g2) init = evalGates g2 (evalGates g1 init) :=
  List.foldl_append

private lemma evalGates_length (gs : List Gate) (init : List Bool) :
    (evalGates gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma evalGates_getD_prefix (gs : List Gate) (init : List Bool) (i : ℕ)
    (hi : i < init.length) :
    (evalGates gs init).getD i false = init.getD i false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih _ (by rw [List.length_append]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma tree_to_gates {n : ℕ} {s : Multiset (W n → Bool)} {h : W n → Bool}
    (ht : treeP s h) :
    1 ≤ s.card ∧
    ∀ (gs0 : List Gate),
      (∀ g ∈ s, ∃ idx < n + gs0.length, ∀ x : W n, (evalGates gs0 (List.ofFn x)).getD idx false = g x) →
      ∃ (gs1 : List Gate) (out : ℕ),
        (∀ g ∈ gs1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        gs1.length + 1 = s.card ∧
        out < n + gs0.length + gs1.length ∧
        ∀ x : W n, (evalGates (gs0 ++ gs1) (List.ofFn x)).getD out false = h x := by
  apply ht (fun s' h' => 1 ≤ s'.card ∧
    ∀ (gs0 : List Gate),
      (∀ g ∈ s', ∃ idx < n + gs0.length, ∀ x : W n, (evalGates gs0 (List.ofFn x)).getD idx false = g x) →
      ∃ (gs1 : List Gate) (out : ℕ),
        (∀ g ∈ gs1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        gs1.length + 1 = s'.card ∧
        out < n + gs0.length + gs1.length ∧
        ∀ x : W n, (evalGates (gs0 ++ gs1) (List.ofFn x)).getD out false = h' x)
  · intro g
    refine ⟨by simp, fun gs0 hidx => ?_⟩
    obtain ⟨idx, hlt, heval⟩ := hidx g (Multiset.mem_singleton_self _)
    exact ⟨[], idx, fun _ h => absurd h List.not_mem_nil, by simp, by simpa using hlt, by simpa using heval⟩
  · intro a b u v ⟨hca, ha⟩ ⟨hcb, hb⟩
    have hstep : ∀ (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
        (fn : Bool → Bool → Bool) (hfn : ∀ p q, op.eval [p, q] = fn p q),
        1 ≤ (a + b).card ∧
        ∀ (gs0 : List Gate),
          (∀ g ∈ a + b, ∃ idx < n + gs0.length, ∀ x : W n, (evalGates gs0 (List.ofFn x)).getD idx false = g x) →
          ∃ (gs1 : List Gate) (out : ℕ),
            (∀ g ∈ gs1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
            gs1.length + 1 = (a + b).card ∧
            out < n + gs0.length + gs1.length ∧
            ∀ x : W n, (evalGates (gs0 ++ gs1) (List.ofFn x)).getD out false = fn (u x) (v x) := by
      intro op hop fn hfn
      refine ⟨by simp only [Multiset.card_add]; omega, fun gs0 hidx => ?_⟩
      obtain ⟨gsa, outa, hfa, hla, hlta, heva⟩ := ha gs0 (fun g hg => hidx g (Multiset.mem_add.mpr (Or.inl hg)))
      obtain ⟨gsb, outb, hfb, hlb, hltb, hevb⟩ := hb (gs0 ++ gsa) (fun g hg => by
        obtain ⟨idx, hlt, hev⟩ := hidx g (Multiset.mem_add.mpr (Or.inr hg))
        refine ⟨idx, by rw [List.length_append]; omega, fun x => ?_⟩
        rw [evalGates_append, evalGates_getD_prefix _ _ _ (by rw [evalGates_length, List.length_ofFn]; exact hlt)]
        exact hev x)
      let gnew : Gate := ⟨op, [outa, outb]⟩
      refine ⟨gsa ++ gsb ++ [gnew], n + gs0.length + gsa.length + gsb.length, ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (h | h) | rfl
        · exact hfa g h
        · exact hfb g h
        · exact ⟨hop, rfl⟩
      · simp only [List.length_append, List.length_singleton, Multiset.card_add]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · intro x
        have h1 : gs0 ++ (gsa ++ gsb ++ [gnew]) = (gs0 ++ gsa ++ gsb) ++ [gnew] := by simp [List.append_assoc]
        rw [h1, evalGates_append]
        set w := evalGates (gs0 ++ gsa ++ gsb) (List.ofFn x)
        have hwlen : w.length = n + gs0.length + gsa.length + gsb.length := by
          simp only [w, evalGates_length, List.length_ofFn, List.length_append]; omega
        have houta : w.getD outa false = u x := by
          have : gs0 ++ gsa ++ gsb = (gs0 ++ gsa) ++ gsb := rfl
          simp only [w, evalGates_append]
          rw [evalGates_getD_prefix _ _ _ (by rw [evalGates_length, evalGates_length, List.length_ofFn]; omega)]
          rw [← evalGates_append]
          exact heva x
        have houtb : w.getD outb false = v x := by
          simp only [w]
          exact hevb x
        simp only [evalGates, List.foldl_cons, List.foldl_nil, gnew, List.map_cons, List.map_nil]
        rw [houta, houtb, hfn]
        simp only [List.getD_eq_getElem?_getD, ← hwlen, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
    exact ⟨hstep GateOp.and (Or.inl rfl) (· && ·) (fun p q => by cases p <;> cases q <;> rfl),
           hstep GateOp.or (Or.inr rfl) (· || ·) (fun p q => by cases p <;> cases q <;> rfl)⟩

private def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

private lemma decide_ne_not_eq (d : DecidablePred (fun g : Gate => g.op ≠ GateOp.not)) (g : Gate) :
    @decide (g.op ≠ GateOp.not) (d g) = !isNotOp g.op := by
  by_cases h : g.op = GateOp.not
  · simp [h, isNotOp]
  · have hn : (!isNotOp g.op) = (true : Bool) := by
      rcases g with ⟨op, ins⟩
      cases op <;> simp_all [isNotOp]
    simp [h, hn]

private lemma bwd_dir {n : ℕ} (f : W n → Bool) (neg : Bool)
    (ht : treeP (leavesFn Finset.univ) f ∨
      ∃ (S : Finset (Fin n)) (h : W n → Bool), treeP (leavesFn S) h ∧
        treeP (leavesFn (Finset.univ \ S) + {h, h}) f) :
    ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => !isNotOp g.op)).length ≤ n ∧
      ∀ x : W n, C.eval (List.ofFn x) = (if neg then !(f x) else f x) := by
  have hbase : ∀ (gs0 : List Gate), (gs0 = []) →
      ∀ g ∈ leavesFn (Finset.univ : Finset (Fin n)),
        ∃ idx < n + gs0.length, ∀ x : W n, (evalGates gs0 (List.ofFn x)).getD idx false = g x := by
    intro gs0 h0 g hg; subst h0
    simp only [leavesFn, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hg
    obtain ⟨i, rfl⟩ := hg
    refine ⟨i.val, by simp, fun x => ?_⟩
    simp [evalGates, List.getD_eq_getElem?_getD]
  have hbuild : ∃ (gs : List Gate) (out : ℕ),
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      gs.length ≤ n ∧ out < n + gs.length ∧
      ∀ x : W n, (evalGates gs (List.ofFn x)).getD out false = f x := by
    rcases ht with h1 | ⟨S, h, hS, hU⟩
    · obtain ⟨_, hgen⟩ := tree_to_gates h1
      obtain ⟨gs, out, hfan, hlen, hlt, hev⟩ := hgen [] (hbase [] rfl)
      have hcard : (leavesFn (Finset.univ : Finset (Fin n))).card = n := by
        simp [leavesFn]
      exact ⟨gs, out, hfan, by omega, by simpa using hlt, by simpa using hev⟩
    · obtain ⟨hcS, hgenS⟩ := tree_to_gates hS
      obtain ⟨gsS, outS, hfanS, hlenS, hltS, hevS⟩ := hgenS [] (fun g hg => by
        simp only [leavesFn, Multiset.mem_map, Finset.mem_val] at hg
        obtain ⟨i, _, rfl⟩ := hg
        exact ⟨i.val, by simp, fun x => by simp [evalGates, List.getD_eq_getElem?_getD]⟩)
      obtain ⟨_, hgenU⟩ := tree_to_gates hU
      obtain ⟨gsU, outU, hfanU, hlenU, hltU, hevU⟩ := hgenU gsS (fun g hg => by
        rcases Multiset.mem_add.mp hg with hl | hr
        · simp only [leavesFn, Multiset.mem_map, Finset.mem_val] at hl
          obtain ⟨i, _, rfl⟩ := hl
          refine ⟨i.val, by omega, fun x => ?_⟩
          rw [evalGates_getD_prefix _ _ _ (by rw [List.length_ofFn]; exact i.isLt)]
          simp [List.getD_eq_getElem?_getD]
        · have hgh : g = h := by simpa using hr
          subst hgh
          exact ⟨outS, by simpa using hltS, by simpa using hevS⟩)
      have hcardS : (leavesFn S).card = S.card := by simp [leavesFn]
      have hcardU : (leavesFn (Finset.univ \ S) + {h, h}).card = (Finset.univ \ S).card + 2 := by
        rw [Multiset.card_add]
        have h1 : (leavesFn (Finset.univ \ S)).card = (Finset.univ \ S).card := by
          rw [leavesFn, Multiset.card_map]; rfl
        have h2 : ({h, h} : Multiset (W n → Bool)).card = 2 := by simp
        rw [h1, h2]
      have hsadd : S.card + (Finset.univ \ S).card = n := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simpa [add_comm] using this
      refine ⟨gsS ++ gsU, outU, fun g hg => (List.mem_append.mp hg).elim (hfanS g) (hfanU g), ?_, ?_, hevU⟩
      · simp only [List.length_append]; omega
      · simp only [List.length_append] at hltU ⊢; omega
  obtain ⟨gs, out, hfan, hlen, hlt, hev⟩ := hbuild
  cases neg
  · refine ⟨⟨gs, out⟩, fun g hg => ?_, ?_, fun x => by simpa [Circuit.eval, Circuit.wires, evalGates] using hev x⟩
    · obtain ⟨ho, hl⟩ := hfan g hg
      exact ⟨ho.elim (fun h => h ▸ Or.inl rfl) (fun h => h ▸ Or.inr (Or.inl rfl)), by omega⟩
    · exact le_trans (List.length_filter_le _ _) hlen
  · let gnot : Gate := ⟨GateOp.not, [out]⟩
    refine ⟨⟨gs ++ [gnot], n + gs.length⟩, fun g hg => ?_, ?_, fun x => ?_⟩
    · rcases List.mem_append.mp hg with h | h
      · obtain ⟨ho, hl⟩ := hfan g h
        exact ⟨ho.elim (fun h => h ▸ Or.inl rfl) (fun h => h ▸ Or.inr (Or.inl rfl)), by omega⟩
      · have hgn : g = gnot := List.mem_singleton.mp h
        subst hgn
        exact ⟨Or.inr (Or.inr rfl), by simp [gnot]⟩
    · rw [List.filter_append]
      simp only [List.filter_cons, gnot, isNotOp, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
      exact le_trans (List.length_filter_le _ _) hlen
    · simp only [Circuit.eval, Circuit.wires]
      change (evalGates (gs ++ [gnot]) (List.ofFn x)).getD (n + gs.length) false = !(f x)
      rw [evalGates_append]
      set w := evalGates gs (List.ofFn x)
      have hwlen : w.length = n + gs.length := by simp [w, evalGates_length]
      simp only [evalGates, List.foldl_cons, List.foldl_nil, gnot, List.map_cons, List.map_nil,
        GateOp.eval, List.headD_cons]
      rw [hev x]
      simp only [List.getD_eq_getElem?_getD, ← hwlen, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]

private abbrev BGate := Bool × (Bool × ℕ) × (Bool × ℕ)

private def evalSLP {n : ℕ} (gs : List BGate) (x : W n) : List Bool :=
  gs.foldl (fun ws g =>
    let v1 := xor g.2.1.1 (ws.getD g.2.1.2 false)
    let v2 := xor g.2.2.1 (ws.getD g.2.2.2 false)
    ws ++ [if g.1 then v1 || v2 else v1 && v2]) (List.ofFn x)

private lemma evalSLP_length {n : ℕ} (gs : List BGate) (x : W n) :
    (evalSLP gs x).length = n + gs.length := by
  have hgen : ∀ (l : List BGate) (init : List Bool),
      (l.foldl (fun ws g =>
        let v1 := xor g.2.1.1 (ws.getD g.2.1.2 false)
        let v2 := xor g.2.2.1 (ws.getD g.2.2.2 false)
        ws ++ [if g.1 then v1 || v2 else v1 && v2]) init).length = init.length + l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons g l ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, List.length_append, List.length_singleton]
      omega
  simpa [evalSLP] using hgen gs (List.ofFn x)

private lemma evalSLP_append {n : ℕ} (g1 g2 : List BGate) (x : W n) :
    evalSLP (g1 ++ g2) x =
      g2.foldl (fun ws g =>
        let v1 := xor g.2.1.1 (ws.getD g.2.1.2 false)
        let v2 := xor g.2.2.1 (ws.getD g.2.2.2 false)
        ws ++ [if g.1 then v1 || v2 else v1 && v2]) (evalSLP g1 x) :=
  List.foldl_append

private lemma evalSLP_getD_prefix {n : ℕ} (g1 g2 : List BGate) (x : W n) (i : ℕ)
    (hi : i < n + g1.length) :
    (evalSLP (g1 ++ g2) x).getD i false = (evalSLP g1 x).getD i false := by
  rw [evalSLP_append]
  have hgen : ∀ (l : List BGate) (init : List Bool), i < init.length →
      (l.foldl (fun ws g =>
        let v1 := xor g.2.1.1 (ws.getD g.2.1.2 false)
        let v2 := xor g.2.2.1 (ws.getD g.2.2.2 false)
        ws ++ [if g.1 then v1 || v2 else v1 && v2]) init).getD i false = init.getD i false := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons g l ih =>
      intro init hlt
      simp only [List.foldl_cons]
      rw [ih _ (by rw [List.length_append]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  exact hgen g2 (evalSLP g1 x) (by rw [evalSLP_length]; exact hi)

private lemma evalSLP_getD_last {n : ℕ} (gs : List BGate) (g : BGate) (x : W n) :
    (evalSLP (gs ++ [g]) x).getD (n + gs.length) false =
      (let ws := evalSLP gs x
       let v1 := xor g.2.1.1 (ws.getD g.2.1.2 false)
       let v2 := xor g.2.2.1 (ws.getD g.2.2.2 false)
       if g.1 then v1 || v2 else v1 && v2) := by
  rw [evalSLP_append]
  simp only [List.foldl_cons, List.foldl_nil]
  set ws := evalSLP gs x
  have hlen : ws.length = n + gs.length := evalSLP_length gs x
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private def evalRef {n : ℕ} (gs : List BGate) (x : W n) : Bool ⊕ (Bool × ℕ) → Bool
  | Sum.inl c => c
  | Sum.inr (sg, idx) => xor sg ((evalSLP gs x).getD idx false)

private def addBin (n : ℕ) (isOr : Bool) (e1 e2 : Bool ⊕ (Bool × ℕ)) (gs : List BGate) :
    (Bool ⊕ (Bool × ℕ)) × List BGate :=
  match e1, e2 with
  | Sum.inl c1, e2 =>
    if isOr then (if c1 then Sum.inl true else e2, gs)
    else (if c1 then e2 else Sum.inl false, gs)
  | e1, Sum.inl c2 =>
    if isOr then (if c2 then Sum.inl true else e1, gs)
    else (if c2 then e1 else Sum.inl false, gs)
  | Sum.inr (s1, i1), Sum.inr (s2, i2) =>
    if i1 = i2 then
      if s1 = s2 then (Sum.inr (s1, i1), gs)
      else (Sum.inl isOr, gs)
    else
      (Sum.inr (false, n + gs.length), gs ++ [(isOr, (s1, i1), (s2, i2))])

private def stepCompile (n : ℕ) (env : List (Bool ⊕ (Bool × ℕ))) (gs : List BGate) (g : Gate) :
    List (Bool ⊕ (Bool × ℕ)) × List BGate :=
  match g.op with
  | GateOp.not =>
    let r := match g.inputs with
      | [] => Sum.inl true
      | i :: _ =>
        match env.getD i (Sum.inl false) with
        | Sum.inl c => Sum.inl (!c)
        | Sum.inr (s, idx) => Sum.inr (!s, idx)
    (env ++ [r], gs)
  | GateOp.and =>
    let (r, gs') := match g.inputs with
      | [] => (Sum.inl true, gs)
      | [i] => (env.getD i (Sum.inl false), gs)
      | i :: j :: _ => addBin n false (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs
    (env ++ [r], gs')
  | GateOp.or =>
    let (r, gs') := match g.inputs with
      | [] => (Sum.inl false, gs)
      | [i] => (env.getD i (Sum.inl false), gs)
      | i :: j :: _ => addBin n true (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs
    (env ++ [r], gs')
  | _ => (env ++ [Sum.inl false], gs)

private def WFSLP (n : ℕ) (gs : List BGate) : Prop :=
  ∀ (j : ℕ) (hj : j < gs.length),
    let g := gs[j]
    g.2.1.2 < n + j ∧ g.2.2.2 < n + j ∧ g.2.1.2 ≠ g.2.2.2

private lemma addBin_spec {n : ℕ} (isOr : Bool) (e1 e2 : Bool ⊕ (Bool × ℕ)) (gs : List BGate)
    (hwf : WFSLP n gs)
    (hb1 : ∀ s i, e1 = Sum.inr (s, i) → i < n + gs.length)
    (hb2 : ∀ s i, e2 = Sum.inr (s, i) → i < n + gs.length) :
    let res := addBin n isOr e1 e2 gs
    WFSLP n res.2 ∧
    res.2.length ≤ gs.length + 1 ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    (∀ s i, res.1 = Sum.inr (s, i) → i < n + res.2.length) ∧
    ∀ x : W n, evalRef res.2 x res.1 =
      (if isOr then evalRef gs x e1 || evalRef gs x e2 else evalRef gs x e1 && evalRef gs x e2) := by
  cases e1 with
  | inl c1 =>
    cases isOr <;> cases c1 <;> simp only [addBin, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun _ _ h => by cases h), fun x => by simp [evalRef]⟩
    · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, hb2, fun x => by simp [evalRef]⟩
    · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, hb2, fun x => by simp [evalRef]⟩
    · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun _ _ h => by cases h), fun x => by simp [evalRef]⟩
  | inr p1 =>
    rcases p1 with ⟨s1, i1⟩
    cases e2 with
    | inl c2 =>
      cases isOr <;> cases c2 <;> simp only [addBin, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun _ _ h => by cases h), fun x => by simp [evalRef]⟩
      · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun s i h => by cases h; exact hb1 _ _ rfl), fun x => by simp [evalRef]⟩
      · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun s i h => by cases h; exact hb1 _ _ rfl), fun x => by simp [evalRef]⟩
      · exact ⟨hwf, Nat.le_succ _, ⟨[], by simp⟩, (fun _ _ h => by cases h), fun x => by simp [evalRef]⟩
    | inr p2 =>
      rcases p2 with ⟨s2, i2⟩
      simp only [addBin]
      by_cases hi : i1 = i2
      · subst hi
        simp only [↓reduceIte]
        by_cases hs : s1 = s2
        · subst hs
          simp only [↓reduceIte]
          refine ⟨hwf, by omega, ⟨[], by simp⟩, (fun s i h => by cases h; exact hb1 _ _ rfl), fun x => ?_⟩
          cases isOr <;> simp [evalRef]
        · simp only [hs, ↓reduceIte]
          refine ⟨hwf, by omega, ⟨[], by simp⟩, (fun _ _ h => by cases h), fun x => ?_⟩
          cases isOr <;> cases s1 <;> cases s2 <;> simp [evalRef] at hs ⊢
      · simp only [hi, ↓reduceIte]
        have hi1 : i1 < n + gs.length := hb1 s1 i1 rfl
        have hi2 : i2 < n + gs.length := hb2 s2 i2 rfl
        refine ⟨?_, by simp, ⟨[(isOr, (s1, i1), (s2, i2))], rfl⟩,
          (fun s i h => by cases h; simp), fun x => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < gs.length
          · have heq : (gs ++ [(isOr, (s1, i1), (s2, i2))])[j] = gs[j] :=
              List.getElem_append_left hlt
            rw [heq]; exact hwf j hlt
          · have hj' : j = gs.length := by omega
            subst hj'
            simp [hi1, hi2, hi]
        · simp only [evalRef, xor_false_left, evalSLP_getD_last]

private lemma circuit_to_slp {n : ℕ} (C : Circuit) (hF : FanInTwo C) :
    ∃ (gs : List BGate) (res : Bool ⊕ (Bool × ℕ)),
      WFSLP n gs ∧
      gs.length ≤ (C.gates.filter (fun g => !isNotOp g.op)).length ∧
      (∀ s i, res = Sum.inr (s, i) → i < n + gs.length) ∧
      ∀ x : W n, evalRef gs x res = C.eval (List.ofFn x) := by
  have hfold : ∀ (p : List Gate),
      (∀ g ∈ p, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (env : List (Bool ⊕ (Bool × ℕ))) (gs : List BGate),
        env.length = n + p.length ∧
        WFSLP n gs ∧
        gs.length ≤ (p.filter (fun g => !isNotOp g.op)).length ∧
        (∀ e ∈ env, ∀ s i, e = Sum.inr (s, i) → i < n + gs.length) ∧
        ∀ (x : W n) (k : ℕ), evalRef gs x (env.getD k (Sum.inl false)) = (evalGates p (List.ofFn x)).getD k false := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨List.ofFn (fun i : Fin n => Sum.inr (false, i.val)), [], by simp,
        fun j hj => by simp at hj, by simp, ?_, ?_⟩
      · intro e he s i hsi
        rw [List.mem_ofFn] at he
        obtain ⟨k, rfl⟩ := he
        cases hsi; simp [k.isLt]
      · intro x k
        simp only [evalGates, List.foldl_nil, evalSLP]
        by_cases hk : k < n
        · simp [evalRef, evalSLP, hk]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
          rfl
    | append_singleton p g ih =>
      intro hFp
      obtain ⟨env, gs, helen, hwf, hglen, hbd, hev⟩ := ih (fun g' hg' => hFp g' (List.mem_append_left _ hg'))
      obtain ⟨hgop, hgin⟩ := hFp g (List.mem_append_right _ (List.mem_singleton_self _))
      have hspec : ∃ (r : Bool ⊕ (Bool × ℕ)) (gs' : List BGate) (ext : List BGate),
          gs' = gs ++ ext ∧
          WFSLP n gs' ∧
          gs'.length ≤ gs.length + (if !isNotOp g.op then 1 else 0) ∧
          (∀ s i, r = Sum.inr (s, i) → i < n + gs'.length) ∧
          ∀ x : W n, evalRef gs' x r = g.op.eval (g.inputs.map fun i => (evalGates p (List.ofFn x)).getD i false) := by
        have hbd_get : ∀ idx s i, env.getD idx (Sum.inl false) = Sum.inr (s, i) → i < n + gs.length := by
          intro idx s i h
          by_cases hlt : idx < env.length
          · rw [List.getD_eq_getElem _ _ hlt] at h
            exact hbd _ (List.getElem_mem hlt) s i h
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at h; cases h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgop
        rcases hgop with hop | hop | hop
        · rw [hop]
          rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, rest⟩⟩
          · refine ⟨Sum.inl true, gs, [], by simp, hwf, by simp [isNotOp], (fun _ _ h => by cases h), fun x => ?_⟩
            simp [GateOp.eval, evalRef]
          · refine ⟨env.getD i (Sum.inl false), gs, [], by simp, hwf, by simp [isNotOp], hbd_get i, fun x => ?_⟩
            simpa [GateOp.eval] using hev x i
          · have hrest : rest = [] := by rw [hgi] at hgin; cases rest <;> simp_all
            subst hrest
            have hab := addBin_spec false (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs hwf (hbd_get i) (hbd_get j)
            obtain ⟨hwf', hgl', ⟨ext, hext⟩, hbd', hev'⟩ := hab
            refine ⟨(addBin n false (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs).1,
              (addBin n false (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs).2,
              ext, hext, hwf', by simpa [isNotOp] using hgl', hbd', fun x => ?_⟩
            rw [hev' x, hev x i, hev x j]
            simp [GateOp.eval]
        · rw [hop]
          rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, rest⟩⟩
          · refine ⟨Sum.inl false, gs, [], by simp, hwf, by simp [isNotOp], (fun _ _ h => by cases h), fun x => ?_⟩
            simp [GateOp.eval, evalRef]
          · refine ⟨env.getD i (Sum.inl false), gs, [], by simp, hwf, by simp [isNotOp], hbd_get i, fun x => ?_⟩
            simpa [GateOp.eval] using hev x i
          · have hrest : rest = [] := by rw [hgi] at hgin; cases rest <;> simp_all
            subst hrest
            have hab := addBin_spec true (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs hwf (hbd_get i) (hbd_get j)
            obtain ⟨hwf', hgl', ⟨ext, hext⟩, hbd', hev'⟩ := hab
            refine ⟨(addBin n true (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs).1,
              (addBin n true (env.getD i (Sum.inl false)) (env.getD j (Sum.inl false)) gs).2,
              ext, hext, hwf', by simpa [isNotOp] using hgl', hbd', fun x => ?_⟩
            rw [hev' x, hev x i, hev x j]
            simp [GateOp.eval]
        · rw [hop]
          rcases hgi : g.inputs with _ | ⟨i, rest⟩
          · refine ⟨Sum.inl true, gs, [], by simp, hwf, by simp [isNotOp], (fun _ _ h => by cases h), fun x => ?_⟩
            simp [GateOp.eval, evalRef]
          · cases hdi : env.getD i (Sum.inl false) with
            | inl c =>
              refine ⟨Sum.inl (!c), gs, [], by simp, hwf, by simp [isNotOp], (fun _ _ h => by cases h), fun x => ?_⟩
              have h1 := hev x i; rw [hdi] at h1
              simp only [GateOp.eval, List.map_cons, List.headD_cons, evalRef] at h1 ⊢
              rw [h1]
            | inr p1 =>
              rcases p1 with ⟨s1, idx1⟩
              refine ⟨Sum.inr (!s1, idx1), gs, [], by simp, hwf, by simp [isNotOp],
                (fun s idx h => by cases h; exact hbd_get i s1 idx1 hdi), fun x => ?_⟩
              have h1 := hev x i; rw [hdi] at h1
              simp only [GateOp.eval, List.map_cons, List.headD_cons, evalRef, xor_not_left] at h1 ⊢
              rw [h1]
      obtain ⟨r, gs', ext, hext, hwf', hgl', hbdr, hevr⟩ := hspec
      refine ⟨env ++ [r], gs', by simp [helen, add_assoc], hwf', ?_, ?_, ?_⟩
      · rw [List.filter_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil]
        cases hnot : isNotOp g.op <;>
          simp only [hnot, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.length_nil] at hgl' ⊢ <;> omega
      · intro e he s i hsi
        rcases List.mem_append.mp he with h1 | h2
        · have hlt := hbd e h1 s i hsi
          rw [hext, List.length_append]; omega
        · rw [List.mem_singleton] at h2; subst h2; exact hbdr s i hsi
      · intro x k
        have hev_step : evalGates (p ++ [g]) (List.ofFn x) =
            evalGates p (List.ofFn x) ++ [g.op.eval (g.inputs.map fun i => (evalGates p (List.ofFn x)).getD i false)] := by
          rw [evalGates_append]; rfl
        rw [hev_step]
        set ws := evalGates p (List.ofFn x)
        have hwlen : ws.length = n + p.length := by simp [ws, evalGates_length]
        by_cases hk : k < env.length
        · have hke : (env ++ [r]).getD k (Sum.inl false) = env.getD k (Sum.inl false) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
          have hkw : (ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]).getD k false = ws.getD k false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < ws.length)]
          rw [hke, hkw, ← hev x k]
          cases hd : env.getD k (Sum.inl false) with
          | inl c => rfl
          | inr q =>
            rcases q with ⟨sq, iq⟩
            have hiq : iq < n + gs.length := by
              rw [List.getD_eq_getElem _ _ hk] at hd
              exact hbd _ (List.getElem_mem hk) sq iq hd
            simp only [evalRef, hext, evalSLP_getD_prefix gs ext x iq hiq]
        · by_cases hkeq : k = env.length
          · subst hkeq
            have h1 : (env ++ [r]).getD env.length (Sum.inl false) = r := by
              simp [List.getD_eq_getElem?_getD]
            have h2 : (ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]).getD env.length false =
                g.op.eval (g.inputs.map fun i => ws.getD i false) := by
              have : env.length = ws.length := by omega
              simp [List.getD_eq_getElem?_getD, this]
            rw [h1, h2]
            exact hevr x
          · have hgt : env.length + 1 ≤ k := by omega
            have h1 : (env ++ [r]).getD k (Sum.inl false) = Sum.inl false := by
              rw [List.getD_eq_default _ _ (by simp; omega)]
            have h2 : (ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]).getD k false = false := by
              rw [List.getD_eq_default _ _ (by simp; omega)]
            rw [h1, h2]; rfl
  obtain ⟨env, gs, _, hwf, hglen, hbd, hev⟩ := hfold C.gates hF
  refine ⟨gs, env.getD C.output (Sum.inl false), hwf, hglen, ?_, fun x => ?_⟩
  · intro s i h
    by_cases hlt : C.output < env.length
    · rw [List.getD_eq_getElem _ _ hlt] at h
      exact hbd _ (List.getElem_mem hlt) s i h
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at h; cases h
  · simpa [Circuit.eval, Circuit.wires, evalGates] using hev x C.output

private def IndepVar {n : ℕ} (i : Fin n) (g : W n → Bool) : Prop :=
  ∀ (x : W n) (b : Bool), g (Function.update x i b) = g x

private def MonoVar {n : ℕ} (i : Fin n) (g : W n → Bool) : Prop :=
  ∀ x : W n, g (Function.update x i false) = true → g (Function.update x i true) = true

private def AntiVar {n : ℕ} (i : Fin n) (g : W n → Bool) : Prop :=
  ∀ x : W n, g (Function.update x i true) = true → g (Function.update x i false) = true

private lemma mono_of_indep {n : ℕ} {i : Fin n} {g : W n → Bool} (h : IndepVar i g) : MonoVar i g :=
  fun x hx => by rw [h, ← h x false]; exact hx

private lemma anti_of_indep {n : ℕ} {i : Fin n} {g : W n → Bool} (h : IndepVar i g) : AntiVar i g :=
  fun x hx => by rw [h, ← h x true]; exact hx

private lemma stree_indep {n : ℕ} {i : Fin n} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) (hi : ∀ p ∈ s, IndepVar i p.2) : IndepVar i h := by
  have hgen : (∀ p ∈ s, IndepVar i p.2) → IndepVar i h := by
    apply hs (fun s' h' => (∀ p ∈ s', IndepVar i p.2) → IndepVar i h')
    · intro b g hg x v
      dsimp only
      have := hg (b, g) (Multiset.mem_singleton_self _) x v
      dsimp only at this
      rw [this]
    · intro a b u v hu hv
      refine ⟨fun hab x c => ?_, fun hab x c => ?_⟩
      · dsimp only
        rw [hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x c,
            hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x c]
      · dsimp only
        rw [hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x c,
            hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x c]
  exact hgen hi

private lemma stree_mono {n : ℕ} {i : Fin n} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) (hm : ∀ p ∈ s, (p.1 = false ∧ MonoVar i p.2) ∨ (p.1 = true ∧ AntiVar i p.2)) :
    MonoVar i h := by
  have hgen : (∀ p ∈ s, (p.1 = false ∧ MonoVar i p.2) ∨ (p.1 = true ∧ AntiVar i p.2)) → MonoVar i h := by
    apply hs (fun s' h' => (∀ p ∈ s', (p.1 = false ∧ MonoVar i p.2) ∨ (p.1 = true ∧ AntiVar i p.2)) → MonoVar i h')
    · intro b g hbg x hx
      rcases hbg (b, g) (Multiset.mem_singleton_self _) with ⟨rfl, hm'⟩ | ⟨rfl, ha'⟩
      · simpa [xor_false_left] using hm' x (by simpa [xor_false_left] using hx)
      · simp only [xor_true_left, Bool.not_eq_true'] at hx ⊢
        cases ht : g (Function.update x i true)
        · rfl
        · exfalso; have := ha' x ht; dsimp only at this; rw [hx] at this; exact Bool.noConfusion this
    · intro a b u v hu hv
      refine ⟨fun hab x hx => ?_, fun hab x hx => ?_⟩
      · simp only [Bool.and_eq_true] at hx ⊢
        exact ⟨hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x hx.1,
               hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x hx.2⟩
      · simp only [Bool.or_eq_true] at hx ⊢
        exact hx.elim
          (fun h1 => Or.inl (hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x h1))
          (fun h2 => Or.inr (hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x h2))
  exact hgen hm

private lemma stree_anti {n : ℕ} {i : Fin n} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) (ha : ∀ p ∈ s, (p.1 = false ∧ AntiVar i p.2) ∨ (p.1 = true ∧ MonoVar i p.2)) :
    AntiVar i h := by
  have hneg := stree_neg hs
  have hm : MonoVar i (fun x => !(h x)) := stree_mono hneg (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    rcases ha q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by simp [h1], h2⟩
    · exact Or.inl ⟨by simp [h1], h2⟩)
  intro x hx
  cases hf : h (Function.update x i false)
  · exfalso
    have h1 := hm x (by simp [hf])
    simp [hx] at h1
  · rfl

private lemma tree_eval_const {n : ℕ} {S : Finset (Fin n)} {u : W n → Bool}
    (ht : treeP (leavesFn S) u) (c : Bool) : u (fun _ => c) = c := by
  have hgen : (∀ g ∈ leavesFn S, g (fun _ => c) = c) → u (fun _ => c) = c := by
    apply ht (fun s' h' => (∀ g ∈ s', g (fun _ => c) = c) → h' (fun _ => c) = c)
    · intro g hg; exact hg g (Multiset.mem_singleton_self _)
    · intro a b u1 u2 hu1 hu2
      refine ⟨fun hab => ?_, fun hab => ?_⟩
      · dsimp only
        rw [hu1 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inl hg))),
            hu2 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inr hg)))]; cases c <;> rfl
      · dsimp only
        rw [hu1 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inl hg))),
            hu2 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inr hg)))]; cases c <;> rfl
  exact hgen (fun g hg => by
    simp only [leavesFn, Multiset.mem_map, Finset.mem_val] at hg
    obtain ⟨i, _, rfl⟩ := hg; rfl)

private lemma tree_dep_only {n : ℕ} {S : Finset (Fin n)} {u : W n → Bool}
    (ht : treeP (leavesFn S) u) :
    ∀ x y : W n, (∀ i ∈ S, x i = y i) → u x = u y := by
  have hgen : (∀ g ∈ leavesFn S, ∀ x y : W n, (∀ i ∈ S, x i = y i) → g x = g y) →
      ∀ x y : W n, (∀ i ∈ S, x i = y i) → u x = u y := by
    apply ht (fun s' h' => (∀ g ∈ s', ∀ x y : W n, (∀ i ∈ S, x i = y i) → g x = g y) →
        ∀ x y : W n, (∀ i ∈ S, x i = y i) → h' x = h' y)
    · intro g hg x y hxy; exact hg g (Multiset.mem_singleton_self _) x y hxy
    · intro a b u1 u2 hu1 hu2
      refine ⟨fun hab x y hxy => ?_, fun hab x y hxy => ?_⟩
      · dsimp only
        rw [hu1 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inl hg))) x y hxy,
            hu2 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inr hg))) x y hxy]
      · dsimp only
        rw [hu1 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inl hg))) x y hxy,
            hu2 (fun g hg => hab g (Multiset.mem_add.mpr (Or.inr hg))) x y hxy]
  exact hgen (fun g hg x y hxy => by
    simp only [leavesFn, Multiset.mem_map, Finset.mem_val] at hg
    obtain ⟨i, hi, rfl⟩ := hg; exact hxy i hi)

private def stree1 {n : ℕ} (R : Finset (Fin n)) (sg : Bool) (G : Bool → W n → Bool) : Prop :=
  ∀ M : Finset (Fin n) → (Bool → W n → Bool) → Prop,
    M ∅ (fun z _ => xor sg z) →
    (∀ R1 R2 u v, Disjoint R1 R2 → treeP (leavesFn R1) u → M R2 v →
      M (R1 ∪ R2) (fun z x => u x && v z x) ∧ M (R1 ∪ R2) (fun z x => u x || v z x)) →
    M R G

private lemma stree1_dep_only {n : ℕ} {R : Finset (Fin n)} {sg : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) :
    ∀ (z : Bool) (x y : W n), (∀ i ∈ R, x i = y i) → G z x = G z y := by
  apply hG (fun R' G' => ∀ (z : Bool) (x y : W n), (∀ i ∈ R', x i = y i) → G' z x = G' z y)
  · intro _ _ _ _; rfl
  · intro R1 R2 u v _ hu hv
    refine ⟨fun z x y hxy => ?_, fun z x y hxy => ?_⟩
    · dsimp only
      rw [tree_dep_only hu x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
          hv z x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
    · dsimp only
      rw [tree_dep_only hu x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
          hv z x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]

private lemma stree1_sens {n : ℕ} {R : Finset (Fin n)} {sg : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) :
    ∃ x : W n, ∀ z : Bool, G z x = xor sg z := by
  have hgen : stree1 R sg G ∧ ∃ x : W n, ∀ z : Bool, G z x = xor sg z := by
    apply hG (fun R' G' => stree1 R' sg G' ∧ ∃ x : W n, ∀ z : Bool, G' z x = xor sg z)
    · exact ⟨fun M h0 _ => h0, fun _ => false, fun _ => rfl⟩
    · intro R1 R2 u v hdisj hu ⟨hv1, x2, hx2⟩
      haveI : DecidablePred (· ∈ R1) := Classical.decPred _
      refine ⟨⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).1,
               fun i => if i ∈ R1 then true else x2 i, fun z => ?_⟩,
              ⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).2,
               fun i => if i ∈ R1 then false else x2 i, fun z => ?_⟩⟩
      · dsimp only
        have h1 : u (fun i => if i ∈ R1 then true else x2 i) = u (fun _ => true) :=
          tree_dep_only hu _ _ (fun i hi => by simp [hi])
        have h2 : v z (fun i => if i ∈ R1 then true else x2 i) = v z x2 :=
          stree1_dep_only hv1 z _ _ (fun i hi => by
            have hni : i ∉ R1 := Finset.disjoint_right.mp hdisj hi
            simp [hni])
        rw [h1, tree_eval_const hu true, h2, hx2 z]; rfl
      · dsimp only
        have h1 : u (fun i => if i ∈ R1 then false else x2 i) = u (fun _ => false) :=
          tree_dep_only hu _ _ (fun i hi => by simp [hi])
        have h2 : v z (fun i => if i ∈ R1 then false else x2 i) = v z x2 :=
          stree1_dep_only hv1 z _ _ (fun i hi => by
            have hni : i ∉ R1 := Finset.disjoint_right.mp hdisj hi
            simp [hni])
        rw [h1, tree_eval_const hu false, h2, hx2 z]; rfl
  exact hgen.2

private lemma stree1_force_true_or_and {n : ℕ} {R : Finset (Fin n)} {sg : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) :
    (∃ x : W n, ∀ z : Bool, G z x = true) ∨ (∀ z x, G z x = true → xor sg z = true) := by
  have hgen : stree1 R sg G ∧
      ((∃ x : W n, ∀ z : Bool, G z x = true) ∨ (∀ z x, G z x = true → xor sg z = true)) := by
    apply hG (fun R' G' => stree1 R' sg G' ∧
      ((∃ x : W n, ∀ z : Bool, G' z x = true) ∨ (∀ z x, G' z x = true → xor sg z = true)))
    · exact ⟨fun M h0 _ => h0, Or.inr (fun _ _ h => h)⟩
    · intro R1 R2 u v hdisj hu ⟨hv1, hv2⟩
      haveI : DecidablePred (· ∈ R1) := Classical.decPred _
      refine ⟨⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).1, ?_⟩,
              ⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).2, ?_⟩⟩
      · rcases hv2 with ⟨x2, hx2⟩ | hpure
        · left
          refine ⟨fun i => if i ∈ R1 then true else x2 i, fun z => ?_⟩
          dsimp only
          have h1 : u (fun i => if i ∈ R1 then true else x2 i) = u (fun _ => true) :=
            tree_dep_only hu _ _ (fun i hi => by simp [hi])
          have h2 : v z (fun i => if i ∈ R1 then true else x2 i) = v z x2 :=
            stree1_dep_only hv1 z _ _ (fun i hi => by
              have hni : i ∉ R1 := Finset.disjoint_right.mp hdisj hi
              simp [hni])
          rw [h1, tree_eval_const hu true, h2, hx2 z]; rfl
        · right
          intro z x hx
          simp only [Bool.and_eq_true] at hx
          exact hpure z x hx.2
      · left
        refine ⟨fun _ => true, fun z => ?_⟩
        dsimp only
        rw [tree_eval_const hu true]; rfl
  exact hgen.2

private lemma stree1_force_false_or_or {n : ℕ} {R : Finset (Fin n)} {sg : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) :
    (∃ x : W n, ∀ z : Bool, G z x = false) ∨ (∀ z x, G z x = false → xor sg z = false) := by
  have hgen : stree1 R sg G ∧
      ((∃ x : W n, ∀ z : Bool, G z x = false) ∨ (∀ z x, G z x = false → xor sg z = false)) := by
    apply hG (fun R' G' => stree1 R' sg G' ∧
      ((∃ x : W n, ∀ z : Bool, G' z x = false) ∨ (∀ z x, G' z x = false → xor sg z = false)))
    · exact ⟨fun M h0 _ => h0, Or.inr (fun _ _ h => h)⟩
    · intro R1 R2 u v hdisj hu ⟨hv1, hv2⟩
      haveI : DecidablePred (· ∈ R1) := Classical.decPred _
      refine ⟨⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).1, ?_⟩,
              ⟨fun M h0 hS => (hS R1 R2 u v hdisj hu (hv1 M h0 hS)).2, ?_⟩⟩
      · left
        refine ⟨fun _ => false, fun z => ?_⟩
        dsimp only
        rw [tree_eval_const hu false]; rfl
      · rcases hv2 with ⟨x2, hx2⟩ | hpure
        · left
          refine ⟨fun i => if i ∈ R1 then false else x2 i, fun z => ?_⟩
          dsimp only
          have h1 : u (fun i => if i ∈ R1 then false else x2 i) = u (fun _ => false) :=
            tree_dep_only hu _ _ (fun i hi => by simp [hi])
          have h2 : v z (fun i => if i ∈ R1 then false else x2 i) = v z x2 :=
            stree1_dep_only hv1 z _ _ (fun i hi => by
              have hni : i ∉ R1 := Finset.disjoint_right.mp hdisj hi
              simp [hni])
          rw [h1, tree_eval_const hu false, h2, hx2 z]; rfl
        · right
          intro z x hx
          simp only [Bool.or_eq_false_iff] at hx
          exact hpure z x hx.2
  exact hgen.2

private lemma finset_union_val {α : Type*} [DecidableEq α] {a b : Finset α} (h : Disjoint a b) :
    (a ∪ b).val = a.val + b.val := by
  rw [← Finset.disjUnion_eq_union a b h]; rfl

private lemma mset_cons_cancel {α : Type*} {a : α} {s t : Multiset α} (h : a ::ₘ s = a ::ₘ t) :
    s = t := by
  have h1 : ({a} : Multiset α) + s = ({a} : Multiset α) + t := by
    simpa [Multiset.singleton_add] using h
  exact add_left_cancel h1

private lemma stree1_const_kill {n : ℕ} {R : Finset (Fin n)} {sg c : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) :
    (∀ x, G c x = false) ∨ (∀ x, G c x = true) ∨
      ∃ R' : Finset (Fin n), R' ⊆ R ∧ treeP (leavesFn R') (G c) := by
  apply hG (fun R' G' => (∀ x, G' c x = false) ∨ (∀ x, G' c x = true) ∨
      ∃ R'' : Finset (Fin n), R'' ⊆ R' ∧ treeP (leavesFn R'') (G' c))
  · cases h : xor sg c
    · exact Or.inl (fun _ => h)
    · exact Or.inr (Or.inl (fun _ => h))
  · intro R1 R2 u v hdisj hu hv
    have h1 : (∀ x, (u x && v c x) = false) ∨ (∀ x, (u x && v c x) = true) ∨
        ∃ R'' : Finset (Fin n), R'' ⊆ R1 ∪ R2 ∧ treeP (leavesFn R'') (fun x => u x && v c x) := by
      rcases hv with hvf | hvt | ⟨R'', hsub, htr⟩
      · exact Or.inl (fun x => by simp [hvf x])
      · refine Or.inr (Or.inr ⟨R1, Finset.subset_union_left, ?_⟩)
        have heq : (fun x => u x && v c x) = u := funext fun x => by simp [hvt x]
        rw [heq]; exact hu
      · refine Or.inr (Or.inr ⟨R1 ∪ R'', Finset.union_subset_union_right hsub, ?_⟩)
        have hdj : Disjoint R1 R'' := Finset.disjoint_of_subset_right hsub hdisj
        have hlv : leavesFn (R1 ∪ R'') = leavesFn R1 + leavesFn R'' := by
          rw [leavesFn, leavesFn, leavesFn, finset_union_val hdj, Multiset.map_add]
        rw [hlv]
        exact fun M hL hS => (hS _ _ _ _ (hu M hL hS) (htr M hL hS)).1
    have h2 : (∀ x, (u x || v c x) = false) ∨ (∀ x, (u x || v c x) = true) ∨
        ∃ R'' : Finset (Fin n), R'' ⊆ R1 ∪ R2 ∧ treeP (leavesFn R'') (fun x => u x || v c x) := by
      rcases hv with hvf | hvt | ⟨R'', hsub, htr⟩
      · refine Or.inr (Or.inr ⟨R1, Finset.subset_union_left, ?_⟩)
        have heq : (fun x => u x || v c x) = u := funext fun x => by simp [hvf x]
        rw [heq]; exact hu
      · exact Or.inr (Or.inl (fun x => by simp [hvt x]))
      · refine Or.inr (Or.inr ⟨R1 ∪ R'', Finset.union_subset_union_right hsub, ?_⟩)
        have hdj : Disjoint R1 R'' := Finset.disjoint_of_subset_right hsub hdisj
        have hlv : leavesFn (R1 ∪ R'') = leavesFn R1 + leavesFn R'' := by
          rw [leavesFn, leavesFn, leavesFn, finset_union_val hdj, Multiset.map_add]
        rw [hlv]
        exact fun M hL hS => (hS _ _ _ _ (hu M hL hS) (htr M hL hS)).2
    exact ⟨h1, h2⟩

private lemma stree1_to_stree {n : ℕ} {R : Finset (Fin n)} {sg : Bool} {G : Bool → W n → Bool}
    (hG : stree1 R sg G) (h : W n → Bool) :
    stree (R.val.map (fun i => (false, fun x : W n => x i)) + {(sg, h)}) (fun x => G (h x) x) := by
  apply hG (fun R' G' => stree (R'.val.map (fun i => (false, fun x : W n => x i)) + {(sg, h)}) (fun x => G' (h x) x))
  · intro M hL _; simpa using hL sg h
  · intro R1 R2 u v hdisj hu hv
    have hu' : stree (R1.val.map (fun i => (false, fun x : W n => x i))) u := by
      have hgen : stree ((leavesFn R1).map (fun g => (false, g))) u := by
        apply hu (fun s' h' => stree (s'.map (fun g => (false, g))) h')
        · intro g M hL _; simpa [xor_false_left] using hL false g
        · intro a b u1 u2 h1 h2
          exact ⟨fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (h1 M hL hS) (h2 M hL hS)).1,
                 fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (h1 M hL hS) (h2 M hL hS)).2⟩
      simpa [leavesFn, Multiset.map_map, Function.comp_def] using hgen
    have hlv : (R1 ∪ R2).val.map (fun i => (false, fun x : W n => x i)) + {(sg, h)} =
        R1.val.map (fun i => (false, fun x : W n => x i)) +
        (R2.val.map (fun i => (false, fun x : W n => x i)) + {(sg, h)}) := by
      rw [finset_union_val hdisj, Multiset.map_add, add_assoc]
    rw [hlv]
    exact ⟨fun M hL hS => (hS _ _ _ _ (hu' M hL hS) (hv M hL hS)).1,
           fun M hL hS => (hS _ _ _ _ (hu' M hL hS) (hv M hL hS)).2⟩

private lemma stree_ne_zero {n : ℕ} {s : Multiset (Bool × (W n → Bool))} {h : W n → Bool}
    (hs : stree s h) : s ≠ 0 := by
  apply hs (fun s' _ => s' ≠ 0)
  · intro b g; exact Multiset.singleton_ne_zero _
  · intro a b _ _ ha _
    exact ⟨fun h0 => ha (add_eq_zero.mp h0).1,
           fun h0 => ha (add_eq_zero.mp h0).1⟩

private lemma stree_dep_only {n : ℕ} {S : Finset (Fin n)} {sg : Fin n → Bool} {h : W n → Bool}
    (hs : stree (S.val.map (fun i => (sg i, fun x : W n => x i))) h) :
    ∀ x y : W n, (∀ i ∈ S, x i = y i) → h x = h y := by
  have hgen : (∀ p ∈ S.val.map (fun i => (sg i, fun x : W n => x i)),
      ∀ x y : W n, (∀ i ∈ S, x i = y i) → p.2 x = p.2 y) →
      ∀ x y : W n, (∀ i ∈ S, x i = y i) → h x = h y := by
    apply hs (fun s' h' => (∀ p ∈ s', ∀ x y : W n, (∀ i ∈ S, x i = y i) → p.2 x = p.2 y) →
        ∀ x y : W n, (∀ i ∈ S, x i = y i) → h' x = h' y)
    · intro b g hg x y hxy
      dsimp only
      have := hg (b, g) (Multiset.mem_singleton_self _) x y hxy
      dsimp only at this
      rw [this]
    · intro a b u v hu hv
      refine ⟨fun hab x y hxy => ?_, fun hab x y hxy => ?_⟩
      · dsimp only
        rw [hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x y hxy,
            hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x y hxy]
      · dsimp only
        rw [hu (fun p hp => hab p (Multiset.mem_add.mpr (Or.inl hp))) x y hxy,
            hv (fun p hp => hab p (Multiset.mem_add.mpr (Or.inr hp))) x y hxy]
  exact hgen (fun p hp x y hxy => by
    simp only [Multiset.mem_map, Finset.mem_val] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hxy i hi)

private lemma indep_of_mono_anti {n : ℕ} {i : Fin n} {g : W n → Bool}
    (hm : MonoVar i g) (ha : AntiVar i g) : IndepVar i g := by
  have hft : ∀ x : W n, g (Function.update x i false) = g (Function.update x i true) := by
    intro x
    cases h0 : g (Function.update x i false)
    · cases h1 : g (Function.update x i true)
      · rfl
      · exfalso; have := ha x h1; rw [h0] at this; exact Bool.noConfusion this
    · exact (hm x h0).symm
  intro x b
  have hcur : Function.update x i (x i) = x := Function.update_eq_self i x
  cases hx : x i <;> cases b
  · rw [← hx, hcur]
  · rw [← hft x, ← hx, hcur]
  · rw [hft x, ← hx, hcur]
  · rw [← hx, hcur]

private lemma not_indep_exists_flip {n : ℕ} {i : Fin n} {g : W n → Bool}
    (h : ¬ IndepVar i g) :
    ∃ x : W n, g (Function.update x i false) ≠ g (Function.update x i true) := by
  by_contra hno
  push_neg at hno
  apply h
  intro x b
  have hcur : Function.update x i (x i) = x := Function.update_eq_self i x
  cases hx : x i <;> cases b
  · rw [← hx, hcur]
  · rw [← hno x, ← hx, hcur]
  · rw [hno x, ← hx, hcur]
  · rw [← hx, hcur]

private def posLeaves {n : ℕ} (R : Finset (Fin n)) : Multiset (Bool × (W n → Bool)) :=
  R.val.map (fun i => (false, fun x : W n => x i))

private lemma varFn_inj {n : ℕ} {i j : Fin n}
    (h : (fun x : W n => x i) = (fun x : W n => x j)) : i = j := by
  have h1 := congrFun h (fun k => decide (k = i))
  exact (by simpa using h1.symm : j = i).symm

private lemma posLeaves_nodup {n : ℕ} (R : Finset (Fin n)) : (posLeaves R).Nodup := by
  refine Multiset.Nodup.map ?_ R.nodup
  intro i j hij
  exact varFn_inj (Prod.mk.inj hij).2

private lemma posLeaves_split {n : ℕ} {R : Finset (Fin n)} {a b : Multiset (Bool × (W n → Bool))}
    (hab : a + b = posLeaves R) :
    ∃ R1 R2 : Finset (Fin n), Disjoint R1 R2 ∧ R1 ∪ R2 = R ∧ a = posLeaves R1 ∧ b = posLeaves R2 := by
  letI : DecidablePred (fun i : Fin n => (false, fun x : W n => x i) ∈ a) := Classical.decPred _
  letI : DecidablePred (fun i : Fin n => (false, fun x : W n => x i) ∈ b) := Classical.decPred _
  have hnd : (a + b).Nodup := hab ▸ posLeaves_nodup R
  have ⟨hnda, hndb, hdj⟩ := Multiset.nodup_add.mp hnd
  refine ⟨R.filter (fun i => (false, fun x : W n => x i) ∈ a),
          R.filter (fun i => (false, fun x : W n => x i) ∈ b), ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h0 : {(false, fun x : W n => x i)} = (0 : Multiset (Bool × (W n → Bool))) :=
      le_bot_iff.mp (hdj (Multiset.singleton_le.mpr (Finset.mem_filter.mp hi1).2)
                         (Multiset.singleton_le.mpr (Finset.mem_filter.mp hi2).2))
    exact Multiset.singleton_ne_zero _ h0
  · ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      have hm : (false, fun x : W n => x i) ∈ a + b := by
        rw [hab]; exact Multiset.mem_map_of_mem _ hi
      rcases Multiset.mem_add.mp hm with h1 | h2
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, h2⟩
  · refine (Multiset.Nodup.ext hnda (posLeaves_nodup _)).mpr (fun p => ?_)
    constructor
    · intro hp
      have hm : p ∈ posLeaves R := by rw [← hab]; exact Multiset.mem_add.mpr (Or.inl hp)
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨hi, hp⟩), rfl⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp
      exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  · refine (Multiset.Nodup.ext hndb (posLeaves_nodup _)).mpr (fun p => ?_)
    constructor
    · intro hp
      have hm : p ∈ posLeaves R := by rw [← hab]; exact Multiset.mem_add.mpr (Or.inr hp)
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨hi, hp⟩), rfl⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp
      exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2

private lemma stree_posLeaves_to_treeP {n : ℕ} {R : Finset (Fin n)} {u : W n → Bool}
    (hs : stree (posLeaves R) u) : treeP (leavesFn R) u := by
  have hpos : ∀ p ∈ posLeaves R, p.1 = false := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp; rfl
  have h1 := stree_all_pos hs hpos
  have hmap : (posLeaves R).map Prod.snd = leavesFn R := by
    simp [posLeaves, leavesFn, Multiset.map_map, Function.comp_def]
  rw [hmap] at h1
  exact h1

private lemma stree_to_stree1 {n : ℕ} {s : Multiset (Bool × (W n → Bool))} {f : W n → Bool}
    (hs : stree s f) :
    ∀ (R : Finset (Fin n)) (sg : Bool) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s = posLeaves R + {(sg, h)} →
      ∃ G : Bool → W n → Bool, stree1 R sg G ∧ ∀ x : W n, f x = G (h x) x := by
  have hgen : stree s f ∧ ∀ (R : Finset (Fin n)) (sg : Bool) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s = posLeaves R + {(sg, h)} →
      ∃ G : Bool → W n → Bool, stree1 R sg G ∧ ∀ x : W n, f x = G (h x) x := by
    apply hs (fun s' f' => stree s' f' ∧ ∀ (R : Finset (Fin n)) (sg : Bool) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s' = posLeaves R + {(sg, h)} →
      ∃ G : Bool → W n → Bool, stree1 R sg G ∧ ∀ x : W n, f' x = G (h x) x)
    · intro b g
      refine ⟨fun M hL _ => hL b g, fun R sg h _ heq => ?_⟩
      have hcard : 1 = R.card + 1 := by
        have := congrArg Multiset.card heq
        simpa [posLeaves] using this
      have hR : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hR
      simp only [posLeaves, Finset.empty_val, Multiset.map_zero, zero_add] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.singleton_inj.mp heq)
      exact ⟨fun z _ => xor b z, fun M h0 _ => h0, fun _ => rfl⟩
    · intro a b u v ⟨hau, ihu⟩ ⟨hbv, ihv⟩
      have hstep : ∀ (op : Bool) (R : Finset (Fin n)) (sg : Bool) (h : W n → Bool),
          (∀ j ∈ R, h ≠ fun x => x j) →
          a + b = posLeaves R + {(sg, h)} →
          ∃ G : Bool → W n → Bool, stree1 R sg G ∧
            ∀ x : W n, (if op then u x || v x else u x && v x) = G (h x) x := by
        intro op R sg h hne heq
        have hmem : (sg, h) ∈ a + b := by rw [heq]; simp
        rcases Multiset.mem_add.mp hmem with ha | hb
        · obtain ⟨a', rfl⟩ := Multiset.exists_cons_of_mem ha
          have heq' : a' + b = posLeaves R := by
            have h1 : (sg, h) ::ₘ (a' + b) = (sg, h) ::ₘ posLeaves R := by
              rw [← Multiset.cons_add, heq, add_comm, Multiset.singleton_add]
            exact mset_cons_cancel h1
          obtain ⟨R1, R2, hdisj, hunion, ha', hb'⟩ := posLeaves_split heq'
          have hv' : treeP (leavesFn R2) v := stree_posLeaves_to_treeP (hb' ▸ hbv)
          obtain ⟨G1, hG1, hfeq⟩ := ihu R1 sg h (fun j hj => hne j (hunion ▸ Finset.mem_union_left _ hj))
            (by rw [ha', add_comm, Multiset.singleton_add])
          rw [← hunion, Finset.union_comm]
          cases op
          · refine ⟨fun z x => v x && G1 z x,
              fun M h0 hS => (hS R2 R1 v G1 hdisj.symm hv' (hG1 M h0 hS)).1, fun x => ?_⟩
            simp [hfeq x, Bool.and_comm]
          · refine ⟨fun z x => v x || G1 z x,
              fun M h0 hS => (hS R2 R1 v G1 hdisj.symm hv' (hG1 M h0 hS)).2, fun x => ?_⟩
            simp [hfeq x, Bool.or_comm]
        · obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hb
          have heq' : a + b' = posLeaves R := by
            have h1 : (sg, h) ::ₘ (a + b') = (sg, h) ::ₘ posLeaves R := by
              rw [← Multiset.add_cons, heq, add_comm, Multiset.singleton_add]
            exact mset_cons_cancel h1
          obtain ⟨R1, R2, hdisj, hunion, ha', hb'⟩ := posLeaves_split heq'
          have hu' : treeP (leavesFn R1) u := stree_posLeaves_to_treeP (ha' ▸ hau)
          obtain ⟨G2, hG2, hfeq⟩ := ihv R2 sg h (fun j hj => hne j (hunion ▸ Finset.mem_union_right _ hj))
            (by rw [hb', add_comm, Multiset.singleton_add])
          rw [← hunion]
          cases op
          · refine ⟨fun z x => u x && G2 z x,
              fun M h0 hS => (hS R1 R2 u G2 hdisj hu' (hG2 M h0 hS)).1, fun x => ?_⟩
            simp [hfeq x]
          · refine ⟨fun z x => u x || G2 z x,
              fun M h0 hS => (hS R1 R2 u G2 hdisj hu' (hG2 M h0 hS)).2, fun x => ?_⟩
            simp [hfeq x]
      refine ⟨⟨fun M hL hS => (hS _ _ _ _ (hau M hL hS) (hbv M hL hS)).1,
               fun R sg h hne heq => by simpa using hstep false R sg h hne heq⟩,
              ⟨fun M hL hS => (hS _ _ _ _ (hau M hL hS) (hbv M hL hS)).2,
               fun R sg h hne heq => by simpa using hstep true R sg h hne heq⟩⟩
  exact hgen.2

private lemma stree_split2 {n : ℕ} {s : Multiset (Bool × (W n → Bool))} {f : W n → Bool}
    (hs : stree s f) :
    ∀ (R : Finset (Fin n)) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s = posLeaves R + {(false, h), (true, h)} →
      ∃ (R_out R1 R2 : Finset (Fin n)) (op : Bool) (C_out G1 G2 : Bool → W n → Bool),
        Disjoint R_out (R1 ∪ R2) ∧ Disjoint R1 R2 ∧ R_out ∪ (R1 ∪ R2) = R ∧
        stree1 R_out false C_out ∧ stree1 R1 false G1 ∧ stree1 R2 true G2 ∧
        ∀ x : W n, f x = C_out (if op then G1 (h x) x || G2 (h x) x else G1 (h x) x && G2 (h x) x) x := by
  have hgen : stree s f ∧ ∀ (R : Finset (Fin n)) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s = posLeaves R + {(false, h), (true, h)} →
      ∃ (R_out R1 R2 : Finset (Fin n)) (op : Bool) (C_out G1 G2 : Bool → W n → Bool),
        Disjoint R_out (R1 ∪ R2) ∧ Disjoint R1 R2 ∧ R_out ∪ (R1 ∪ R2) = R ∧
        stree1 R_out false C_out ∧ stree1 R1 false G1 ∧ stree1 R2 true G2 ∧
        ∀ x : W n, f x = C_out (if op then G1 (h x) x || G2 (h x) x else G1 (h x) x && G2 (h x) x) x := by
    apply hs (fun s' f' => stree s' f' ∧ ∀ (R : Finset (Fin n)) (h : W n → Bool),
      (∀ j ∈ R, h ≠ fun x => x j) →
      s' = posLeaves R + {(false, h), (true, h)} →
      ∃ (R_out R1 R2 : Finset (Fin n)) (op : Bool) (C_out G1 G2 : Bool → W n → Bool),
        Disjoint R_out (R1 ∪ R2) ∧ Disjoint R1 R2 ∧ R_out ∪ (R1 ∪ R2) = R ∧
        stree1 R_out false C_out ∧ stree1 R1 false G1 ∧ stree1 R2 true G2 ∧
        ∀ x : W n, f' x = C_out (if op then G1 (h x) x || G2 (h x) x else G1 (h x) x && G2 (h x) x) x)
    · intro b g
      refine ⟨fun M hL _ => hL b g, fun R h _ heq => ?_⟩
      have hcard := congrArg Multiset.card heq
      simp [posLeaves] at hcard
    · intro a b u v ⟨hau, ihu⟩ ⟨hbv, ihv⟩
      have hstep : ∀ (op0 : Bool) (R : Finset (Fin n)) (h : W n → Bool),
          (∀ j ∈ R, h ≠ fun x => x j) →
          a + b = posLeaves R + {(false, h), (true, h)} →
          ∃ (R_out R1 R2 : Finset (Fin n)) (op : Bool) (C_out G1 G2 : Bool → W n → Bool),
            Disjoint R_out (R1 ∪ R2) ∧ Disjoint R1 R2 ∧ R_out ∪ (R1 ∪ R2) = R ∧
            stree1 R_out false C_out ∧ stree1 R1 false G1 ∧ stree1 R2 true G2 ∧
            ∀ x : W n, (if op0 then u x || v x else u x && v x) =
              C_out (if op then G1 (h x) x || G2 (h x) x else G1 (h x) x && G2 (h x) x) x := by
        intro op0 R h hne heq
        have hpair : posLeaves R + {(false, h), (true, h)} = (false, h) ::ₘ (true, h) ::ₘ posLeaves R := by
          rw [add_comm]
          change (false, h) ::ₘ {(true, h)} + posLeaves R = _
          rw [Multiset.cons_add, Multiset.singleton_add]
        have hmf : (false, h) ∈ a + b := by rw [heq]; simp
        have hmt : (true, h) ∈ a + b := by rw [heq]; simp
        rcases Multiset.mem_add.mp hmf with hfa | hfb <;> rcases Multiset.mem_add.mp hmt with hta | htb
        · obtain ⟨a1, rfl⟩ := Multiset.exists_cons_of_mem hfa
          have hta1 : (true, h) ∈ a1 := by
            rcases Multiset.mem_cons.mp hta with heq0 | h1
            · exact absurd (Prod.mk.inj heq0).1 Bool.noConfusion
            · exact h1
          obtain ⟨a2, rfl⟩ := Multiset.exists_cons_of_mem hta1
          have heq' : a2 + b = posLeaves R := by
            have h1 : (false, h) ::ₘ (true, h) ::ₘ (a2 + b) = (false, h) ::ₘ (true, h) ::ₘ posLeaves R := by
              rw [← Multiset.cons_add, ← Multiset.cons_add, heq, hpair]
            exact mset_cons_cancel (mset_cons_cancel h1)
          obtain ⟨Ra, Rb, hdj, hun, ha2, hb'⟩ := posLeaves_split heq'
          have hv' : treeP (leavesFn Rb) v := stree_posLeaves_to_treeP (hb' ▸ hbv)
          have hpairA : (false, h) ::ₘ (true, h) ::ₘ a2 = posLeaves Ra + {(false, h), (true, h)} := by
            rw [ha2, add_comm]
            change _ = (false, h) ::ₘ {(true, h)} + posLeaves Ra
            rw [Multiset.cons_add, Multiset.singleton_add]
          obtain ⟨Ro, R1, R2, op, Co, G1, G2, hdo, hd12, huo, hCo, hG1, hG2, hfeq⟩ :=
            ihu Ra h (fun j hj => hne j (hun ▸ Finset.mem_union_left _ hj)) hpairA
          have hdj_b_o : Disjoint Rb Ro := Finset.disjoint_of_subset_right (huo ▸ Finset.subset_union_left) hdj.symm
          have hdj_b_12 : Disjoint Rb (R1 ∪ R2) := Finset.disjoint_of_subset_right (huo ▸ Finset.subset_union_right) hdj.symm
          refine ⟨Rb ∪ Ro, R1, R2, op,
            (if op0 then fun z x => v x || Co z x else fun z x => v x && Co z x), G1, G2,
            Finset.disjoint_union_left.mpr ⟨hdj_b_12, hdo⟩, hd12,
            by rw [Finset.union_assoc, huo, Finset.union_comm, hun], ?_, hG1, hG2, fun x => ?_⟩
          · cases op0
            · exact fun M h0 hS => (hS Rb Ro v Co hdj_b_o hv' (hCo M h0 hS)).1
            · exact fun M h0 hS => (hS Rb Ro v Co hdj_b_o hv' (hCo M h0 hS)).2
          · cases op0 <;> simp [hfeq x, Bool.and_comm, Bool.or_comm]
        · obtain ⟨a', rfl⟩ := Multiset.exists_cons_of_mem hfa
          obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem htb
          have heq' : a' + b' = posLeaves R := by
            have h1 : (false, h) ::ₘ (true, h) ::ₘ (a' + b') = (false, h) ::ₘ (true, h) ::ₘ posLeaves R := by
              rw [← Multiset.add_cons, ← Multiset.cons_add, heq, hpair]
            exact mset_cons_cancel (mset_cons_cancel h1)
          obtain ⟨R1, R2, hdj, hun, ha', hb'⟩ := posLeaves_split heq'
          obtain ⟨G1, hG1, hu1⟩ := stree_to_stree1 hau R1 false h
            (fun j hj => hne j (hun ▸ Finset.mem_union_left _ hj)) (by rw [ha', add_comm, Multiset.singleton_add])
          obtain ⟨G2, hG2, hv2⟩ := stree_to_stree1 hbv R2 true h
            (fun j hj => hne j (hun ▸ Finset.mem_union_right _ hj)) (by rw [hb', add_comm, Multiset.singleton_add])
          refine ⟨∅, R1, R2, op0, (fun z _ => xor false z), G1, G2,
            Finset.disjoint_empty_left _, hdj, by simpa using hun, fun M h0 _ => h0, hG1, hG2, fun x => ?_⟩
          cases op0 <;> simp [hu1 x, hv2 x, xor_false_left]
        · obtain ⟨a', rfl⟩ := Multiset.exists_cons_of_mem hta
          obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hfb
          have heq' : a' + b' = posLeaves R := by
            have h1 : (false, h) ::ₘ (true, h) ::ₘ (a' + b') = (false, h) ::ₘ (true, h) ::ₘ posLeaves R := by
              rw [Multiset.cons_swap, ← Multiset.add_cons, ← Multiset.cons_add, heq, hpair]
            exact mset_cons_cancel (mset_cons_cancel h1)
          obtain ⟨R2, R1, hdj, hun, ha', hb'⟩ := posLeaves_split heq'
          obtain ⟨G2, hG2, hu2⟩ := stree_to_stree1 hau R2 true h
            (fun j hj => hne j (hun ▸ Finset.mem_union_left _ hj)) (by rw [ha', add_comm, Multiset.singleton_add])
          obtain ⟨G1, hG1, hv1⟩ := stree_to_stree1 hbv R1 false h
            (fun j hj => hne j (hun ▸ Finset.mem_union_right _ hj)) (by rw [hb', add_comm, Multiset.singleton_add])
          refine ⟨∅, R1, R2, op0, (fun z _ => xor false z), G1, G2,
            Finset.disjoint_empty_left _, hdj.symm, by rw [Finset.empty_union, Finset.union_comm, hun],
            fun M h0 _ => h0, hG1, hG2, fun x => ?_⟩
          cases op0 <;> simp [hu2 x, hv1 x, xor_false_left, Bool.and_comm, Bool.or_comm]
        · obtain ⟨b1, rfl⟩ := Multiset.exists_cons_of_mem hfb
          have htb1 : (true, h) ∈ b1 := by
            rcases Multiset.mem_cons.mp htb with heq0 | h1
            · exact absurd (Prod.mk.inj heq0).1 Bool.noConfusion
            · exact h1
          obtain ⟨b2, rfl⟩ := Multiset.exists_cons_of_mem htb1
          have heq' : a + b2 = posLeaves R := by
            have h1 : (false, h) ::ₘ (true, h) ::ₘ (a + b2) = (false, h) ::ₘ (true, h) ::ₘ posLeaves R := by
              rw [← Multiset.add_cons, ← Multiset.add_cons, heq, hpair]
            exact mset_cons_cancel (mset_cons_cancel h1)
          obtain ⟨Ra, Rb, hdj, hun, ha', hb2⟩ := posLeaves_split heq'
          have hu' : treeP (leavesFn Ra) u := stree_posLeaves_to_treeP (ha' ▸ hau)
          have hpairB : (false, h) ::ₘ (true, h) ::ₘ b2 = posLeaves Rb + {(false, h), (true, h)} := by
            rw [hb2, add_comm]
            change _ = (false, h) ::ₘ {(true, h)} + posLeaves Rb
            rw [Multiset.cons_add, Multiset.singleton_add]
          obtain ⟨Ro, R1, R2, op, Co, G1, G2, hdo, hd12, huo, hCo, hG1, hG2, hfeq⟩ :=
            ihv Rb h (fun j hj => hne j (hun ▸ Finset.mem_union_right _ hj)) hpairB
          have hdj_a_o : Disjoint Ra Ro := Finset.disjoint_of_subset_right (huo ▸ Finset.subset_union_left) hdj
          have hdj_a_12 : Disjoint Ra (R1 ∪ R2) := Finset.disjoint_of_subset_right (huo ▸ Finset.subset_union_right) hdj
          refine ⟨Ra ∪ Ro, R1, R2, op,
            (if op0 then fun z x => u x || Co z x else fun z x => u x && Co z x), G1, G2,
            Finset.disjoint_union_left.mpr ⟨hdj_a_12, hdo⟩, hd12,
            by rw [Finset.union_assoc, huo, hun], ?_, hG1, hG2, fun x => ?_⟩
          · cases op0
            · exact fun M h0 hS => (hS Ra Ro u Co hdj_a_o hu' (hCo M h0 hS)).1
            · exact fun M h0 hS => (hS Ra Ro u Co hdj_a_o hu' (hCo M h0 hS)).2
          · cases op0 <;> simp [hfeq x]
      refine ⟨⟨fun M hL hS => (hS _ _ _ _ (hau M hL hS) (hbv M hL hS)).1,
               fun R h hne heq => by simpa using hstep false R h hne heq⟩,
              ⟨fun M hL hS => (hS _ _ _ _ (hau M hL hS) (hbv M hL hS)).2,
               fun R h hne heq => by simpa using hstep true R h hne heq⟩⟩
  exact hgen.2

private lemma stree1_comp {n : ℕ} {Ro Ri : Finset (Fin n)} {sg : Bool}
    {Co Gi : Bool → W n → Bool}
    (hCo : stree1 Ro false Co) (hGi : stree1 Ri sg Gi) (hdj : Disjoint Ro Ri) :
    stree1 (Ro ∪ Ri) sg (fun z x => Co (Gi z x) x) := by
  have hgen : Disjoint Ro Ri → stree1 (Ro ∪ Ri) sg (fun z x => Co (Gi z x) x) := by
    apply hCo (fun Ro' Co' => Disjoint Ro' Ri → stree1 (Ro' ∪ Ri) sg (fun z x => Co' (Gi z x) x))
    · intro _
      simpa [xor_false_left] using hGi
    · intro R1 R2 u v h12 hu hv
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · have h1i : Disjoint R1 Ri := Finset.disjoint_of_subset_left Finset.subset_union_left hd
        have h2i : Disjoint R2 Ri := Finset.disjoint_of_subset_left Finset.subset_union_right hd
        have hsub := hv h2i
        rw [Finset.union_assoc]
        exact fun M h0 hS => (hS R1 (R2 ∪ Ri) u (fun z x => v (Gi z x) x)
          (Finset.disjoint_union_right.mpr ⟨h12, h1i⟩) hu (hsub M h0 hS)).1
      · have h1i : Disjoint R1 Ri := Finset.disjoint_of_subset_left Finset.subset_union_left hd
        have h2i : Disjoint R2 Ri := Finset.disjoint_of_subset_left Finset.subset_union_right hd
        have hsub := hv h2i
        rw [Finset.union_assoc]
        exact fun M h0 hS => (hS R1 (R2 ∪ Ri) u (fun z x => v (Gi z x) x)
          (Finset.disjoint_union_right.mpr ⟨h12, h1i⟩) hu (hsub M h0 hS)).2
  exact hgen hdj

private lemma stree_force_all_pos {n : ℕ} {sg : Fin n → Bool} {f : W n → Bool}
    (hs : stree (Finset.univ.val.map (fun i => (sg i, fun x : W n => x i))) f)
    (hmono : ∀ i : Fin n, MonoVar i f)
    (hdep : ∀ i : Fin n, ¬ IndepVar i f) :
    treeP (leavesFn Finset.univ) f := by
  have hsg : ∀ i : Fin n, sg i = false := by
    intro i
    cases hsi : sg i
    · rfl
    · exfalso
      have ha : AntiVar i f := stree_anti hs (fun p hp => by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hp
        by_cases hji : j = i
        · subst hji
          exact Or.inr ⟨hsi, fun x hx => by simpa using hx⟩
        · have hind : IndepVar i (fun x : W n => x j) := fun x b => by
            simp [Function.update_of_ne hji]
          cases hsj : sg j
          · exact Or.inl ⟨rfl, anti_of_indep hind⟩
          · exact Or.inr ⟨rfl, mono_of_indep hind⟩)
      exact hdep i (indep_of_mono_anti (hmono i) ha)
  have heq : Finset.univ.val.map (fun i => (sg i, fun x : W n => x i)) = posLeaves Finset.univ := by
    simp [posLeaves, hsg]
  rw [heq] at hs
  exact stree_posLeaves_to_treeP hs

private lemma stree_caseB {n : ℕ} {R S : Finset (Fin n)} {sgS : Fin n → Bool} {h f : W n → Bool}
    (hdisj : Disjoint R S) (huniv : R ∪ S = Finset.univ)
    (hslow : stree (S.val.map (fun i => (sgS i, fun x : W n => x i))) h)
    (hup : stree (posLeaves R + {(false, h), (true, h)}) f)
    (hmono : ∀ i : Fin n, MonoVar i f)
    (hdep : ∀ i : Fin n, ¬ IndepVar i f) :
    treeP (leavesFn Finset.univ) f := by
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    exact stree_ne_zero hslow (by simp)
  obtain ⟨i0, hi0S⟩ := hSne
  have hdep_h_i0 : ¬ IndepVar i0 h := by
    intro hind
    apply hdep i0
    refine stree_indep hup (fun p hp => ?_)
    rcases Multiset.mem_add.mp hp with hpR | hpH
    · obtain ⟨j, hjR, rfl⟩ := Multiset.mem_map.mp hpR
      have hne : j ≠ i0 := fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hjR) hi0S
      intro x b; simp [Function.update_of_ne hne]
    · rcases Multiset.mem_cons.mp hpH with rfl | hpH2
      · exact hind
      · rw [Multiset.mem_singleton.mp hpH2]; exact hind
  have hne_R : ∀ j ∈ R, h ≠ fun x => x j := by
    intro j hjR heq
    apply hdep_h_i0
    rw [heq]
    have hne : j ≠ i0 := fun hji => Finset.disjoint_left.mp hdisj (hji ▸ hjR) hi0S
    intro x b; simp [Function.update_of_ne hne]
  have hfinish : ∀ (R' : Finset (Fin n)) (sg0 : Bool) (G : Bool → W n → Bool),
      R' ⊆ R → stree1 R' sg0 G → (∀ x, f x = G (h x) x) → treeP (leavesFn Finset.univ) f := by
    intro R' sg0 G hsub hG hfeq
    have hR'eq : R' = R := by
      ext j
      constructor
      · exact fun hj => hsub hj
      · intro hjR
        by_contra hjR'
        apply hdep j
        have hjS : j ∉ S := Finset.disjoint_left.mp hdisj hjR
        intro x b
        rw [hfeq, hfeq]
        have hh : h (Function.update x j b) = h x :=
          stree_dep_only hslow _ _ (fun k hk => by
            have hkj : k ≠ j := fun h => hjS (h ▸ hk)
            simp [Function.update_of_ne hkj])
        rw [hh]
        exact stree1_dep_only hG (h x) _ _ (fun k hk => by
          have hkj : k ≠ j := fun h => hjR' (h ▸ hk)
          simp [Function.update_of_ne hkj])
    rw [hR'eq] at hG
    have hf1 : stree (posLeaves R + {(sg0, h)}) f := by
      have : f = fun x => G (h x) x := funext hfeq
      rw [this]
      exact stree1_to_stree hG h
    have hf2 : stree (posLeaves R + S.val.map (fun i => (xor sg0 (sgS i), fun x : W n => x i))) f := by
      cases sg0
      · have h1 := stree_subst (sg := false) hslow hf1 (posLeaves R) rfl
        simpa [xor_false_left] using h1
      · have hneg : stree (S.val.map (fun i => (!(sgS i), fun x : W n => x i))) (fun x => !(h x)) := by
          simpa [Multiset.map_map, Function.comp_def] using stree_neg hslow
        have h1 : stree (posLeaves R + {(false, fun x => !(h x))}) f := by
          letI := Classical.decEq (W n → Bool)
          have hgen : ∀ s0 f0, stree s0 f0 →
              stree (s0.map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p)) f0 := by
            intro s0 f0 hs0
            apply hs0 (fun s' f' => stree (s'.map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p)) f')
            · intro b g
              by_cases hbg : b = true ∧ g = h
              · obtain ⟨hb, hg⟩ := hbg
                rw [hb, hg]
                simp only [Multiset.map_singleton, and_self, ↓reduceIte]
                have heq : (fun x => xor true (h x)) = (fun x => xor false (!(h x))) := funext fun x => by simp
                rw [heq]; exact fun M hL _ => hL false (fun x => !(h x))
              · simp only [Multiset.map_singleton, hbg, ↓reduceIte]
                exact fun M hL _ => hL b g
            · intro a b u v hu hv
              exact ⟨fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (hu M hL hS) (hv M hL hS)).1,
                     fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (hu M hL hS) (hv M hL hS)).2⟩
          have h2 := hgen _ _ hf1
          have hm : (posLeaves R + {(true, h)}).map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p) =
              posLeaves R + {(false, fun x => !(h x))} := by
            rw [Multiset.map_add, Multiset.map_singleton]
            have hL : (posLeaves R).map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p) = posLeaves R := by
              simp [posLeaves, Multiset.map_map]
            rw [hL]; simp
          rwa [hm] at h2
        have h3 := stree_subst (sg := false) hneg h1 (posLeaves R) rfl
        simpa [xor_true_left] using h3
    letI : DecidablePred (· ∈ R) := Classical.decPred _
    let sgAll : Fin n → Bool := fun i => if i ∈ R then false else xor sg0 (sgS i)
    have hmap : Finset.univ.val.map (fun i => (sgAll i, fun x : W n => x i)) =
        posLeaves R + S.val.map (fun i => (xor sg0 (sgS i), fun x : W n => x i)) := by
      rw [← huniv, finset_union_val hdisj, Multiset.map_add]
      congr 1
      · simp only [posLeaves, sgAll]
        exact Multiset.map_congr rfl (fun i hi => by simp [Finset.mem_val.mp hi])
      · exact Multiset.map_congr rfl (fun i hi => by
          have hni : i ∉ R := Finset.disjoint_right.mp hdisj (Finset.mem_val.mp hi)
          simp [sgAll, hni])
    rw [← hmap] at hf2
    exact stree_force_all_pos hf2 hmono hdep
  obtain ⟨Ro, R1, R2, op, Co, G1, G2, hdo, hd12, huo, hCo, hG1, hG2, hfeq⟩ :=
    stree_split2 hup R h hne_R rfl
  have hdj_o_1 : Disjoint Ro R1 := Finset.disjoint_of_subset_right Finset.subset_union_left hdo
  have hdj_o_2 : Disjoint Ro R2 := Finset.disjoint_of_subset_right Finset.subset_union_right hdo
  have hsub_o : Ro ⊆ R := huo ▸ Finset.subset_union_left
  have hsub_1 : R1 ⊆ R := huo ▸ Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have hsub_2 : R2 ⊆ R := huo ▸ Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have hkill_const : ∀ (c : Bool), (∀ x, f x = Co c x) → False := by
    intro c hfc
    apply hdep i0
    have hi0o : i0 ∉ Ro := fun hmem => Finset.disjoint_left.mp hdisj (hsub_o hmem) hi0S
    intro x b
    rw [hfc, hfc]
    exact stree1_dep_only hCo c _ _ (fun k hk => by
      have hne : k ≠ i0 := fun heq => hi0o (heq ▸ hk)
      simp [Function.update_of_ne hne])
  letI : DecidablePred (· ∈ Ro) := Classical.decPred _
  letI : DecidablePred (· ∈ R1) := Classical.decPred _
  letI : DecidablePred (· ∈ R2) := Classical.decPred _
  obtain ⟨xo, hxo⟩ := stree1_sens hCo
  obtain ⟨y1, hy1⟩ := stree1_sens hG1
  obtain ⟨y2, hy2⟩ := stree1_sens hG2
  obtain ⟨xs, hxs⟩ := not_indep_exists_flip hdep_h_i0
  have hpatch : ∀ (a1 a2 : W n) (b : Bool),
      let x : W n := fun k => if k ∈ Ro then xo k else if k ∈ R1 then a1 k else if k ∈ R2 then a2 k else Function.update xs i0 b k
      Co (if op then G1 (h x) x || G2 (h x) x else G1 (h x) x && G2 (h x) x) x =
        (if op then G1 (h (Function.update xs i0 b)) a1 || G2 (h (Function.update xs i0 b)) a2
         else G1 (h (Function.update xs i0 b)) a1 && G2 (h (Function.update xs i0 b)) a2) := by
    intro a1 a2 b
    dsimp only
    set x : W n := fun k => if k ∈ Ro then xo k else if k ∈ R1 then a1 k else if k ∈ R2 then a2 k else Function.update xs i0 b k
    have hh : h x = h (Function.update xs i0 b) := stree_dep_only hslow _ _ (fun k hkS => by
      have hko : k ∉ Ro := fun hm => Finset.disjoint_left.mp hdisj (hsub_o hm) hkS
      have hk1 : k ∉ R1 := fun hm => Finset.disjoint_left.mp hdisj (hsub_1 hm) hkS
      have hk2 : k ∉ R2 := fun hm => Finset.disjoint_left.mp hdisj (hsub_2 hm) hkS
      simp [x, hko, hk1, hk2])
    have hCo_x : ∀ w, Co w x = w := fun w => by
      rw [stree1_dep_only hCo w x xo (fun k hk => by simp [x, hk]), hxo w]
      exact xor_false_left w
    have hG1_x : ∀ z, G1 z x = G1 z a1 := fun z =>
      stree1_dep_only hG1 z x a1 (fun k hk => by
        have hko : k ∉ Ro := Finset.disjoint_right.mp hdj_o_1 hk
        simp [x, hko, hk])
    have hG2_x : ∀ z, G2 z x = G2 z a2 := fun z =>
      stree1_dep_only hG2 z x a2 (fun k hk => by
        have hko : k ∉ Ro := Finset.disjoint_right.mp hdj_o_2 hk
        have hk1 : k ∉ R1 := Finset.disjoint_right.mp hd12 hk
        simp [x, hko, hk1, hk])
    rw [hCo_x, hh, hG1_x, hG2_x]
  have hupd_patch : ∀ (a1 a2 : W n) (b : Bool),
      Function.update (fun k => if k ∈ Ro then xo k else if k ∈ R1 then a1 k else if k ∈ R2 then a2 k else xs k) i0 b =
      (fun k => if k ∈ Ro then xo k else if k ∈ R1 then a1 k else if k ∈ R2 then a2 k else Function.update xs i0 b k) := by
    intro a1 a2 b
    funext k
    by_cases hki : k = i0
    · subst hki
      have hko : k ∉ Ro := fun hm => Finset.disjoint_left.mp hdisj (hsub_o hm) hi0S
      have hk1 : k ∉ R1 := fun hm => Finset.disjoint_left.mp hdisj (hsub_1 hm) hi0S
      have hk2 : k ∉ R2 := fun hm => Finset.disjoint_left.mp hdisj (hsub_2 hm) hi0S
      simp [hko, hk1, hk2]
    · simp [Function.update_of_ne hki]
  cases op
  · rcases stree1_force_true_or_and hG1 with ⟨x1, hx1⟩ | hpure1
    · rcases stree1_force_true_or_and hG2 with ⟨x2, hx2⟩ | hpure2
      · exfalso
        have hA : ∀ b, f (Function.update (fun k => if k ∈ Ro then xo k else if k ∈ R1 then y1 k else if k ∈ R2 then x2 k else xs k) i0 b) =
            h (Function.update xs i0 b) := fun b => by
          rw [hupd_patch, hfeq, hpatch y1 x2 b]
          simp [hy1, hx2, xor_false_left]
        have hB : ∀ b, f (Function.update (fun k => if k ∈ Ro then xo k else if k ∈ R1 then x1 k else if k ∈ R2 then y2 k else xs k) i0 b) =
            !(h (Function.update xs i0 b)) := fun b => by
          rw [hupd_patch, hfeq, hpatch x1 y2 b]
          simp [hx1, hy2, xor_true_left]
        cases hz0 : h (Function.update xs i0 false) <;> cases hz1 : h (Function.update xs i0 true)
        · exact hxs (hz0.trans hz1.symm)
        · have hmB := hmono i0 (fun k => if k ∈ Ro then xo k else if k ∈ R1 then x1 k else if k ∈ R2 then y2 k else xs k)
            (by rw [hB false, hz0]; rfl)
          rw [hB true, hz1] at hmB; exact Bool.noConfusion hmB
        · have hmA := hmono i0 (fun k => if k ∈ Ro then xo k else if k ∈ R1 then y1 k else if k ∈ R2 then x2 k else xs k)
            (by rw [hA false, hz0])
          rw [hA true, hz1] at hmA; exact Bool.noConfusion hmA
        · exact hxs (hz0.trans hz1.symm)
      · have hG2t : ∀ x, G2 true x = false := fun x => by
          cases h2 : G2 true x
          · rfl
          · have := hpure2 true x h2; simp at this
        have hred : ∀ x, f x = Co (G1 false x && G2 (h x) x) x := fun x => by
          rw [hfeq x]; cases hh : h x <;> simp [hG2t x]
        rcases stree1_const_kill (c := false) hG1 with h1f | h1t | ⟨R1', hsub1, htr1⟩
        · exact False.elim (hkill_const false (fun x => by rw [hred x, h1f x]; rfl))
        · exact hfinish (Ro ∪ R2) true (fun z x => Co (G2 z x) x)
            (Finset.union_subset hsub_o hsub_2) (stree1_comp hCo hG2 hdj_o_2)
            (fun x => by rw [hred x, h1t x]; rfl)
        · have hdj12' : Disjoint R1' R2 := Finset.disjoint_of_subset_left hsub1 hd12
          have hG2' : stree1 (R1' ∪ R2) true (fun z x => G1 false x && G2 z x) :=
            fun M h0 hS => (hS R1' R2 (G1 false) G2 hdj12' htr1 (hG2 M h0 hS)).1
          have hdj_o_12' : Disjoint Ro (R1' ∪ R2) :=
            Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right hsub1 hdj_o_1, hdj_o_2⟩
          exact hfinish (Ro ∪ (R1' ∪ R2)) true (fun z x => Co (G1 false x && G2 z x) x)
            (Finset.union_subset hsub_o (Finset.union_subset (Finset.Subset.trans hsub1 hsub_1) hsub_2))
            (stree1_comp hCo hG2' hdj_o_12') hred
    · have hG1f : ∀ x, G1 false x = false := fun x => by
        cases h1 : G1 false x
        · rfl
        · have := hpure1 false x h1; simp at this
      have hred : ∀ x, f x = Co (G2 true x && G1 (h x) x) x := fun x => by
        rw [hfeq x]; cases hh : h x <;> simp [hG1f x, Bool.and_comm]
      rcases stree1_const_kill (c := true) hG2 with h2f | h2t | ⟨R2', hsub2, htr2⟩
      · exact False.elim (hkill_const false (fun x => by rw [hred x, h2f x]; rfl))
      · exact hfinish (Ro ∪ R1) false (fun z x => Co (G1 z x) x)
          (Finset.union_subset hsub_o hsub_1) (stree1_comp hCo hG1 hdj_o_1)
          (fun x => by rw [hred x, h2t x]; rfl)
      · have hdj21' : Disjoint R2' R1 := Finset.disjoint_of_subset_left hsub2 hd12.symm
        have hG1' : stree1 (R2' ∪ R1) false (fun z x => G2 true x && G1 z x) :=
          fun M h0 hS => (hS R2' R1 (G2 true) G1 hdj21' htr2 (hG1 M h0 hS)).1
        have hdj_o_21' : Disjoint Ro (R2' ∪ R1) :=
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right hsub2 hdj_o_2, hdj_o_1⟩
        exact hfinish (Ro ∪ (R2' ∪ R1)) false (fun z x => Co (G2 true x && G1 z x) x)
          (Finset.union_subset hsub_o (Finset.union_subset (Finset.Subset.trans hsub2 hsub_2) hsub_1))
          (stree1_comp hCo hG1' hdj_o_21') hred
  · rcases stree1_force_false_or_or hG1 with ⟨x1, hx1⟩ | hpure1
    · rcases stree1_force_false_or_or hG2 with ⟨x2, hx2⟩ | hpure2
      · exfalso
        have hA : ∀ b, f (Function.update (fun k => if k ∈ Ro then xo k else if k ∈ R1 then y1 k else if k ∈ R2 then x2 k else xs k) i0 b) =
            h (Function.update xs i0 b) := fun b => by
          rw [hupd_patch, hfeq, hpatch y1 x2 b]
          simp [hy1, hx2, xor_false_left]
        have hB : ∀ b, f (Function.update (fun k => if k ∈ Ro then xo k else if k ∈ R1 then x1 k else if k ∈ R2 then y2 k else xs k) i0 b) =
            !(h (Function.update xs i0 b)) := fun b => by
          rw [hupd_patch, hfeq, hpatch x1 y2 b]
          simp [hx1, hy2, xor_true_left]
        cases hz0 : h (Function.update xs i0 false) <;> cases hz1 : h (Function.update xs i0 true)
        · exact hxs (hz0.trans hz1.symm)
        · have hmB := hmono i0 (fun k => if k ∈ Ro then xo k else if k ∈ R1 then x1 k else if k ∈ R2 then y2 k else xs k)
            (by rw [hB false, hz0]; rfl)
          rw [hB true, hz1] at hmB; exact Bool.noConfusion hmB
        · have hmA := hmono i0 (fun k => if k ∈ Ro then xo k else if k ∈ R1 then y1 k else if k ∈ R2 then x2 k else xs k)
            (by rw [hA false, hz0])
          rw [hA true, hz1] at hmA; exact Bool.noConfusion hmA
        · exact hxs (hz0.trans hz1.symm)
      · have hG2f : ∀ x, G2 false x = true := fun x => by
          cases h2 : G2 false x
          · have := hpure2 false x h2; simp at this
          · rfl
        have hred : ∀ x, f x = Co (G1 true x || G2 (h x) x) x := fun x => by
          rw [hfeq x]; cases hh : h x <;> simp [hG2f x]
        rcases stree1_const_kill (c := true) hG1 with h1f | h1t | ⟨R1', hsub1, htr1⟩
        · exact hfinish (Ro ∪ R2) true (fun z x => Co (G2 z x) x)
            (Finset.union_subset hsub_o hsub_2) (stree1_comp hCo hG2 hdj_o_2)
            (fun x => by rw [hred x, h1f x]; rfl)
        · exact False.elim (hkill_const true (fun x => by rw [hred x, h1t x]; rfl))
        · have hdj12' : Disjoint R1' R2 := Finset.disjoint_of_subset_left hsub1 hd12
          have hG2' : stree1 (R1' ∪ R2) true (fun z x => G1 true x || G2 z x) :=
            fun M h0 hS => (hS R1' R2 (G1 true) G2 hdj12' htr1 (hG2 M h0 hS)).2
          have hdj_o_12' : Disjoint Ro (R1' ∪ R2) :=
            Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right hsub1 hdj_o_1, hdj_o_2⟩
          exact hfinish (Ro ∪ (R1' ∪ R2)) true (fun z x => Co (G1 true x || G2 z x) x)
            (Finset.union_subset hsub_o (Finset.union_subset (Finset.Subset.trans hsub1 hsub_1) hsub_2))
            (stree1_comp hCo hG2' hdj_o_12') hred
    · have hG1t : ∀ x, G1 true x = true := fun x => by
        cases h1 : G1 true x
        · have := hpure1 true x h1; simp at this
        · rfl
      have hred : ∀ x, f x = Co (G2 false x || G1 (h x) x) x := fun x => by
        rw [hfeq x]; cases hh : h x <;> simp [hG1t x, Bool.or_comm]
      rcases stree1_const_kill (c := false) hG2 with h2f | h2t | ⟨R2', hsub2, htr2⟩
      · exact hfinish (Ro ∪ R1) false (fun z x => Co (G1 z x) x)
          (Finset.union_subset hsub_o hsub_1) (stree1_comp hCo hG1 hdj_o_1)
          (fun x => by rw [hred x, h2f x]; rfl)
      · exact False.elim (hkill_const true (fun x => by rw [hred x, h2t x]; rfl))
      · have hdj21' : Disjoint R2' R1 := Finset.disjoint_of_subset_left hsub2 hd12.symm
        have hG1' : stree1 (R2' ∪ R1) false (fun z x => G2 false x || G1 z x) :=
          fun M h0 hS => (hS R2' R1 (G2 false) G1 hdj21' htr2 (hG1 M h0 hS)).2
        have hdj_o_21' : Disjoint Ro (R2' ∪ R1) :=
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right hsub2 hdj_o_2, hdj_o_1⟩
        exact hfinish (Ro ∪ (R2' ∪ R1)) false (fun z x => Co (G2 false x || G1 z x) x)
          (Finset.union_subset hsub_o (Finset.union_subset (Finset.Subset.trans hsub2 hsub_2) hsub_1))
          (stree1_comp hCo hG1' hdj_o_21') hred

private def evalWire {n : ℕ} (gs : List BGate) (w : ℕ) (x : W n) : Bool :=
  (evalSLP gs x).getD w false

private lemma evalWire_input {n : ℕ} (gs : List BGate) (i : Fin n) (x : W n) :
    evalWire gs i.val x = x i := by
  have h1 : evalWire gs i.val x = (evalSLP [] x).getD i.val false := by
    simpa [evalWire] using evalSLP_getD_prefix [] gs x i.val (by simp [i.isLt])
  rw [h1]
  simp [evalSLP, List.getD_eq_getElem, i.isLt]

private lemma evalWire_gate {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs)
    {w : ℕ} (hnw : n ≤ w) (hwl : w - n < gs.length) (x : W n) :
    let g := gs[w - n]
    evalWire gs w x =
      if g.1 then xor g.2.1.1 (evalWire gs g.2.1.2 x) || xor g.2.2.1 (evalWire gs g.2.2.2 x)
      else xor g.2.1.1 (evalWire gs g.2.1.2 x) && xor g.2.2.1 (evalWire gs g.2.2.2 x) := by
  set j := w - n
  have hwn : w = n + j := by omega
  have hsplit : gs = (gs.take j ++ [gs[j]]) ++ gs.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
  have hlen_take : (gs.take j).length = j := List.length_take_of_le (by omega)
  have hlt1 : w < n + (gs.take j ++ [gs[j]]).length := by simp [hlen_take]; omega
  have h1 : evalWire gs w x = (evalSLP (gs.take j ++ [gs[j]]) x).getD (n + j) false := by
    unfold evalWire
    have hp := evalSLP_getD_prefix (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) x w hlt1
    rw [← hsplit] at hp
    rw [hp, hwn]
  rw [h1]
  have h2 : (evalSLP (gs.take j ++ [gs[j]]) x).getD (n + (gs.take j).length) false =
      (let ws := evalSLP (gs.take j) x
       let v1 := xor gs[j].2.1.1 (ws.getD gs[j].2.1.2 false)
       let v2 := xor gs[j].2.2.1 (ws.getD gs[j].2.2.2 false)
       if gs[j].1 then v1 || v2 else v1 && v2) := evalSLP_getD_last (gs.take j) gs[j] x
  rw [hlen_take] at h2
  rw [h2]
  have ⟨ha1, ha2, _⟩ := hwf j hwl
  have he1 : (evalSLP (gs.take j) x).getD gs[j].2.1.2 false = evalWire gs gs[j].2.1.2 x := by
    unfold evalWire
    have hp := evalSLP_getD_prefix (gs.take j) (gs.drop j) x gs[j].2.1.2 (by rw [hlen_take]; exact ha1)
    rw [List.take_append_drop] at hp
    exact hp.symm
  have he2 : (evalSLP (gs.take j) x).getD gs[j].2.2.2 false = evalWire gs gs[j].2.2.2 x := by
    unfold evalWire
    have hp := evalSLP_getD_prefix (gs.take j) (gs.drop j) x gs[j].2.2.2 (by rw [hlen_take]; exact ha2)
    rw [List.take_append_drop] at hp
    exact hp.symm
  simp only [he1, he2, j]

private def gateOf (gs : List BGate) (n w : ℕ) : BGate :=
  gs.getD (w - n) (false, (false, 0), (false, 0))

private def usesWire (gs : List BGate) (n v u : ℕ) : Prop :=
  let g := gateOf gs n v
  g.2.1.2 = u ∨ g.2.2.2 = u

private def reachStopAux (n : ℕ) (gs : List BGate) (stop : Option ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | k + 1, w =>
    if some w = stop then {w}
    else if hw : n ≤ w ∧ w - n < gs.length then
      let g := gs[w - n]
      insert w (reachStopAux n gs stop k g.2.1.2 ∪ reachStopAux n gs stop k g.2.2.2)
    else {w}

private def reachStop (n : ℕ) (gs : List BGate) (stop : Option ℕ) (w : ℕ) : Finset ℕ :=
  reachStopAux n gs stop (w + 1) w

private lemma reachStopAux_eq {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w k1 k2, w < k1 → w < k2 → reachStopAux n gs stop k1 w = reachStopAux n gs stop k2 w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k1 k2 hk1 hk2
    cases k1 with
    | zero => omega
    | succ k1 =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [reachStopAux]
        split_ifs with hst hw
        · rfl
        · have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
          have h1 : gs[w - n].2.1.2 < w := by omega
          have h2 : gs[w - n].2.2.2 < w := by omega
          rw [ih _ h1 k1 k2 (by omega) (by omega), ih _ h2 k1 k2 (by omega) (by omega)]
        · rfl

private lemma reachStop_eq_stop {n : ℕ} {gs : List BGate} {stop : Option ℕ} {w : ℕ}
    (h : some w = stop) : reachStop n gs stop w = {w} := by
  simp [reachStop, reachStopAux, h]

private lemma reachStop_input {n : ℕ} {gs : List BGate} {stop : Option ℕ} {w : ℕ}
    (h : w < n) : reachStop n gs stop w = {w} := by
  simp only [reachStop, reachStopAux]
  split_ifs with hst hw
  · rfl
  · omega
  · rfl

private lemma reachStop_gate {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) {stop : Option ℕ} {w : ℕ}
    (hst : some w ≠ stop) (h1 : n ≤ w) (h2 : w - n < gs.length) :
    let g := gs[w - n]
    reachStop n gs stop w = insert w (reachStop n gs stop g.2.1.2 ∪ reachStop n gs stop g.2.2.2) := by
  dsimp only
  have ⟨ha1, ha2, _⟩ := hwf (w - n) h2
  have hl1 : gs[w - n].2.1.2 < w := by omega
  have hl2 : gs[w - n].2.2.2 < w := by omega
  conv_lhs => unfold reachStop; simp only [reachStopAux, hst, ↓reduceIte, h1, h2, and_self, ↓reduceDIte]
  rw [reachStopAux_eq hwf stop _ w (gs[w - n].2.1.2 + 1) hl1 (by omega),
      reachStopAux_eq hwf stop _ w (gs[w - n].2.2.2 + 1) hl2 (by omega)]
  rfl

private lemma mem_reachStop_self {n : ℕ} {gs : List BGate} {stop : Option ℕ} (w : ℕ) :
    w ∈ reachStop n gs stop w := by
  simp only [reachStop, reachStopAux]
  split_ifs <;> simp

private lemma le_of_mem_reachStop {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w u, u ∈ reachStop n gs stop w → u ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro u hu
    by_cases hst : some w = stop
    · rw [reachStop_eq_stop hst, Finset.mem_singleton] at hu; omega
    · by_cases hw : n ≤ w ∧ w - n < gs.length
      · rw [reachStop_gate hwf hst hw.1 hw.2] at hu
        have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact le_rfl
        · rcases Finset.mem_union.mp hu' with h1 | h2
          · exact le_trans (ih _ (by omega) u h1) (by omega)
          · exact le_trans (ih _ (by omega) u h2) (by omega)
      · have hbase : reachStop n gs stop w = {w} := by
          simp only [reachStop, reachStopAux, hst, ↓reduceIte, hw, ↓reduceDIte]
        rw [hbase, Finset.mem_singleton] at hu; omega

private lemma reachStop_subset_of_mem {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w u, u ∈ reachStop n gs stop w → reachStop n gs stop u ⊆ reachStop n gs stop w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro u hu
    by_cases hst : some w = stop
    · rw [reachStop_eq_stop hst, Finset.mem_singleton] at hu
      subst hu; exact Finset.Subset.rfl
    · by_cases hw : n ≤ w ∧ w - n < gs.length
      · rw [reachStop_gate hwf hst hw.1 hw.2] at hu ⊢
        have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rw [← reachStop_gate hwf hst hw.1 hw.2]
        · rcases Finset.mem_union.mp hu' with h1 | h2
          · exact Finset.Subset.trans (ih _ (by omega) u h1)
              (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
          · exact Finset.Subset.trans (ih _ (by omega) u h2)
              (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
      · have hbase : reachStop n gs stop w = {w} := by
          simp only [reachStop, reachStopAux, hst, ↓reduceIte, hw, ↓reduceDIte]
        rw [hbase, Finset.mem_singleton] at hu
        subst hu; exact Finset.Subset.rfl

private lemma reachStop_subset_none {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w, reachStop n gs stop w ⊆ reachStop n gs none w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hst : some w = stop
    · rw [reachStop_eq_stop hst]
      exact Finset.singleton_subset_iff.mpr (mem_reachStop_self w)
    · by_cases hw : n ≤ w ∧ w - n < gs.length
      · rw [reachStop_gate hwf hst hw.1 hw.2,
            reachStop_gate hwf (by simp) hw.1 hw.2]
        have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
        exact Finset.insert_subset_insert _
          (Finset.union_subset_union (ih _ (by omega)) (ih _ (by omega)))
      · have h1 : reachStop n gs stop w = {w} := by
          simp only [reachStop, reachStopAux, hst, ↓reduceIte, hw, ↓reduceDIte]
        rw [h1]
        exact Finset.singleton_subset_iff.mpr (mem_reachStop_self w)

private lemma reach_none_subset_stop_union {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (u0 : ℕ) :
    ∀ w, reachStop n gs none w ⊆ reachStop n gs (some u0) w ∪ reachStop n gs none u0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hwu : w = u0
    · subst hwu; exact Finset.subset_union_right
    · by_cases hw : n ≤ w ∧ w - n < gs.length
      · rw [reachStop_gate hwf (by simp) hw.1 hw.2,
            reachStop_gate hwf (by simp [hwu]) hw.1 hw.2]
        have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp hz' with h1 | h2
          · rcases Finset.mem_union.mp (ih _ (by omega) h1) with ha | hb
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
            · exact Finset.mem_union_right _ hb
          · rcases Finset.mem_union.mp (ih _ (by omega) h2) with ha | hb
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
            · exact Finset.mem_union_right _ hb
      · have h1 : reachStop n gs none w = {w} := by
          simp only [reachStop, reachStopAux, Option.some_ne_none, ↓reduceIte, hw, ↓reduceDIte]
        rw [h1]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (mem_reachStop_self w))

private lemma reachStop_parent {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w u, u ∈ reachStop n gs stop w → u ≠ w →
      ∃ v ∈ reachStop n gs stop w, n ≤ v ∧ v - n < gs.length ∧ some v ≠ stop ∧ u < v ∧ usesWire gs n v u := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro u hu hne
    by_cases hst : some w = stop
    · rw [reachStop_eq_stop hst, Finset.mem_singleton] at hu; exact absurd hu hne
    · by_cases hw : n ≤ w ∧ w - n < gs.length
      · rw [reachStop_gate hwf hst hw.1 hw.2] at hu
        have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
        have hgw : gateOf gs n w = gs[w - n] := List.getD_eq_getElem _ _ hw.2
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd rfl hne
        · rcases Finset.mem_union.mp hu' with h1 | h2
          · by_cases he1 : u = gs[w - n].2.1.2
            · refine ⟨w, mem_reachStop_self w, hw.1, hw.2, hst, by omega, ?_⟩
              simp [usesWire, hgw, he1]
            · obtain ⟨v, hv, hnv, hvl, hvst, huv, hvuse⟩ := ih _ (by omega) u h1 he1
              refine ⟨v, ?_, hnv, hvl, hvst, huv, hvuse⟩
              rw [reachStop_gate hwf hst hw.1 hw.2]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
          · by_cases he2 : u = gs[w - n].2.2.2
            · refine ⟨w, mem_reachStop_self w, hw.1, hw.2, hst, by omega, ?_⟩
              simp [usesWire, hgw, he2]
            · obtain ⟨v, hv, hnv, hvl, hvst, huv, hvuse⟩ := ih _ (by omega) u h2 he2
              refine ⟨v, ?_, hnv, hvl, hvst, huv, hvuse⟩
              rw [reachStop_gate hwf hst hw.1 hw.2]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
      · have hbase : reachStop n gs stop w = {w} := by
          simp only [reachStop, reachStopAux, hst, ↓reduceIte, hw, ↓reduceDIte]
        rw [hbase, Finset.mem_singleton] at hu; exact absurd hu hne

private lemma evalWire_dep_reach {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) :
    ∀ w, w < n + gs.length → ∀ x y : W n,
      (∀ i : Fin n, i.val ∈ reachStop n gs none w → x i = y i) →
      evalWire gs w x = evalWire gs w y := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw x y hxy
    by_cases hlt : w < n
    · have hi : w = (⟨w, hlt⟩ : Fin n).val := rfl
      rw [hi, evalWire_input, evalWire_input]
      exact hxy ⟨w, hlt⟩ (mem_reachStop_self w)
    · have h1 : n ≤ w := by omega
      have h2 : w - n < gs.length := by omega
      have ⟨ha1, ha2, _⟩ := hwf (w - n) h2
      have hrg := reachStop_gate hwf (stop := none) (by simp) h1 h2
      rw [evalWire_gate hwf h1 h2 x, evalWire_gate hwf h1 h2 y]
      have he1 := ih gs[w - n].2.1.2 (by omega) (by omega) x y (fun i hi =>
        hxy i (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)))
      have he2 := ih gs[w - n].2.2.2 (by omega) (by omega) x y (fun i hi =>
        hxy i (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))
      rw [he1, he2]

private def flipS (b : Bool) (m : Multiset (Bool × ℕ)) : Multiset (Bool × ℕ) :=
  if b then m.map (fun p => (!p.1, p.2)) else m

private lemma flipS_map_snd (b : Bool) (m : Multiset (Bool × ℕ)) :
    (flipS b m).map Prod.snd = m.map Prod.snd := by
  cases b <;> simp [flipS, Multiset.map_map, Function.comp_def]

private def leavesOfAux (n : ℕ) (gs : List BGate) (stop : Option ℕ) : ℕ → ℕ → Multiset (Bool × ℕ)
  | 0, _ => 0
  | k + 1, w =>
    if some w = stop then {(false, w)}
    else if hw : n ≤ w ∧ w - n < gs.length then
      let g := gs[w - n]
      flipS g.2.1.1 (leavesOfAux n gs stop k g.2.1.2) + flipS g.2.2.1 (leavesOfAux n gs stop k g.2.2.2)
    else {(false, w)}

private def leavesOf (n : ℕ) (gs : List BGate) (stop : Option ℕ) (w : ℕ) : Multiset (Bool × ℕ) :=
  leavesOfAux n gs stop (w + 1) w

private lemma leavesOfAux_eq {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w k1 k2, w < k1 → w < k2 → leavesOfAux n gs stop k1 w = leavesOfAux n gs stop k2 w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k1 k2 hk1 hk2
    cases k1 with
    | zero => omega
    | succ k1 =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [leavesOfAux]
        split_ifs with hst hw
        · rfl
        · have ⟨ha1, ha2, _⟩ := hwf (w - n) hw.2
          rw [ih _ (by omega) k1 k2 (by omega) (by omega),
              ih _ (by omega) k1 k2 (by omega) (by omega)]
        · rfl

private lemma leavesOf_stop {n : ℕ} {gs : List BGate} {stop : Option ℕ} {w : ℕ}
    (h : some w = stop) : leavesOf n gs stop w = {(false, w)} := by
  simp [leavesOf, leavesOfAux, h]

private lemma leavesOf_input {n : ℕ} {gs : List BGate} {stop : Option ℕ} {w : ℕ}
    (h : w < n) : leavesOf n gs stop w = {(false, w)} := by
  simp only [leavesOf, leavesOfAux]
  split_ifs with hst hw
  · rfl
  · omega
  · rfl

private lemma leavesOf_gate {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) {stop : Option ℕ} {w : ℕ}
    (hst : some w ≠ stop) (h1 : n ≤ w) (h2 : w - n < gs.length) :
    let g := gs[w - n]
    leavesOf n gs stop w =
      flipS g.2.1.1 (leavesOf n gs stop g.2.1.2) + flipS g.2.2.1 (leavesOf n gs stop g.2.2.2) := by
  dsimp only
  have ⟨ha1, ha2, _⟩ := hwf (w - n) h2
  conv_lhs => unfold leavesOf; simp only [leavesOfAux, hst, ↓reduceIte, h1, h2, and_self, ↓reduceDIte]
  rw [leavesOfAux_eq hwf stop _ w (gs[w - n].2.1.2 + 1) (by omega) (by omega),
      leavesOfAux_eq hwf stop _ w (gs[w - n].2.2.2 + 1) (by omega) (by omega)]
  rfl

private lemma leavesOf_stree {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs) (stop : Option ℕ) :
    ∀ w, w < n + gs.length →
      stree ((leavesOf n gs stop w).map (fun p => (p.1, evalWire (n := n) gs p.2))) (evalWire (n := n) gs w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hst : some w = stop
    · rw [leavesOf_stop hst, Multiset.map_singleton]
      intro M hL _
      simpa [xor_false_left] using hL false (evalWire gs w)
    · by_cases hlt : w < n
      · rw [leavesOf_input hlt, Multiset.map_singleton]
        intro M hL _
        simpa [xor_false_left] using hL false (evalWire gs w)
      · have h1 : n ≤ w := by omega
        have h2 : w - n < gs.length := by omega
        have ⟨ha1, ha2, _⟩ := hwf (w - n) h2
        rw [leavesOf_gate hwf hst h1 h2, Multiset.map_add]
        have ht1 := ih gs[w - n].2.1.2 (by omega) (by omega)
        have ht2 := ih gs[w - n].2.2.2 (by omega) (by omega)
        have hflip : ∀ (b : Bool) (m : Multiset (Bool × ℕ)) (u : W n → Bool),
            stree (m.map (fun p => (p.1, evalWire gs p.2))) u →
            stree ((flipS b m).map (fun p => (p.1, evalWire gs p.2))) (fun x => xor b (u x)) := by
          intro b m u hu
          cases b
          · simpa [flipS, xor_false_left] using hu
          · have hneg := stree_neg hu
            have hm : (flipS true m).map (fun p => (p.1, evalWire (n := n) gs p.2)) =
                (m.map (fun p => (p.1, evalWire (n := n) gs p.2))).map (fun p => (!p.1, p.2)) := by
              simp [flipS, Multiset.map_map, Function.comp_def]
            rw [hm]
            simpa [xor_true_left] using hneg
        have hs1 := hflip gs[w - n].2.1.1 _ _ ht1
        have hs2 := hflip gs[w - n].2.2.1 _ _ ht2
        have heq : evalWire (n := n) gs w =
            (if gs[w - n].1 then
              fun x => xor gs[w - n].2.1.1 (evalWire (n := n) gs gs[w - n].2.1.2 x) ||
                       xor gs[w - n].2.2.1 (evalWire (n := n) gs gs[w - n].2.2.2 x)
            else
              fun x => xor gs[w - n].2.1.1 (evalWire (n := n) gs gs[w - n].2.1.2 x) &&
                       xor gs[w - n].2.2.1 (evalWire (n := n) gs gs[w - n].2.2.2 x)) := by
          funext x
          have hgw := evalWire_gate hwf h1 h2 x
          cases hop : gs[w - n].1 <;> simpa [hop] using hgw
        rw [heq]
        cases gs[w - n].1
        · exact fun M hL hS => (hS _ _ _ _ (hs1 M hL hS) (hs2 M hL hS)).1
        · exact fun M hL hS => (hS _ _ _ _ (hs1 M hL hS) (hs2 M hL hS)).2

private lemma reachStop_children_disj {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs)
    {wout : ℕ} {stop : Option ℕ}
    (hdeg : ∀ u ∈ reachStop n gs none wout, u ≠ wout → some u ≠ stop →
      ∀ v1 v2, v1 ∈ reachStop n gs none wout → v2 ∈ reachStop n gs none wout →
        n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
        usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2)
    {w : ℕ} (hwR : w ∈ reachStop n gs none wout) (hst : some w ≠ stop)
    (h1 : n ≤ w) (h2 : w - n < gs.length) :
    ∀ z, z ∈ reachStop n gs stop gs[w - n].2.1.2 →
      z ∈ reachStop n gs stop gs[w - n].2.2.2 → some z = stop := by
  have ⟨ha1, ha2, hne12⟩ := hwf (w - n) h2
  have hgw : gateOf gs n w = gs[w - n] := List.getD_eq_getElem _ _ h2
  intro z hz1 hz2
  by_contra hzst
  let S := (reachStop n gs stop gs[w - n].2.1.2 ∩ reachStop n gs stop gs[w - n].2.2.2).filter (fun u => some u ≠ stop)
  have hSne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz1, hz2⟩, hzst⟩⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  have ⟨hmI, hmst⟩ := Finset.mem_filter.mp hmS
  have ⟨hm1, hm2⟩ := Finset.mem_inter.mp hmI
  have hm_le_a1 : m ≤ gs[w - n].2.1.2 := le_of_mem_reachStop hwf stop _ _ hm1
  have hm_lt_w : m < w := by omega
  have hw_le_out : w ≤ wout := le_of_mem_reachStop hwf none _ _ hwR
  have hmR : m ∈ reachStop n gs none wout :=
    reachStop_subset_of_mem hwf none wout w hwR
      (reachStop_gate hwf (stop := none) (by simp) h1 h2 ▸
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (reachStop_subset_none hwf stop _ hm1)))
  have hparent1 : ∃ v1 ∈ reachStop n gs none wout, n ≤ v1 ∧ v1 - n < gs.length ∧ usesWire gs n v1 m ∧
      ((v1 = w ∧ m = gs[w - n].2.1.2) ∨ (v1 ∈ reachStop n gs stop gs[w - n].2.1.2 ∧ some v1 ≠ stop ∧ m < v1)) := by
    by_cases he : m = gs[w - n].2.1.2
    · exact ⟨w, hwR, h1, h2, by simp [usesWire, hgw, he], Or.inl ⟨rfl, he⟩⟩
    · obtain ⟨v1, hv1, hnv1, hv1l, hv1st, hmv1, hv1u⟩ := reachStop_parent hwf stop _ m hm1 he
      have hv1R : v1 ∈ reachStop n gs none wout :=
        reachStop_subset_of_mem hwf none wout w hwR
          (reachStop_gate hwf (stop := none) (by simp) h1 h2 ▸
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (reachStop_subset_none hwf stop _ hv1)))
      exact ⟨v1, hv1R, hnv1, hv1l, hv1u, Or.inr ⟨hv1, hv1st, hmv1⟩⟩
  have hparent2 : ∃ v2 ∈ reachStop n gs none wout, n ≤ v2 ∧ v2 - n < gs.length ∧ usesWire gs n v2 m ∧
      ((v2 = w ∧ m = gs[w - n].2.2.2) ∨ (v2 ∈ reachStop n gs stop gs[w - n].2.2.2 ∧ some v2 ≠ stop ∧ m < v2)) := by
    by_cases he : m = gs[w - n].2.2.2
    · exact ⟨w, hwR, h1, h2, by simp [usesWire, hgw, he], Or.inl ⟨rfl, he⟩⟩
    · obtain ⟨v2, hv2, hnv2, hv2l, hv2st, hmv2, hv2u⟩ := reachStop_parent hwf stop _ m hm2 he
      have hv2R : v2 ∈ reachStop n gs none wout :=
        reachStop_subset_of_mem hwf none wout w hwR
          (reachStop_gate hwf (stop := none) (by simp) h1 h2 ▸
            Finset.mem_insert_of_mem (Finset.mem_union_right _ (reachStop_subset_none hwf stop _ hv2)))
      exact ⟨v2, hv2R, hnv2, hv2l, hv2u, Or.inr ⟨hv2, hv2st, hmv2⟩⟩
  obtain ⟨v1, hv1R, hnv1, hv1l, hv1u, hc1⟩ := hparent1
  obtain ⟨v2, hv2R, hnv2, hv2l, hv2u, hc2⟩ := hparent2
  have hv12 : v1 = v2 := hdeg m hmR (by omega) hmst v1 v2 hv1R hv2R hnv1 hv1l hnv2 hv2l hv1u hv2u
  subst hv12
  rcases hc1 with ⟨hv1w, hm1eq⟩ | ⟨hv1a, hv1st, hmv1⟩
  · rcases hc2 with ⟨_, hm2eq⟩ | ⟨hv2b, _, _⟩
    · exact hne12 (hm1eq.symm.trans hm2eq)
    · have := le_of_mem_reachStop hwf stop _ _ hv2b; omega
  · rcases hc2 with ⟨hv1w, _⟩ | ⟨hv2b, _, _⟩
    · have := le_of_mem_reachStop hwf stop _ _ hv1a; omega
    · have hvS : v1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hv1a, hv2b⟩, hv1st⟩
      have hle := Finset.le_max' S v1 hvS
      omega

private lemma leavesOf_nonstop_filter {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs)
    {wout : ℕ} {stop : Option ℕ}
    (hdeg : ∀ u ∈ reachStop n gs none wout, u ≠ wout → some u ≠ stop →
      ∀ v1 v2, v1 ∈ reachStop n gs none wout → v2 ∈ reachStop n gs none wout →
        n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
        usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2) :
    ∀ w, w ∈ reachStop n gs none wout → w < n + gs.length →
      ((leavesOf n gs stop w).map Prod.snd).filter (fun z => some z ≠ stop) =
        ((reachStop n gs stop w).filter (fun z => z < n ∧ some z ≠ stop)).val := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwR hw
    by_cases hst : some w = stop
    · rw [leavesOf_stop hst, reachStop_eq_stop hst]
      simp [Multiset.filter_singleton, hst]
    · by_cases hlt : w < n
      · rw [leavesOf_input hlt, reachStop_input hlt]
        simp [Multiset.filter_singleton, hlt, hst]
      · have h1 : n ≤ w := by omega
        have h2 : w - n < gs.length := by omega
        have ⟨ha1, ha2, _⟩ := hwf (w - n) h2
        rw [leavesOf_gate hwf hst h1 h2, Multiset.map_add, flipS_map_snd, flipS_map_snd,
            Multiset.filter_add, reachStop_gate hwf hst h1 h2]
        have hrg := reachStop_gate hwf (stop := none) (by simp) h1 h2
        have ha1R : gs[w - n].2.1.2 ∈ reachStop n gs none wout :=
          reachStop_subset_of_mem hwf none wout w hwR
            (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachStop_self _)))
        have ha2R : gs[w - n].2.2.2 ∈ reachStop n gs none wout :=
          reachStop_subset_of_mem hwf none wout w hwR
            (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachStop_self _)))
        rw [ih _ (by omega) ha1R (by omega), ih _ (by omega) ha2R (by omega)]
        have hdj : Disjoint
            ((reachStop n gs stop gs[w - n].2.1.2).filter (fun z => z < n ∧ some z ≠ stop))
            ((reachStop n gs stop gs[w - n].2.2.2).filter (fun z => z < n ∧ some z ≠ stop)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact (Finset.mem_filter.mp hz1).2.2
            (reachStop_children_disj hwf hdeg hwR hst h1 h2 z
              (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz2).1)
        have hfil : (insert w (reachStop n gs stop gs[w - n].2.1.2 ∪ reachStop n gs stop gs[w - n].2.2.2)).filter
              (fun z => z < n ∧ some z ≠ stop) =
            (reachStop n gs stop gs[w - n].2.1.2).filter (fun z => z < n ∧ some z ≠ stop) ∪
            (reachStop n gs stop gs[w - n].2.2.2).filter (fun z => z < n ∧ some z ≠ stop) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | h12, hltz, hstz⟩
            · omega
            · exact h12.elim (fun ha => Or.inl ⟨ha, hltz, hstz⟩) (fun hb => Or.inr ⟨hb, hltz, hstz⟩)
          · rintro (⟨ha, hltz, hstz⟩ | ⟨hb, hltz, hstz⟩)
            · exact ⟨Or.inr (Or.inl ha), hltz, hstz⟩
            · exact ⟨Or.inr (Or.inr hb), hltz, hstz⟩
        rw [hfil, finset_union_val hdj]

open Classical in
private lemma leavesOf_stop_count {n : ℕ} {gs : List BGate} (hwf : WFSLP n gs)
    {wout u0 : ℕ}
    (hdeg : ∀ u ∈ reachStop n gs none wout, u ≠ wout → some u ≠ some u0 →
      ∀ v1 v2, v1 ∈ reachStop n gs none wout → v2 ∈ reachStop n gs none wout →
        n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
        usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2) :
    ∀ w, w ∈ reachStop n gs none wout → w < n + gs.length →
      Multiset.count u0 ((leavesOf n gs (some u0) w).map Prod.snd) =
        (if w = u0 then 1 else 0) +
        ((reachStop n gs (some u0) w).filter
          (fun v => n ≤ v ∧ v - n < gs.length ∧ v ≠ u0 ∧ usesWire gs n v u0)).card := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwR hw
    by_cases hwu : w = u0
    · subst hwu
      rw [leavesOf_stop rfl, reachStop_eq_stop rfl]
      simp
    · have hst : some w ≠ some u0 := fun h => hwu (Option.some.inj h)
      by_cases hlt : w < n
      · rw [leavesOf_input hlt, reachStop_input hlt]
        have hf0 : ({w} : Finset ℕ).filter (fun v => n ≤ v ∧ v - n < gs.length ∧ v ≠ u0 ∧ usesWire gs n v u0) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hnv, _⟩; omega
        rw [hf0]
        simp [hwu, Ne.symm hwu]
      · have h1 : n ≤ w := by omega
        have h2 : w - n < gs.length := by omega
        have ⟨ha1, ha2, hne12⟩ := hwf (w - n) h2
        have hgw : gateOf gs n w = gs[w - n] := List.getD_eq_getElem _ _ h2
        rw [leavesOf_gate hwf hst h1 h2, Multiset.map_add, flipS_map_snd, flipS_map_snd,
            Multiset.count_add, reachStop_gate hwf hst h1 h2]
        have hrg := reachStop_gate hwf (stop := none) (by simp) h1 h2
        have ha1R : gs[w - n].2.1.2 ∈ reachStop n gs none wout :=
          reachStop_subset_of_mem hwf none wout w hwR
            (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachStop_self _)))
        have ha2R : gs[w - n].2.2.2 ∈ reachStop n gs none wout :=
          reachStop_subset_of_mem hwf none wout w hwR
            (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachStop_self _)))
        rw [ih _ (by omega) ha1R (by omega), ih _ (by omega) ha2R (by omega)]
        set P : ℕ → Prop := fun v => n ≤ v ∧ v - n < gs.length ∧ v ≠ u0 ∧ usesWire gs n v u0
        have hdj : Disjoint ((reachStop n gs (some u0) gs[w - n].2.1.2).filter P)
            ((reachStop n gs (some u0) gs[w - n].2.2.2).filter P) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hvst : some v = some u0 :=
            reachStop_children_disj hwf hdeg hwR hst h1 h2 v
              (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp hv2).1
          exact (Finset.mem_filter.mp hv1).2.2.2.1 (Option.some.inj hvst)
        have hwnmem : w ∉ reachStop n gs (some u0) gs[w - n].2.1.2 ∪ reachStop n gs (some u0) gs[w - n].2.2.2 := by
          intro hm
          rcases Finset.mem_union.mp hm with hm1 | hm2
          · have := le_of_mem_reachStop hwf (some u0) _ _ hm1; omega
          · have := le_of_mem_reachStop hwf (some u0) _ _ hm2; omega
        have hcard : ((insert w (reachStop n gs (some u0) gs[w - n].2.1.2 ∪ reachStop n gs (some u0) gs[w - n].2.2.2)).filter P).card =
            (if P w then 1 else 0) +
            ((reachStop n gs (some u0) gs[w - n].2.1.2).filter P).card +
            ((reachStop n gs (some u0) gs[w - n].2.2.2).filter P).card := by
          rw [Finset.filter_insert, Finset.filter_union]
          by_cases hPw : P w
          · rw [if_pos hPw, if_pos hPw, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint hdj]
            · omega
            · intro hm; exact hwnmem (Finset.mem_union.mp hm |>.elim
                (fun h => Finset.mem_union_left _ (Finset.mem_filter.mp h).1)
                (fun h => Finset.mem_union_right _ (Finset.mem_filter.mp h).1))
          · rw [if_neg hPw, if_neg hPw, Finset.card_union_of_disjoint hdj]; omega
        dsimp only [P] at hcard
        rw [hcard, if_neg hwu]
        have hPw_iff : (n ≤ w ∧ w - n < gs.length ∧ w ≠ u0 ∧ usesWire gs n w u0) ↔
            (gs[w - n].2.1.2 = u0 ∨ gs[w - n].2.2.2 = u0) := by
          simp [h1, h2, hwu, usesWire, hgw]
        have hite : (if (n ≤ w ∧ w - n < gs.length ∧ w ≠ u0 ∧ usesWire gs n w u0) then 1 else 0) =
            (if gs[w - n].2.1.2 = u0 then 1 else 0) + (if gs[w - n].2.2.2 = u0 then 1 else 0) := by
          by_cases he1 : gs[w - n].2.1.2 = u0
          · have he2 : gs[w - n].2.2.2 ≠ u0 := fun h => hne12 (he1.trans h.symm)
            rw [if_pos (hPw_iff.mpr (Or.inl he1)), if_pos he1, if_neg he2]
          · by_cases he2 : gs[w - n].2.2.2 = u0
            · rw [if_pos (hPw_iff.mpr (Or.inr he2)), if_neg he1, if_pos he2]
            · rw [if_neg (fun h => (hPw_iff.mp h).elim he1 he2), if_neg he1, if_neg he2]
        omega

private lemma finset_sum_eq_one_iff {α : Type*} [DecidableEq α] {s : Finset α} {g : α → ℕ}
    (h : s.sum g = 1) : ∃ a ∈ s, g a = 1 ∧ ∀ b ∈ s, b ≠ a → g b = 0 := by
  have hne : ∃ a ∈ s, g a ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : s.sum g = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨a, has, ha0⟩ := hne
  have hsplit : g a + (s.erase a).sum g = 1 := by
    have h1 := Finset.add_sum_erase s g has
    simpa [h] using h1
  have hga : g a = 1 := by omega
  have hrest : (s.erase a).sum g = 0 := by omega
  refine ⟨a, has, hga, fun b hbs hba => ?_⟩
  exact Finset.sum_eq_zero_iff.mp hrest b (Finset.mem_erase.mpr ⟨hba, hbs⟩)

private lemma multiset_map_snd_eq_nodup {α : Type*} [DecidableEq α]
    (m : Multiset (Bool × α)) (S : Finset α)
    (hmap : m.map Prod.snd = S.val) :
    ∃ sg : α → Bool, m = S.val.map (fun a => (sg a, a)) := by
  letI := Classical.decPred (fun a : α => (true, a) ∈ m)
  refine ⟨fun a => decide ((true, a) ∈ m), ?_⟩
  have hnd_snd : (m.map Prod.snd).Nodup := hmap ▸ S.nodup
  have hnd_m : m.Nodup := Multiset.Nodup.of_map Prod.snd hnd_snd
  have hnd_r : (S.val.map (fun a => (decide ((true, a) ∈ m), a))).Nodup := by
    refine Multiset.Nodup.map (fun x y hxy => (Prod.mk.inj hxy).2) S.nodup
  refine (Multiset.Nodup.ext hnd_m hnd_r).mpr (fun p => ?_)
  rcases p with ⟨b, a⟩
  constructor
  · intro hpm
    have haS : a ∈ S := by
      have : a ∈ m.map Prod.snd := Multiset.mem_map.mpr ⟨(b, a), hpm, rfl⟩
      rw [hmap] at this; exact Finset.mem_val.mp this
    have hb : b = decide ((true, a) ∈ m) := by
      cases b
      · symm
        rw [decide_eq_false_iff_not]
        intro htm
        have hcnt : Multiset.count a (m.map Prod.snd) ≥ 2 := by
          obtain ⟨m1, hm1⟩ := Multiset.exists_cons_of_mem hpm
          have htm1 : (true, a) ∈ m1 := by
            rw [hm1] at htm
            rcases Multiset.mem_cons.mp htm with heq | h1
            · exact absurd (Prod.mk.inj heq).1 Bool.noConfusion
            · exact h1
          obtain ⟨m2, hm2⟩ := Multiset.exists_cons_of_mem htm1
          rw [hm1, hm2, Multiset.map_cons, Multiset.map_cons, Multiset.count_cons_self,
              Multiset.count_cons_self]
          omega
        have hle1 : Multiset.count a (m.map Prod.snd) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd_snd a
        omega
      · simp [hpm]
    rw [hb]
    exact Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr haS, rfl⟩
  · intro hpr
    obtain ⟨a', ha'S, hpair⟩ := Multiset.mem_map.mp hpr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    by_cases htm : (true, a') ∈ m
    · simpa [htm] using htm
    · simp only [htm, decide_false]
      have ha'm : a' ∈ m.map Prod.snd := by rw [hmap]; exact ha'S
      obtain ⟨⟨b', a''⟩, hmem', rfl⟩ := Multiset.mem_map.mp ha'm
      cases b'
      · exact hmem'
      · exact absurd hmem' htm

private lemma stree_flip_all_pair {n : ℕ} {R : Finset (Fin n)} {h : W n → Bool} {f : W n → Bool}
    (hs : stree (posLeaves R + {(true, h), (true, h)}) f) :
    stree (posLeaves R + {(false, fun x => !(h x)), (false, fun x => !(h x))}) f := by
  letI := Classical.decEq (W n → Bool)
  have hgen : ∀ s0 f0, stree s0 f0 →
      stree (s0.map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p)) f0 := by
    intro s0 f0 hs0
    apply hs0 (fun s' f' => stree (s'.map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p)) f')
    · intro b g
      by_cases hbg : b = true ∧ g = h
      · obtain ⟨hb, hg⟩ := hbg
        rw [hb, hg]
        simp only [Multiset.map_singleton, and_self, ↓reduceIte]
        have heq : (fun x => xor true (h x)) = (fun x => xor false (!(h x))) := funext fun x => by simp
        rw [heq]; exact fun M hL _ => hL false (fun x => !(h x))
      · simp only [Multiset.map_singleton, hbg, ↓reduceIte]
        exact fun M hL _ => hL b g
    · intro a b u v hu hv
      exact ⟨fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (hu M hL hS) (hv M hL hS)).1,
             fun M hL hS => by simpa [Multiset.map_add] using (hS _ _ _ _ (hu M hL hS) (hv M hL hS)).2⟩
  have h1 := hgen _ _ hs
  have hL : (posLeaves R).map (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p) = posLeaves R := by
    simp [posLeaves, Multiset.map_map]
  have hm : (posLeaves R + {(true, h), (true, h)}).map
      (fun p => if p.1 = true ∧ p.2 = h then (false, fun x => !(h x)) else p) =
      posLeaves R + {(false, fun x => !(h x)), (false, fun x => !(h x))} := by
    rw [Multiset.map_add, hL]
    congr 1
    change Multiset.map _ ((true, h) ::ₘ {(true, h)}) = (false, fun x => !(h x)) ::ₘ {(false, fun x => !(h x))}
    simp
  rwa [hm] at h1

private lemma fwd_dir {n : ℕ} (hn : 0 < n) (f : W n → Bool)
    (hmono_all : ∀ x y : W n, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hsens_all : ∀ i : Fin n, ∃ x : W n, f (Function.update x i false) = false ∧ f (Function.update x i true) = true)
    (neg : Bool)
    (hC : ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => !isNotOp g.op)).length ≤ n ∧
      ∀ x : W n, C.eval (List.ofFn x) = (if neg then !(f x) else f x)) :
    treeP (leavesFn Finset.univ) f ∨
      ∃ (S : Finset (Fin n)) (h : W n → Bool),
        treeP (leavesFn S) h ∧ treeP (leavesFn (Finset.univ \ S) + {h, h}) f := by
  have hmono : ∀ i : Fin n, MonoVar i f := by
    intro i x hx
    refine hmono_all (Function.update x i false) (Function.update x i true) (fun j hj => ?_) hx
    by_cases hji : j = i
    · subst hji; simp
    · simpa [Function.update_of_ne hji] using hj
  have hdep : ∀ i : Fin n, ¬ IndepVar i f := by
    intro i hind
    obtain ⟨x, hf0, hf1⟩ := hsens_all i
    have h01 : f (Function.update x i false) = f (Function.update x i true) :=
      (hind x false).trans (hind x true).symm
    rw [hf0, hf1] at h01
    exact Bool.noConfusion h01
  obtain ⟨C, hF, hlen, hevC⟩ := hC
  obtain ⟨gs, out, hwf, hglen, hbd, hev⟩ := circuit_to_slp C hF
  have hglen_n : gs.length ≤ n := le_trans hglen hlen
  cases hout : out with
  | inl c =>
    exfalso
    apply hdep ⟨0, hn⟩
    intro x b
    have h1 := (hev (Function.update x ⟨0, hn⟩ b)).trans (hevC (Function.update x ⟨0, hn⟩ b))
    have h2 := (hev x).trans (hevC x)
    rw [hout] at h1 h2
    simp only [evalRef] at h1 h2
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact h1.symm.trans h2
    · simp at h1 h2
      have h3 : (!(f (Function.update x ⟨0, hn⟩ b))) = !(f x) := h1.symm.trans h2
      cases hfa : f (Function.update x ⟨0, hn⟩ b) <;> cases hfb : f x <;> simp_all
  | inr p =>
    rcases p with ⟨sraw, wout⟩
    have hwout_lt : wout < n + gs.length := hbd sraw wout hout
    let sout := xor neg sraw
    have hf_eq : ∀ x : W n, f x = xor sout (evalWire gs wout x) := by
      intro x
      have h1 := (hev x).trans (hevC x)
      rw [hout] at h1
      simp only [evalRef] at h1
      change xor sraw (evalWire gs wout x) = if neg then !(f x) else f x at h1
      cases neg
      · simpa [sout, xor_false_left] using h1.symm
      · simp only [↓reduceIte] at h1
        have h2 := congrArg Bool.not h1.symm
        simpa [sout, xor_true_left, xor_not_left] using h2
    let R := reachStop n gs none wout
    have hall_in : ∀ i : Fin n, i.val ∈ R := by
      intro i
      by_contra hni
      apply hdep i
      intro x b
      rw [hf_eq, hf_eq]
      congr 1
      exact evalWire_dep_reach hwf wout hwout_lt _ _ (fun j hj => by
        have hji : j ≠ i := fun heq => hni (heq ▸ hj)
        simp [Function.update_of_ne hji])
    let I := R.filter (· < n)
    let V := R.filter (n ≤ ·)
    have hI_eq : I = Finset.range n := by
      ext u
      simp only [I, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro hu; exact ⟨hall_in ⟨u, hu⟩, hu⟩
    have hI_card : I.card = n := by rw [hI_eq, Finset.card_range]
    have hV_sub : V ⊆ (Finset.range gs.length).image (n + ·) := by
      intro v hv
      have ⟨hvR, hnv⟩ := Finset.mem_filter.mp hv
      have hv_le : v ≤ wout := le_of_mem_reachStop hwf none _ _ hvR
      exact Finset.mem_image.mpr ⟨v - n, Finset.mem_range.mpr (by omega), by omega⟩
    have hV_card_le : V.card ≤ n :=
      le_trans (Finset.card_le_card hV_sub) (le_trans Finset.card_image_le (by rw [Finset.card_range]; exact hglen_n))
    have hIV_disj : Disjoint I V := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hIV_union : I ∪ V = R := by
      ext u; simp only [I, V, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hlt : u < n
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
    have hR_card : R.card = n + V.card := by
      rw [← hIV_union, Finset.card_union_of_disjoint hIV_disj, hI_card]
    by_cases hV0 : V = ∅
    · left
      have hwout_lt_n : wout < n := by
        by_contra hge
        have : wout ∈ V := Finset.mem_filter.mpr ⟨mem_reachStop_self wout, by omega⟩
        rw [hV0] at this; exact Finset.notMem_empty _ this
      have hReq : R = {wout} := reachStop_input hwout_lt_n
      have hn1 : n = 1 := by
        have h1 : R.card = 1 := by rw [hReq, Finset.card_singleton]
        rw [hR_card, hV0, Finset.card_empty] at h1; omega
      let i0 : Fin n := ⟨wout, hwout_lt_n⟩
      have hsout : sout = false := by
        cases hs : sout
        · rfl
        · exfalso
          apply hdep i0
          refine indep_of_mono_anti (hmono i0) (fun x hx => ?_)
          have hf0 : ∀ y : W n, f y = !(y i0) := fun y => by
            rw [hf_eq y, hs, xor_true_left]; exact congrArg Bool.not (evalWire_input gs i0 y)
          rw [hf0] at hx ⊢
          simp at hx ⊢
      have huniv : (Finset.univ : Finset (Fin n)) = {i0} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; omega
      have hfeq : f = fun x => x i0 := funext fun x => by
        rw [hf_eq x, hsout, xor_false_left]; exact evalWire_input gs i0 x
      rw [huniv, hfeq]
      intro M hL _
      simpa [leavesFn] using hL (fun x : W n => x i0)
    · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV0
      have hwout_ge_n : n ≤ wout := by
        obtain ⟨v, hv⟩ := hVne
        have ⟨hvR, hnv⟩ := Finset.mem_filter.mp hv
        have := le_of_mem_reachStop hwf none _ _ hvR
        omega
      let U := R.erase wout
      have hU_card : U.card + 1 = n + V.card := by
        rw [Finset.card_erase_add_one (mem_reachStop_self wout), hR_card]
      letI : ∀ v u, Decidable (usesWire gs n v u) := fun _ _ => Classical.propDecidable _
      let deg : ℕ → ℕ := fun u => (V.filter (fun v => usesWire gs n v u)).card
      have hV_wf : ∀ v ∈ V, n ≤ v ∧ v - n < gs.length := fun v hv => by
        have ⟨hvR, hnv⟩ := Finset.mem_filter.mp hv
        have := le_of_mem_reachStop hwf none _ _ hvR
        exact ⟨hnv, by omega⟩
      have hdeg_sum : U.sum deg = 2 * V.card := by
        have h1 : U.sum deg = ∑ u ∈ U, ∑ v ∈ V, (if usesWire gs n v u then 1 else 0) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          exact Finset.card_filter (fun v => usesWire gs n v u) V
        rw [h1, Finset.sum_comm]
        have h2 : ∀ v ∈ V, (∑ u ∈ U, if usesWire gs n v u then 1 else 0) = 2 := by
          intro v hv
          have ⟨hnv, hvl⟩ := hV_wf v hv
          have ⟨ha1, ha2, hne12⟩ := hwf (v - n) hvl
          have hgv : gateOf gs n v = gs[v - n] := List.getD_eq_getElem _ _ hvl
          have hvR : v ∈ R := (Finset.mem_filter.mp hv).1
          have hv_le : v ≤ wout := le_of_mem_reachStop hwf none _ _ hvR
          have hrg := reachStop_gate hwf (stop := none) (by simp) hnv hvl
          have ha1U : gs[v - n].2.1.2 ∈ U := Finset.mem_erase.mpr ⟨by omega,
            reachStop_subset_of_mem hwf none wout v hvR
              (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachStop_self _)))⟩
          have ha2U : gs[v - n].2.2.2 ∈ U := Finset.mem_erase.mpr ⟨by omega,
            reachStop_subset_of_mem hwf none wout v hvR
              (hrg ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachStop_self _)))⟩
          have hfil : U.filter (fun u => usesWire gs n v u) = {gs[v - n].2.1.2, gs[v - n].2.2.2} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, usesWire, hgv]
            constructor
            · rintro ⟨_, h | h⟩
              · exact Or.inl h.symm
              · exact Or.inr h.symm
            · rintro (rfl | rfl)
              · exact ⟨ha1U, Or.inl rfl⟩
              · exact ⟨ha2U, Or.inr rfl⟩
          rw [← Finset.card_filter, hfil, Finset.card_pair hne12]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hdeg_ge1 : ∀ u ∈ U, 1 ≤ deg u := by
        intro u hu
        have ⟨hne, huR⟩ := Finset.mem_erase.mp hu
        obtain ⟨v, hvR, hnv, _, _, _, hvuse⟩ := reachStop_parent hwf none wout u huR hne
        have hvV : v ∈ V := Finset.mem_filter.mpr ⟨hvR, hnv⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hvuse⟩⟩
      have hsum_excess : U.sum (fun u => deg u - 1) + U.card = 2 * V.card := by
        have hadd : U.sum (fun u => deg u - 1) + U.sum (fun _ => 1) = U.sum deg := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have := hdeg_ge1 u hu; omega
        simpa [hdeg_sum] using hadd
      have hdeg_le1_uniq : ∀ u ∈ U, deg u ≤ 1 →
          ∀ v1 v2, v1 ∈ R → v2 ∈ R → n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
            usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2 := by
        intro u _ hd1 v1 v2 hv1R hv2R hnv1 _ hnv2 _ hv1u hv2u
        by_contra hne
        have h1 : v1 ∈ V.filter (fun v => usesWire gs n v u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv1R, hnv1⟩, hv1u⟩
        have h2 : v2 ∈ V.filter (fun v => usesWire gs n v u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv2R, hnv2⟩, hv2u⟩
        have hsub : ({v1, v2} : Finset ℕ) ⊆ V.filter (fun v => usesWire gs n v u) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h1
          · rw [Finset.mem_singleton.mp hx2]; exact h2
        have h2le : 2 ≤ deg u := by
          calc 2 = ({v1, v2} : Finset ℕ).card := (Finset.card_pair hne).symm
            _ ≤ deg u := Finset.card_le_card hsub
        omega
      have hV_cases : V.card = n - 1 ∨ V.card = n := by omega
      rcases hV_cases with hVn1 | hVn
      · left
        have hex0 : U.sum (fun u => deg u - 1) = 0 := by omega
        have hdeg_all1 : ∀ u ∈ R, u ≠ wout → some u ≠ none →
            ∀ v1 v2, v1 ∈ R → v2 ∈ R → n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
              usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2 := by
          intro u huR hne _
          have huU : u ∈ U := Finset.mem_erase.mpr ⟨hne, huR⟩
          have hd0 : deg u - 1 = 0 := Finset.sum_eq_zero_iff.mp hex0 u huU
          exact hdeg_le1_uniq u huU (by omega)
        have hbag := leavesOf_nonstop_filter hwf hdeg_all1 wout (mem_reachStop_self wout) hwout_lt
        have hbag' : (leavesOf n gs none wout).map Prod.snd = (Finset.range n).val := by
          have hL : ((leavesOf n gs none wout).map Prod.snd).filter (fun z => some z ≠ none) =
              (leavesOf n gs none wout).map Prod.snd := by
            simp
          have hR : R.filter (fun z => z < n ∧ some z ≠ none) = Finset.range n := by
            simpa [I] using hI_eq
          rw [← hL, hbag, hR]
        obtain ⟨sg_nat, hlv_eq⟩ := multiset_map_snd_eq_nodup (leavesOf n gs none wout) (Finset.range n) hbag'
        have hst_wout := leavesOf_stree hwf none wout hwout_lt
        rw [hlv_eq] at hst_wout
        have hst_fin : stree (Finset.univ.val.map (fun i : Fin n => (sg_nat i.val, fun x : W n => x i)))
            (evalWire gs wout) := by
          have hmap : ((Finset.range n).val.map (fun a => (sg_nat a, a))).map (fun p => (p.1, evalWire gs p.2)) =
              Finset.univ.val.map (fun i : Fin n => (sg_nat i.val, fun x : W n => x i)) := by
            rw [Multiset.map_map]
            have hr : (Finset.range n).val = (Finset.univ : Finset (Fin n)).val.map Fin.val := by
              have hfin : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
                ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
                exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩
              rw [← hfin, Finset.image_val_of_injOn (fun a _ b _ h => Fin.ext h)]
            rw [hr, Multiset.map_map]
            refine Multiset.map_congr rfl (fun i _ => ?_)
            simp only [Function.comp_def]
            congr 1; funext x; exact evalWire_input gs i x
          rwa [hmap] at hst_wout
        have hst_f : stree (Finset.univ.val.map (fun i : Fin n => (xor sout (sg_nat i.val), fun x : W n => x i))) f := by
          have hfeq : f = fun x => xor sout (evalWire gs wout x) := funext hf_eq
          rw [hfeq]
          cases sout
          · simpa [xor_false_left] using hst_fin
          · simpa [xor_true_left, Multiset.map_map, Function.comp_def] using stree_neg hst_fin
        exact stree_force_all_pos hst_f hmono hdep
      · have hex1 : U.sum (fun u => deg u - 1) = 1 := by omega
        obtain ⟨u0, hu0U, hdu0_1, hdu_other⟩ := finset_sum_eq_one_iff hex1
        have ⟨hu0_ne, hu0R⟩ := Finset.mem_erase.mp hu0U
        have hu0_lt : u0 < n + gs.length := by
          have := le_of_mem_reachStop hwf none _ _ hu0R; omega
        have hdu0 : deg u0 = 2 := by have := hdeg_ge1 u0 hu0U; omega
        have hdeg_stop : ∀ u ∈ R, u ≠ wout → some u ≠ some u0 →
            ∀ v1 v2, v1 ∈ R → v2 ∈ R → n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
              usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2 := by
          intro u huR hne hnu0
          have huU : u ∈ U := Finset.mem_erase.mpr ⟨hne, huR⟩
          have hd0 : deg u - 1 = 0 := hdu_other u huU (fun heq => hnu0 (congrArg some heq))
          exact hdeg_le1_uniq u huU (by omega)
        have hdeg_low : ∀ u ∈ reachStop n gs none u0, u ≠ u0 → some u ≠ none →
            ∀ v1 v2, v1 ∈ reachStop n gs none u0 → v2 ∈ reachStop n gs none u0 →
              n ≤ v1 → v1 - n < gs.length → n ≤ v2 → v2 - n < gs.length →
              usesWire gs n v1 u → usesWire gs n v2 u → v1 = v2 := by
          intro u huLow hnu0 _ v1 v2 hv1 hv2 hnv1 hv1l hnv2 hv2l hv1u hv2u
          have huR : u ∈ R := reachStop_subset_of_mem hwf none wout u0 hu0R huLow
          have hu_le : u ≤ u0 := le_of_mem_reachStop hwf none _ _ huLow
          have hu0_le : u0 ≤ wout := le_of_mem_reachStop hwf none _ _ hu0R
          exact hdeg_stop u huR (by omega) (fun h => hnu0 (Option.some.inj h)) v1 v2
            (reachStop_subset_of_mem hwf none wout u0 hu0R hv1)
            (reachStop_subset_of_mem hwf none wout u0 hu0R hv2)
            hnv1 hv1l hnv2 hv2l hv1u hv2u
        let S : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ reachStop n gs none u0)
        let Rin : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ reachStop n gs (some u0) wout ∧ i.val ≠ u0)
        have hdisj_RS : Disjoint Rin S := by
          rw [Finset.disjoint_left]
          intro i hiR hiS
          have ⟨hiUp, hine⟩ := (Finset.mem_filter.mp hiR).2
          have hiLow := (Finset.mem_filter.mp hiS).2
          let M := (reachStop n gs (some u0) wout ∩ reachStop n gs none u0).filter (· ≠ u0)
          have hMne : M.Nonempty := ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hiUp, hiLow⟩, hine⟩⟩
          let m := M.max' hMne
          have ⟨hmI, hmne⟩ := Finset.mem_filter.mp (Finset.max'_mem M hMne)
          have ⟨hmUp, hmLow⟩ := Finset.mem_inter.mp hmI
          have hm_le_u0 : m ≤ u0 := le_of_mem_reachStop hwf none _ _ hmLow
          have hu0_le_out : u0 ≤ wout := le_of_mem_reachStop hwf none _ _ hu0R
          obtain ⟨v1, hv1Up, hnv1, hv1l, hv1st, hmv1, hv1u⟩ :=
            reachStop_parent hwf (some u0) wout m hmUp (by omega)
          obtain ⟨v2, hv2Low, hnv2, hv2l, _, hmv2, hv2u⟩ :=
            reachStop_parent hwf none u0 m hmLow hmne
          have hmR : m ∈ R := reachStop_subset_of_mem hwf none wout u0 hu0R hmLow
          have hv1R : v1 ∈ R := reachStop_subset_none hwf (some u0) wout hv1Up
          have hv2R : v2 ∈ R := reachStop_subset_of_mem hwf none wout u0 hu0R hv2Low
          have hv12 : v1 = v2 := hdeg_stop m hmR (by omega) (fun h => hmne (Option.some.inj h))
            v1 v2 hv1R hv2R hnv1 hv1l hnv2 hv2l hv1u hv2u
          subst hv12
          have hvM : v1 ∈ M := Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨hv1Up, hv2Low⟩, fun h => hv1st (congrArg some h)⟩
          have hle := Finset.le_max' M v1 hvM
          omega
        have huniv_RS : Rin ∪ S = Finset.univ := by
          ext i
          simp only [Rin, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hiS : i.val ∈ reachStop n gs none u0
          · exact Or.inr hiS
          · have hiR : i.val ∈ R := hall_in i
            rcases Finset.mem_union.mp (reach_none_subset_stop_union hwf u0 wout hiR) with hup | hlow
            · exact Or.inl ⟨hup, fun heq => hiS (by rw [heq]; exact mem_reachStop_self u0)⟩
            · exact absurd hlow hiS
        have hRin_eq : Rin = Finset.univ \ S := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · exact fun hi => Finset.disjoint_left.mp hdisj_RS hi
          · intro hni
            have hmem : i ∈ Rin ∪ S := huniv_RS ▸ Finset.mem_univ i
            exact (Finset.mem_union.mp hmem).resolve_right hni
        let h : W n → Bool := evalWire gs u0
        have hbag_low := leavesOf_nonstop_filter hwf hdeg_low u0 (mem_reachStop_self u0) hu0_lt
        have hS_img : (reachStop n gs none u0).filter (fun z => z < n ∧ some z ≠ none) = S.image Fin.val := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk, hlt, _⟩
            exact ⟨⟨k, hlt⟩, hk, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, i.isLt, by simp⟩
        have hbag_low' : (leavesOf n gs none u0).map Prod.snd = (S.image Fin.val).val := by
          have hL : ((leavesOf n gs none u0).map Prod.snd).filter (fun z => some z ≠ none) =
              (leavesOf n gs none u0).map Prod.snd := by simp
          rw [← hL, hbag_low, hS_img]
        obtain ⟨sgS_nat, hlv_low⟩ := multiset_map_snd_eq_nodup (leavesOf n gs none u0) (S.image Fin.val) hbag_low'
        have hslow : stree (S.val.map (fun i : Fin n => (sgS_nat i.val, fun x : W n => x i))) h := by
          have hst := leavesOf_stree hwf none u0 hu0_lt
          rw [hlv_low] at hst
          have hmap : ((S.image Fin.val).val.map (fun a => (sgS_nat a, a))).map (fun p => (p.1, evalWire gs p.2)) =
              S.val.map (fun i : Fin n => (sgS_nat i.val, fun x : W n => x i)) := by
            rw [Finset.image_val_of_injOn (fun a _ b _ h => Fin.ext h), Multiset.map_map, Multiset.map_map]
            refine Multiset.map_congr rfl (fun i _ => ?_)
            simp only [Function.comp_def]
            congr 1; funext x; exact evalWire_input gs i x
          rwa [hmap] at hst
        let mUp := leavesOf n gs (some u0) wout
        have hmUp_nonstop := leavesOf_nonstop_filter hwf hdeg_stop wout (mem_reachStop_self wout) hwout_lt
        have hmUp_cnt := leavesOf_stop_count hwf hdeg_stop wout (mem_reachStop_self wout) hwout_lt
        have hV_above_u0 : ∀ v ∈ V, usesWire gs n v u0 → v ∈ reachStop n gs (some u0) wout ∧ v ≠ u0 := by
          intro v hv hvuse
          have ⟨hnv, hvl⟩ := hV_wf v hv
          have hgv : gateOf gs n v = gs[v - n] := List.getD_eq_getElem _ _ hvl
          have ⟨ha1, ha2, _⟩ := hwf (v - n) hvl
          have hu0_lt_v : u0 < v := by
            rcases hvuse with h1 | h2 <;> rw [hgv] at * <;> omega
          have hvR : v ∈ R := (Finset.mem_filter.mp hv).1
          have hv_not_low : v ∉ reachStop n gs none u0 := fun hmem => by
            have := le_of_mem_reachStop hwf none _ _ hmem; omega
          have hvUp : v ∈ reachStop n gs (some u0) wout :=
            (Finset.mem_union.mp (reach_none_subset_stop_union hwf u0 wout hvR)).resolve_right hv_not_low
          exact ⟨hvUp, by omega⟩
        have hcnt_u0 : Multiset.count u0 (mUp.map Prod.snd) = 2 := by
          have hfil_eq : (reachStop n gs (some u0) wout).filter
              (fun v => n ≤ v ∧ v - n < gs.length ∧ v ≠ u0 ∧ usesWire gs n v u0) =
              V.filter (fun v => usesWire gs n v u0) := by
            ext v
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hvUp, hnv, _, _, hvuse⟩
              exact ⟨Finset.mem_filter.mpr ⟨reachStop_subset_none hwf (some u0) wout hvUp, hnv⟩, hvuse⟩
            · rintro ⟨hvV, hvuse⟩
              have ⟨hnv, hvl⟩ := hV_wf v hvV
              have ⟨hvUp, hvne⟩ := hV_above_u0 v hvV hvuse
              exact ⟨hvUp, hnv, hvl, hvne, hvuse⟩
          rw [hmUp_cnt, if_neg (Ne.symm hu0_ne), zero_add, hfil_eq]
          exact hdu0
        let mUpR := mUp.filter (fun p => p.2 ≠ u0)
        let mUpU := mUp.filter (fun p => p.2 = u0)
        have hmUp_split : mUp = mUpR + mUpU := by
          have h := (Multiset.filter_add_not (fun p : Bool × ℕ => p.2 ≠ u0) mUp).symm
          simpa [mUpR, mUpU] using h
        have hmUpU_card : mUpU.card = 2 := by
          have h1 : mUpU.card = Multiset.count u0 (mUp.map Prod.snd) := by
            rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
            simp only [mUpU, eq_comm]; rfl
          rw [h1, hcnt_u0]
        obtain ⟨p1, hp1, p2, hmUpU_eq⟩ :
            ∃ p1 ∈ mUpU, ∃ p2, mUpU = {p1, p2} := by
          have hne : mUpU ≠ 0 := fun h0 => by rw [h0] at hmUpU_card; simp at hmUpU_card
          obtain ⟨p1, hp1⟩ := Multiset.exists_mem_of_ne_zero hne
          obtain ⟨m1, hm1⟩ := Multiset.exists_cons_of_mem hp1
          have hm1_card : m1.card = 1 := by rw [hm1, Multiset.card_cons] at hmUpU_card; omega
          obtain ⟨p2, rfl⟩ := Multiset.card_eq_one.mp hm1_card
          exact ⟨p1, hp1, p2, hm1⟩
        have hp1_u0 : p1.2 = u0 := (Multiset.mem_filter.mp hp1).2
        have hp2 : p2 ∈ mUpU := by rw [hmUpU_eq]; simp
        have hp2_u0 : p2.2 = u0 := (Multiset.mem_filter.mp hp2).2
        have hRin_img : (reachStop n gs (some u0) wout).filter (fun z => z < n ∧ some z ≠ some u0) =
            Rin.image Fin.val := by
          ext k
          simp only [Rin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk, hlt, hne⟩
            exact ⟨⟨k, hlt⟩, ⟨hk, fun h => hne (congrArg some h)⟩, rfl⟩
          · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
            exact ⟨hi, i.isLt, fun h => hne (Option.some.inj h)⟩
        have hmUpR_snd : mUpR.map Prod.snd = (Rin.image Fin.val).val := by
          have h1 : mUpR.map Prod.snd = (mUp.map Prod.snd).filter (fun z => some z ≠ some u0) := by
            simp only [mUpR, Multiset.filter_map]
            refine congrArg (Multiset.map Prod.snd) (Multiset.filter_congr (fun p _ => ?_))
            simp [Function.comp_def]
          rw [h1, hmUp_nonstop, hRin_img]
        obtain ⟨sgR_nat, hlv_upR⟩ := multiset_map_snd_eq_nodup mUpR (Rin.image Fin.val) hmUpR_snd
        have hst_up_raw := leavesOf_stree hwf (some u0) wout hwout_lt
        have hst_up_f : stree (Rin.val.map (fun i : Fin n => (xor sout (sgR_nat i.val), fun x : W n => x i)) +
            {(xor sout p1.1, h), (xor sout p2.1, h)}) f := by
          have hmap_R : (mUpR.map (fun p => (p.1, evalWire gs p.2))) =
              Rin.val.map (fun i : Fin n => (sgR_nat i.val, fun x : W n => x i)) := by
            rw [hlv_upR, Finset.image_val_of_injOn (fun a _ b _ h => Fin.ext h), Multiset.map_map, Multiset.map_map]
            refine Multiset.map_congr rfl (fun i _ => ?_)
            simp only [Function.comp_def]
            congr 1; funext x; exact evalWire_input gs i x
          have hmap_U : (mUpU.map (fun p => (p.1, evalWire gs p.2))) = {(p1.1, h), (p2.1, h)} := by
            rw [hmUpU_eq]
            change Multiset.map _ (p1 ::ₘ {p2}) = (p1.1, h) ::ₘ {(p2.1, h)}
            simp [hp1_u0, hp2_u0, h]
          have hst_w : stree (Rin.val.map (fun i : Fin n => (sgR_nat i.val, fun x : W n => x i)) +
              {(p1.1, h), (p2.1, h)}) (evalWire gs wout) := by
            rw [← hmap_R, ← hmap_U, ← Multiset.map_add, ← hmUp_split]
            exact hst_up_raw
          have hfeq : f = fun x => xor sout (evalWire gs wout x) := funext hf_eq
          rw [hfeq]
          cases sout
          · simpa [xor_false_left] using hst_w
          · have hneg := stree_neg hst_w
            have hm : (Rin.val.map (fun i : Fin n => (sgR_nat i.val, fun x : W n => x i)) +
                {(p1.1, h), (p2.1, h)}).map (fun p => (!p.1, p.2)) =
                Rin.val.map (fun i : Fin n => (!(sgR_nat i.val), fun x : W n => x i)) +
                {(!p1.1, h), (!p2.1, h)} := by
              rw [Multiset.map_add, Multiset.map_map]
              simp [Function.comp_def]
            rw [hm] at hneg
            simpa [xor_true_left] using hneg
        let s1 := xor sout p1.1
        let s2 := xor sout p2.1
        have hsgR_false : ∀ i ∈ Rin, xor sout (sgR_nat i.val) = false := by
          intro i hiR
          cases hsi : xor sout (sgR_nat i.val)
          · rfl
          · exfalso
            have hiS : i ∉ S := Finset.disjoint_left.mp hdisj_RS hiR
            have hind_h : IndepVar i h := fun x b =>
              stree_dep_only hslow _ _ (fun j hjS => by
                have hji : j ≠ i := fun heq => hiS (heq ▸ hjS)
                simp [Function.update_of_ne hji])
            have ha : AntiVar i f := stree_anti hst_up_f (fun p hp => by
              rcases Multiset.mem_add.mp hp with hpR | hpU
              · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hpR
                by_cases hji : j = i
                · subst hji; exact Or.inr ⟨hsi, fun x hx => by simpa using hx⟩
                · have hind : IndepVar i (fun x : W n => x j) := fun x b => by
                    simp [Function.update_of_ne hji]
                  cases hjj : xor sout (sgR_nat j.val)
                  · exact Or.inl ⟨rfl, anti_of_indep hind⟩
                  · exact Or.inr ⟨rfl, mono_of_indep hind⟩
              · rcases Multiset.mem_cons.mp hpU with rfl | hpU2
                · cases hs1 : s1
                  · exact Or.inl ⟨hs1, anti_of_indep hind_h⟩
                  · exact Or.inr ⟨hs1, mono_of_indep hind_h⟩
                · rw [Multiset.mem_singleton.mp hpU2]
                  cases hs2 : s2
                  · exact Or.inl ⟨hs2, anti_of_indep hind_h⟩
                  · exact Or.inr ⟨hs2, mono_of_indep hind_h⟩)
            exact hdep i (indep_of_mono_anti (hmono i) ha)
        have hup_pos : stree (posLeaves Rin + {(s1, h), (s2, h)}) f := by
          have hRmap : Rin.val.map (fun i : Fin n => (xor sout (sgR_nat i.val), fun x : W n => x i)) =
              posLeaves Rin := by
            simp only [posLeaves]
            exact Multiset.map_congr rfl (fun i hi => by rw [hsgR_false i (Finset.mem_val.mp hi)])
          rwa [hRmap] at hst_up_f
        have hboth_false : ∀ (h0 : W n → Bool) (sg0 : Fin n → Bool),
            stree (S.val.map (fun i : Fin n => (sg0 i, fun x : W n => x i))) h0 →
            stree (posLeaves Rin + {(false, h0), (false, h0)}) f →
            ∃ (S' : Finset (Fin n)) (h' : W n → Bool),
              treeP (leavesFn S') h' ∧ treeP (leavesFn (Finset.univ \ S') + {h', h'}) f := by
          intro h0 sg0 hs0 hup0
          have hsg0_false : ∀ i ∈ S, sg0 i = false := by
            intro i hiS
            cases hsi : sg0 i
            · rfl
            · exfalso
              have ha_h0 : AntiVar i h0 := stree_anti hs0 (fun p hp => by
                obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hp
                by_cases hji : j = i
                · subst hji; exact Or.inr ⟨hsi, fun x hx => by simpa using hx⟩
                · have hind : IndepVar i (fun x : W n => x j) := fun x b => by
                    simp [Function.update_of_ne hji]
                  cases hsj : sg0 j
                  · exact Or.inl ⟨rfl, anti_of_indep hind⟩
                  · exact Or.inr ⟨rfl, mono_of_indep hind⟩)
              have ha_f : AntiVar i f := stree_anti hup0 (fun p hp => by
                rcases Multiset.mem_add.mp hp with hpR | hpU
                · obtain ⟨j, hjR, rfl⟩ := Multiset.mem_map.mp hpR
                  have hji : j ≠ i := fun heq => Finset.disjoint_left.mp hdisj_RS (heq ▸ hjR) hiS
                  exact Or.inl ⟨rfl, anti_of_indep (fun x b => by simp [Function.update_of_ne hji])⟩
                · rcases Multiset.mem_cons.mp hpU with rfl | hpU2
                  · exact Or.inl ⟨rfl, ha_h0⟩
                  · rw [Multiset.mem_singleton.mp hpU2]; exact Or.inl ⟨rfl, ha_h0⟩)
              exact hdep i (indep_of_mono_anti (hmono i) ha_f)
          have htr_low : treeP (leavesFn S) h0 := by
            have hSmap : S.val.map (fun i : Fin n => (sg0 i, fun x : W n => x i)) = posLeaves S := by
              simp only [posLeaves]
              exact Multiset.map_congr rfl (fun i hi => by rw [hsg0_false i (Finset.mem_val.mp hi)])
            rw [hSmap] at hs0
            exact stree_posLeaves_to_treeP hs0
          have htr_up : treeP (leavesFn (Finset.univ \ S) + {h0, h0}) f := by
            have hpos : ∀ p ∈ posLeaves Rin + {(false, h0), (false, h0)}, p.1 = false := by
              intro p hp
              rcases Multiset.mem_add.mp hp with hpR | hpU
              · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hpR; rfl
              · rcases Multiset.mem_cons.mp hpU with rfl | hpU2
                · rfl
                · rw [Multiset.mem_singleton.mp hpU2]
            have htr1 := stree_all_pos hup0 hpos
            have hmap : (posLeaves Rin + {(false, h0), (false, h0)}).map Prod.snd =
                leavesFn (Finset.univ \ S) + {h0, h0} := by
              rw [Multiset.map_add, ← hRin_eq]
              simp [posLeaves, leavesFn, Multiset.map_map, Function.comp_def]
            rwa [hmap] at htr1
          exact ⟨S, h0, htr_low, htr_up⟩
        cases hs1 : s1 <;> cases hs2 : s2
        · rw [hs1, hs2] at hup_pos
          exact Or.inr (hboth_false h (fun i => sgS_nat i.val) hslow hup_pos)
        · rw [hs1, hs2] at hup_pos
          exact Or.inl (stree_caseB hdisj_RS huniv_RS hslow hup_pos hmono hdep)
        · rw [hs1, hs2] at hup_pos
          have hswap : posLeaves Rin + {(true, h), (false, h)} =
              posLeaves Rin + {(false, h), (true, h)} := by
            congr 1; exact Multiset.pair_comm (true, h) (false, h)
          rw [hswap] at hup_pos
          exact Or.inl (stree_caseB hdisj_RS huniv_RS hslow hup_pos hmono hdep)
        · rw [hs1, hs2] at hup_pos
          have hup_neg := stree_flip_all_pair hup_pos
          have hslow_neg : stree (S.val.map (fun i : Fin n => (!(sgS_nat i.val), fun x : W n => x i)))
              (fun x => !(h x)) := by
            simpa [Multiset.map_map, Function.comp_def] using stree_neg hslow
          exact Or.inr (hboth_false (fun x => !(h x)) (fun i => !(sgS_nat i.val)) hslow_neg hup_neg)


private def chi {m : ℕ} (a : Finset (Fin m)) : W m :=
  fun i => decide (i ∈ a)

private def isMin {m : ℕ} (T : Finset (Fin m)) (g : W m → Bool) (a : Finset (Fin m)) : Prop :=
  a ⊆ T ∧ g (chi a) = true ∧ ∀ i ∈ a, g (chi (a.erase i)) = false

private def isMax {m : ℕ} (T : Finset (Fin m)) (g : W m → Bool) (b : Finset (Fin m)) : Prop :=
  b ⊆ T ∧ g (chi (T \ b)) = false ∧ ∀ i ∈ b, g (chi (T \ (b.erase i))) = true

private lemma varFn_inj_cert {m : ℕ} {i j : Fin m}
    (h : (fun x : W m => x i) = (fun x : W m => x j)) : i = j := by
  have h1 := congrFun h (Function.update (fun _ : Fin m => false) i true)
  simp only [Function.update_self] at h1
  by_contra hne
  have h2 : Function.update (fun _ : Fin m => false) i true j = false :=
    Function.update_of_ne (Ne.symm hne) true (fun _ => false)
  rw [h2] at h1
  exact Bool.noConfusion h1

private lemma leavesFn_nodup {m : ℕ} (T : Finset (Fin m)) : (leavesFn T).Nodup := by
  unfold leavesFn
  exact T.nodup.map (fun a b h => varFn_inj_cert h)

private lemma mem_leavesFn {m : ℕ} {T : Finset (Fin m)} {g : W m → Bool} :
    g ∈ leavesFn T ↔ ∃ i ∈ T, (fun x : W m => x i) = g := by
  simp [leavesFn]

private lemma leavesFn_singleton_iff {m : ℕ} {T : Finset (Fin m)} {g : W m → Bool}
    (h : leavesFn T = {g}) : ∃ i, T = {i} ∧ g = (fun x => x i) := by
  have hmem : g ∈ leavesFn T := h ▸ Multiset.mem_singleton_self g
  obtain ⟨i, hiT, hig⟩ := mem_leavesFn.mp hmem
  refine ⟨i, ?_, hig.symm⟩
  ext j
  simp only [Finset.mem_singleton]
  constructor
  · intro hjT
    have hj : (fun x : W m => x j) ∈ ({g} : Multiset (W m → Bool)) :=
      h ▸ mem_leavesFn.mpr ⟨j, hjT, rfl⟩
    rw [Multiset.mem_singleton] at hj
    exact varFn_inj_cert (hj.trans hig.symm)
  · rintro rfl
    exact hiT

private lemma leavesFn_union {m : ℕ} {T1 T2 : Finset (Fin m)} (hd : Disjoint T1 T2) :
    leavesFn (T1 ∪ T2) = leavesFn T1 + leavesFn T2 := by
  unfold leavesFn
  rw [← Finset.disjUnion_eq_union T1 T2 hd]
  exact Multiset.map_add _ _ _

private lemma leavesFn_split {m : ℕ} {T : Finset (Fin m)} {s1 s2 : Multiset (W m → Bool)}
    (h : leavesFn T = s1 + s2) :
    ∃ T1 T2 : Finset (Fin m), Disjoint T1 T2 ∧ T = T1 ∪ T2 ∧
      s1 = leavesFn T1 ∧ s2 = leavesFn T2 := by
  classical
  let T1 := T.filter (fun i => (fun x : W m => x i) ∈ s1)
  let T2 := T \ T1
  have hnd : (s1 + s2).Nodup := h ▸ leavesFn_nodup T
  have hnd1 : s1.Nodup := (Multiset.nodup_add.mp hnd).1
  have hnd2 : s2.Nodup := (Multiset.nodup_add.mp hnd).2.1
  have hdisj_s : Disjoint s1 s2 := (Multiset.nodup_add.mp hnd).2.2
  have hd12 : Disjoint T1 T2 := Finset.disjoint_sdiff
  have hun : T = T1 ∪ T2 := by
    ext i; simp only [T1, T2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hs1 : s1 = leavesFn T1 := by
    refine (Multiset.Nodup.ext hnd1 (leavesFn_nodup T1)).mpr (fun g => ?_)
    rw [mem_leavesFn]
    constructor
    · intro hg
      have hgT : g ∈ leavesFn T := h ▸ Multiset.mem_add.mpr (Or.inl hg)
      obtain ⟨i, hiT, rfl⟩ := mem_leavesFn.mp hgT
      exact ⟨i, Finset.mem_filter.mpr ⟨hiT, hg⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
  have hs2 : s2 = leavesFn T2 := by
    refine (Multiset.Nodup.ext hnd2 (leavesFn_nodup T2)).mpr (fun g => ?_)
    rw [mem_leavesFn]
    constructor
    · intro hg
      have hgT : g ∈ leavesFn T := h ▸ Multiset.mem_add.mpr (Or.inr hg)
      obtain ⟨i, hiT, rfl⟩ := mem_leavesFn.mp hgT
      have hnot1 : (fun x : W m => x i) ∉ s1 := fun h1 => Multiset.disjoint_left.mp hdisj_s h1 hg
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hiT, fun h1 => hnot1 (Finset.mem_filter.mp h1).2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
      have hnot1 : (fun x : W m => x i) ∉ s1 := fun h1 =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiT, h1⟩)
      have hmem : (fun x : W m => x i) ∈ s1 + s2 := h ▸ mem_leavesFn.mpr ⟨i, hiT, rfl⟩
      exact (Multiset.mem_add.mp hmem).resolve_left hnot1
  exact ⟨T1, T2, hd12, hun, hs1, hs2⟩

private lemma treeP_props {m : ℕ} {s : Multiset (W m → Bool)} {g : W m → Bool}
    (ht : treeP s g) :
    ∀ T : Finset (Fin m), s = leavesFn T →
      (∀ x y : W m, (∀ i ∈ T, x i = y i) → g x = g y) ∧
      (∀ x y : W m, (∀ i ∈ T, x i = true → y i = true) → g x = true → g y = true) ∧
      (g (chi ∅) = false ∧ g (chi T) = true) ∧
      (∀ a b, isMin T g a → isMax T g b → (a ∩ b).card = 1) ∧
      (∀ j ∈ T, ∃ a b, isMin T g a ∧ isMax T g b ∧ j ∈ a ∩ b) := by
  apply ht (fun s' g' => ∀ T : Finset (Fin m), s' = leavesFn T →
      (∀ x y : W m, (∀ i ∈ T, x i = y i) → g' x = g' y) ∧
      (∀ x y : W m, (∀ i ∈ T, x i = true → y i = true) → g' x = true → g' y = true) ∧
      (g' (chi ∅) = false ∧ g' (chi T) = true) ∧
      (∀ a b, isMin T g' a → isMax T g' b → (a ∩ b).card = 1) ∧
      (∀ j ∈ T, ∃ a b, isMin T g' a ∧ isMax T g' b ∧ j ∈ a ∩ b))
  · intro g0 T hT
    obtain ⟨i, rfl, rfl⟩ := leavesFn_singleton_iff hT.symm
    refine ⟨fun x y hxy => hxy i (Finset.mem_singleton_self i),
            fun x y hxy hx => hxy i (Finset.mem_singleton_self i) hx,
            ⟨by simp [chi], by simp [chi]⟩, ?_, ?_⟩
    · intro a b ha hb
      have hai : a = {i} := by
        have hne : a.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem] at ha
          simp [isMin, chi] at ha
        obtain ⟨j, hj⟩ := hne
        have hji : j = i := Finset.mem_singleton.mp (ha.1 hj)
        subst hji
        exact Finset.Subset.antisymm ha.1 (Finset.singleton_subset_iff.mpr hj)
      have hbi : b = {i} := by
        have hne : b.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem] at hb
          simp [isMax, chi] at hb
        obtain ⟨j, hj⟩ := hne
        have hji : j = i := Finset.mem_singleton.mp (hb.1 hj)
        subst hji
        exact Finset.Subset.antisymm hb.1 (Finset.singleton_subset_iff.mpr hj)
      rw [hai, hbi]; simp
    · intro j hj
      rw [Finset.mem_singleton] at hj; subst j
      refine ⟨{i}, {i}, ⟨Finset.Subset.refl _, by simp [chi], fun k hk => by
        rw [Finset.mem_singleton] at hk; subst k; simp [chi]⟩,
        ⟨Finset.Subset.refl _, by simp [chi], fun k hk => by
        rw [Finset.mem_singleton] at hk; subst k; simp [chi]⟩, by simp⟩
  · intro s1 s2 u v ih1 ih2
    have hcomm_setup : ∀ T : Finset (Fin m), s1 + s2 = leavesFn T →
        ∃ T1 T2 : Finset (Fin m), Disjoint T1 T2 ∧ T = T1 ∪ T2 ∧
          (∀ x y : W m, (∀ i ∈ T1, x i = y i) → u x = u y) ∧
          (∀ x y : W m, (∀ i ∈ T1, x i = true → y i = true) → u x = true → u y = true) ∧
          (u (chi ∅) = false ∧ u (chi T1) = true) ∧
          (∀ a b, isMin T1 u a → isMax T1 u b → (a ∩ b).card = 1) ∧
          (∀ j ∈ T1, ∃ a b, isMin T1 u a ∧ isMax T1 u b ∧ j ∈ a ∩ b) ∧
          (∀ x y : W m, (∀ i ∈ T2, x i = y i) → v x = v y) ∧
          (∀ x y : W m, (∀ i ∈ T2, x i = true → y i = true) → v x = true → v y = true) ∧
          (v (chi ∅) = false ∧ v (chi T2) = true) ∧
          (∀ a b, isMin T2 v a → isMax T2 v b → (a ∩ b).card = 1) ∧
          (∀ j ∈ T2, ∃ a b, isMin T2 v a ∧ isMax T2 v b ∧ j ∈ a ∩ b) := by
      intro T hT
      obtain ⟨T1, T2, hd, hun, hs1, hs2⟩ := leavesFn_split hT.symm
      obtain ⟨d1, m1, zo1, int1, r1⟩ := ih1 T1 hs1
      obtain ⟨d2, m2, zo2, int2, r2⟩ := ih2 T2 hs2
      exact ⟨T1, T2, hd, hun, d1, m1, zo1, int1, r1, d2, m2, zo2, int2, r2⟩
    have hT1_ne : ∀ (T1 : Finset (Fin m)), u (chi ∅) = false → u (chi T1) = true → T1.Nonempty := by
      intro T1 h0 h1
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, h0] at h1; exact Bool.noConfusion h1
    have hT2_ne : ∀ (T2 : Finset (Fin m)), v (chi ∅) = false → v (chi T2) = true → T2.Nonempty := by
      intro T2 h0 h1
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, h0] at h1; exact Bool.noConfusion h1
    constructor
    · intro T hT
      obtain ⟨T1, T2, hd, rfl, d1, m1, zo1, int1, r1, d2, m2, zo2, int2, r2⟩ := hcomm_setup T hT
      have hu_chi_inter : ∀ a : Finset (Fin m), u (chi a) = u (chi (a ∩ T1)) := fun a =>
        d1 _ _ (fun i hi => by simp [chi, hi])
      have hv_chi_inter : ∀ a : Finset (Fin m), v (chi a) = v (chi (a ∩ T2)) := fun a =>
        d2 _ _ (fun i hi => by simp [chi, hi])
      have hu_sdiff : ∀ b : Finset (Fin m), u (chi ((T1 ∪ T2) \ b)) = u (chi (T1 \ (b ∩ T1))) := fun b =>
        d1 _ _ (fun i hi => by simp [chi, hi])
      have hv_sdiff : ∀ b : Finset (Fin m), v (chi ((T1 ∪ T2) \ b)) = v (chi (T2 \ (b ∩ T2))) := fun b =>
        d2 _ _ (fun i hi => by simp [chi, hi])
      have hmin_and : ∀ a, isMin (T1 ∪ T2) (fun x => u x && v x) a →
          isMin T1 u (a ∩ T1) ∧ isMin T2 v (a ∩ T2) := by
        intro a ⟨hsub, ht_a, her⟩
        simp only [Bool.and_eq_true] at ht_a
        rw [hu_chi_inter] at ht_a
        rw [hv_chi_inter] at ht_a
        refine ⟨⟨Finset.inter_subset_right, ht_a.1, fun i hi => ?_⟩,
                ⟨Finset.inter_subset_right, ht_a.2, fun i hi => ?_⟩⟩
        · have hia : i ∈ a := (Finset.mem_inter.mp hi).1
          have hi1 : i ∈ T1 := (Finset.mem_inter.mp hi).2
          have hi2 : i ∉ T2 := Finset.disjoint_left.mp hd hi1
          have h0 := her i hia
          have heq1 : (a.erase i) ∩ T1 = (a ∩ T1).erase i := by ext k; simp
          have heq2 : (a.erase i) ∩ T2 = a ∩ T2 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, ha⟩, hk⟩ => ⟨ha, hk⟩, fun ⟨ha, hk⟩ => ⟨⟨fun hki => hi2 (hki ▸ hk), ha⟩, hk⟩⟩
          dsimp only at h0
          rw [hu_chi_inter, hv_chi_inter, heq1, heq2, ht_a.2, Bool.and_true] at h0
          exact h0
        · have hia : i ∈ a := (Finset.mem_inter.mp hi).1
          have hi2 : i ∈ T2 := (Finset.mem_inter.mp hi).2
          have hi1 : i ∉ T1 := Finset.disjoint_right.mp hd hi2
          have h0 := her i hia
          have heq2 : (a.erase i) ∩ T2 = (a ∩ T2).erase i := by ext k; simp
          have heq1 : (a.erase i) ∩ T1 = a ∩ T1 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, ha⟩, hk⟩ => ⟨ha, hk⟩, fun ⟨ha, hk⟩ => ⟨⟨fun hki => hi1 (hki ▸ hk), ha⟩, hk⟩⟩
          dsimp only at h0
          rw [hu_chi_inter, hv_chi_inter, heq1, heq2, ht_a.1, Bool.true_and] at h0
          exact h0
      have hmax_and : ∀ b, isMax (T1 ∪ T2) (fun x => u x && v x) b →
          (b ⊆ T1 ∧ isMax T1 u b) ∨ (b ⊆ T2 ∧ isMax T2 v b) := by
        intro b ⟨hsub, hf_b, her⟩
        simp only [Bool.and_eq_false_iff] at hf_b
        rcases hf_b with hu0 | hv0
        · left
          rw [hu_sdiff] at hu0
          have hb1 : b ⊆ T1 := by
            intro i hib
            by_contra hi1
            have hi2 : i ∈ T2 := (Finset.mem_union.mp (hsub hib)).resolve_left hi1
            have h1 := her i hib
            have heq : (b.erase i) ∩ T1 = b ∩ T1 := by
              ext k; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hb⟩, hk⟩ => ⟨hb, hk⟩, fun ⟨hb, hk⟩ => ⟨⟨fun hki => hi1 (hki ▸ hk), hb⟩, hk⟩⟩
            rw [Bool.and_eq_true, hu_sdiff, heq, hu0] at h1
            exact Bool.noConfusion h1.1
          have hbi : b ∩ T1 = b := Finset.inter_eq_left.mpr hb1
          rw [hbi] at hu0
          refine ⟨hb1, hb1, hu0, fun i hi => ?_⟩
          have h1 := her i hi
          rw [Bool.and_eq_true, hu_sdiff, Finset.inter_eq_left.mpr ((Finset.erase_subset i b).trans hb1)] at h1
          exact h1.1
        · right
          rw [hv_sdiff] at hv0
          have hb2 : b ⊆ T2 := by
            intro i hib
            by_contra hi2
            have hi1 : i ∈ T1 := (Finset.mem_union.mp (hsub hib)).resolve_right hi2
            have h1 := her i hib
            have heq : (b.erase i) ∩ T2 = b ∩ T2 := by
              ext k; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hb⟩, hk⟩ => ⟨hb, hk⟩, fun ⟨hb, hk⟩ => ⟨⟨fun hki => hi2 (hki ▸ hk), hb⟩, hk⟩⟩
            rw [Bool.and_eq_true, hv_sdiff, heq, hv0] at h1
            exact Bool.noConfusion h1.2
          have hbi : b ∩ T2 = b := Finset.inter_eq_left.mpr hb2
          rw [hbi] at hv0
          refine ⟨hb2, hb2, hv0, fun i hi => ?_⟩
          have h1 := her i hi
          rw [Bool.and_eq_true, hv_sdiff, Finset.inter_eq_left.mpr ((Finset.erase_subset i b).trans hb2)] at h1
          exact h1.2
      refine ⟨fun x y hxy => by
                dsimp only
                rw [d1 x y (fun i hi => hxy i (Finset.mem_union_left T2 hi)),
                    d2 x y (fun i hi => hxy i (Finset.mem_union_right T1 hi))],
              fun x y hxy hx => by
                simp only [Bool.and_eq_true] at hx ⊢
                exact ⟨m1 x y (fun i hi => hxy i (Finset.mem_union_left T2 hi)) hx.1,
                       m2 x y (fun i hi => hxy i (Finset.mem_union_right T1 hi)) hx.2⟩,
              ⟨by simp [zo1.1], by
                rw [Bool.and_eq_true, hu_chi_inter, hv_chi_inter]
                have h1 : (T1 ∪ T2) ∩ T1 = T1 := by ext k; simp
                have h2 : (T1 ∪ T2) ∩ T2 = T2 := by ext k; simp
                rw [h1, h2]; exact ⟨zo1.2, zo2.2⟩⟩, ?_, ?_⟩
      · intro a b ha hb
        obtain ⟨ha1, ha2⟩ := hmin_and a ha
        rcases hmax_and b hb with ⟨hb1, hmb1⟩ | ⟨hb2, hmb2⟩
        · have heq : a ∩ b = (a ∩ T1) ∩ b := by
            ext k; simp only [Finset.mem_inter]
            exact ⟨fun ⟨hka, hkb⟩ => ⟨⟨hka, hb1 hkb⟩, hkb⟩, fun ⟨⟨hka, _⟩, hkb⟩ => ⟨hka, hkb⟩⟩
          rw [heq]; exact int1 _ _ ha1 hmb1
        · have heq : a ∩ b = (a ∩ T2) ∩ b := by
            ext k; simp only [Finset.mem_inter]
            exact ⟨fun ⟨hka, hkb⟩ => ⟨⟨hka, hb2 hkb⟩, hkb⟩, fun ⟨⟨hka, _⟩, hkb⟩ => ⟨hka, hkb⟩⟩
          rw [heq]; exact int2 _ _ ha2 hmb2
      · intro j hj
        obtain ⟨j1, hj1⟩ := hT1_ne T1 zo1.1 zo1.2
        obtain ⟨j2, hj2⟩ := hT2_ne T2 zo2.1 zo2.2
        obtain ⟨a1_any, _, ha1_any, _, _⟩ := r1 j1 hj1
        obtain ⟨a2_any, _, ha2_any, _, _⟩ := r2 j2 hj2
        have mkMin : ∀ a1 a2, isMin T1 u a1 → isMin T2 v a2 →
            isMin (T1 ∪ T2) (fun x => u x && v x) (a1 ∪ a2) := by
          intro a1 a2 h1 h2
          have h1i : (a1 ∪ a2) ∩ T1 = a1 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hk1⟩ => h.elim id (fun hk2 => absurd hk1 (Finset.disjoint_right.mp hd (h2.1 hk2))),
                   fun hk => ⟨Or.inl hk, h1.1 hk⟩⟩
          have h2i : (a1 ∪ a2) ∩ T2 = a2 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hk2⟩ => h.elim (fun hk1 => absurd hk2 (Finset.disjoint_left.mp hd (h1.1 hk1))) id,
                   fun hk => ⟨Or.inr hk, h2.1 hk⟩⟩
          refine ⟨Finset.union_subset_union h1.1 h2.1, ?_, fun i hi => ?_⟩
          · rw [Bool.and_eq_true, hu_chi_inter, hv_chi_inter, h1i, h2i]; exact ⟨h1.2.1, h2.2.1⟩
          · rcases Finset.mem_union.mp hi with hi1 | hi2
            · have hi2n : i ∉ a2 := fun h => Finset.disjoint_left.mp hd (h1.1 hi1) (h2.1 h)
              have heq1 : ((a1 ∪ a2).erase i) ∩ T1 = a1.erase i := by
                ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
                constructor
                · rintro ⟨⟨hne, hk | hk⟩, hk1⟩
                  · exact ⟨hne, hk⟩
                  · exact absurd hk1 (Finset.disjoint_right.mp hd (h2.1 hk))
                · rintro ⟨hne, hk⟩; exact ⟨⟨hne, Or.inl hk⟩, h1.1 hk⟩
              rw [Bool.and_eq_false_iff]; left; rw [hu_chi_inter, heq1]; exact h1.2.2 i hi1
            · have heq2 : ((a1 ∪ a2).erase i) ∩ T2 = a2.erase i := by
                ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
                constructor
                · rintro ⟨⟨hne, hk | hk⟩, hk2⟩
                  · exact absurd hk2 (Finset.disjoint_left.mp hd (h1.1 hk))
                  · exact ⟨hne, hk⟩
                · rintro ⟨hne, hk⟩; exact ⟨⟨hne, Or.inr hk⟩, h2.1 hk⟩
              rw [Bool.and_eq_false_iff]; right; rw [hv_chi_inter, heq2]; exact h2.2.2 i hi2
        rcases Finset.mem_union.mp hj with hj1' | hj2'
        · obtain ⟨a1, b1, ha1, hb1, hjab⟩ := r1 j hj1'
          refine ⟨a1 ∪ a2_any, b1, mkMin a1 a2_any ha1 ha2_any, ?_, ?_⟩
          · refine ⟨hb1.1.trans Finset.subset_union_left, ?_, fun i hi => ?_⟩
            · rw [Bool.and_eq_false_iff]; left
              rw [hu_sdiff, Finset.inter_eq_left.mpr hb1.1]; exact hb1.2.1
            · rw [Bool.and_eq_true, hu_sdiff, hv_sdiff,
                  Finset.inter_eq_left.mpr ((Finset.erase_subset i b1).trans hb1.1)]
              have hbe2 : (b1.erase i) ∩ T2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left ((Finset.erase_subset i b1).trans hb1.1) hd)
              rw [hbe2, Finset.sdiff_empty]
              exact ⟨hb1.2.2 i hi, zo2.2⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hjab).1,
                                        (Finset.mem_inter.mp hjab).2⟩
        · obtain ⟨a2, b2, ha2, hb2, hjab⟩ := r2 j hj2'
          refine ⟨a1_any ∪ a2, b2, mkMin a1_any a2 ha1_any ha2, ?_, ?_⟩
          · refine ⟨hb2.1.trans Finset.subset_union_right, ?_, fun i hi => ?_⟩
            · rw [Bool.and_eq_false_iff]; right
              rw [hv_sdiff, Finset.inter_eq_left.mpr hb2.1]; exact hb2.2.1
            · rw [Bool.and_eq_true, hu_sdiff, hv_sdiff,
                  Finset.inter_eq_left.mpr ((Finset.erase_subset i b2).trans hb2.1)]
              have hbe1 : (b2.erase i) ∩ T1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left ((Finset.erase_subset i b2).trans hb2.1) hd.symm)
              rw [hbe1, Finset.sdiff_empty]
              exact ⟨zo1.2, hb2.2.2 i hi⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hjab).1,
                                        (Finset.mem_inter.mp hjab).2⟩
    · intro T hT
      obtain ⟨T1, T2, hd, rfl, d1, m1, zo1, int1, r1, d2, m2, zo2, int2, r2⟩ := hcomm_setup T hT
      have hu_chi_inter : ∀ a : Finset (Fin m), u (chi a) = u (chi (a ∩ T1)) := fun a =>
        d1 _ _ (fun i hi => by simp [chi, hi])
      have hv_chi_inter : ∀ a : Finset (Fin m), v (chi a) = v (chi (a ∩ T2)) := fun a =>
        d2 _ _ (fun i hi => by simp [chi, hi])
      have hu_sdiff : ∀ b : Finset (Fin m), u (chi ((T1 ∪ T2) \ b)) = u (chi (T1 \ (b ∩ T1))) := fun b =>
        d1 _ _ (fun i hi => by simp [chi, hi])
      have hv_sdiff : ∀ b : Finset (Fin m), v (chi ((T1 ∪ T2) \ b)) = v (chi (T2 \ (b ∩ T2))) := fun b =>
        d2 _ _ (fun i hi => by simp [chi, hi])
      have hmax_or : ∀ b, isMax (T1 ∪ T2) (fun x => u x || v x) b →
          isMax T1 u (b ∩ T1) ∧ isMax T2 v (b ∩ T2) := by
        intro b ⟨hsub, hf_b, her⟩
        simp only [Bool.or_eq_false_iff] at hf_b
        rw [hu_sdiff] at hf_b
        rw [hv_sdiff] at hf_b
        refine ⟨⟨Finset.inter_subset_right, hf_b.1, fun i hi => ?_⟩,
                ⟨Finset.inter_subset_right, hf_b.2, fun i hi => ?_⟩⟩
        · have hib : i ∈ b := (Finset.mem_inter.mp hi).1
          have hi1 : i ∈ T1 := (Finset.mem_inter.mp hi).2
          have hi2 : i ∉ T2 := Finset.disjoint_left.mp hd hi1
          have h1 := her i hib
          have heq1 : (b.erase i) ∩ T1 = (b ∩ T1).erase i := by ext k; simp
          have heq2 : (b.erase i) ∩ T2 = b ∩ T2 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hb⟩, hk⟩ => ⟨hb, hk⟩, fun ⟨hb, hk⟩ => ⟨⟨fun hki => hi2 (hki ▸ hk), hb⟩, hk⟩⟩
          dsimp only at h1
          rw [hu_sdiff, hv_sdiff, heq1, heq2, hf_b.2, Bool.or_false] at h1
          exact h1
        · have hib : i ∈ b := (Finset.mem_inter.mp hi).1
          have hi2 : i ∈ T2 := (Finset.mem_inter.mp hi).2
          have hi1 : i ∉ T1 := Finset.disjoint_right.mp hd hi2
          have h1 := her i hib
          have heq2 : (b.erase i) ∩ T2 = (b ∩ T2).erase i := by ext k; simp
          have heq1 : (b.erase i) ∩ T1 = b ∩ T1 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hb⟩, hk⟩ => ⟨hb, hk⟩, fun ⟨hb, hk⟩ => ⟨⟨fun hki => hi1 (hki ▸ hk), hb⟩, hk⟩⟩
          dsimp only at h1
          rw [hu_sdiff, hv_sdiff, heq1, heq2, hf_b.1, Bool.false_or] at h1
          exact h1
      have hmin_or : ∀ a, isMin (T1 ∪ T2) (fun x => u x || v x) a →
          (a ⊆ T1 ∧ isMin T1 u a) ∨ (a ⊆ T2 ∧ isMin T2 v a) := by
        intro a ⟨hsub, ht_a, her⟩
        simp only [Bool.or_eq_true] at ht_a
        rcases ht_a with hu1 | hv1
        · left
          rw [hu_chi_inter] at hu1
          have ha1 : a ⊆ T1 := by
            intro i hia
            by_contra hi1
            have hi2 : i ∈ T2 := (Finset.mem_union.mp (hsub hia)).resolve_left hi1
            have h0 := her i hia
            have heq : (a.erase i) ∩ T1 = a ∩ T1 := by
              ext k; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, ha⟩, hk⟩ => ⟨ha, hk⟩, fun ⟨ha, hk⟩ => ⟨⟨fun hki => hi1 (hki ▸ hk), ha⟩, hk⟩⟩
            rw [Bool.or_eq_false_iff, hu_chi_inter, heq, hu1] at h0
            exact Bool.noConfusion h0.1
          have hai : a ∩ T1 = a := Finset.inter_eq_left.mpr ha1
          rw [hai] at hu1
          refine ⟨ha1, ha1, hu1, fun i hi => ?_⟩
          have h0 := her i hi
          rw [Bool.or_eq_false_iff, hu_chi_inter, Finset.inter_eq_left.mpr ((Finset.erase_subset i a).trans ha1)] at h0
          exact h0.1
        · right
          rw [hv_chi_inter] at hv1
          have ha2 : a ⊆ T2 := by
            intro i hia
            by_contra hi2
            have hi1 : i ∈ T1 := (Finset.mem_union.mp (hsub hia)).resolve_right hi2
            have h0 := her i hia
            have heq : (a.erase i) ∩ T2 = a ∩ T2 := by
              ext k; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, ha⟩, hk⟩ => ⟨ha, hk⟩, fun ⟨ha, hk⟩ => ⟨⟨fun hki => hi2 (hki ▸ hk), ha⟩, hk⟩⟩
            rw [Bool.or_eq_false_iff, hv_chi_inter, heq, hv1] at h0
            exact Bool.noConfusion h0.2
          have hai : a ∩ T2 = a := Finset.inter_eq_left.mpr ha2
          rw [hai] at hv1
          refine ⟨ha2, ha2, hv1, fun i hi => ?_⟩
          have h0 := her i hi
          rw [Bool.or_eq_false_iff, hv_chi_inter, Finset.inter_eq_left.mpr ((Finset.erase_subset i a).trans ha2)] at h0
          exact h0.2
      refine ⟨fun x y hxy => by
                dsimp only
                rw [d1 x y (fun i hi => hxy i (Finset.mem_union_left T2 hi)),
                    d2 x y (fun i hi => hxy i (Finset.mem_union_right T1 hi))],
              fun x y hxy hx => by
                simp only [Bool.or_eq_true] at hx ⊢
                exact hx.elim (fun h1 => Or.inl (m1 x y (fun i hi => hxy i (Finset.mem_union_left T2 hi)) h1))
                              (fun h2 => Or.inr (m2 x y (fun i hi => hxy i (Finset.mem_union_right T1 hi)) h2)),
              ⟨by simp [zo1.1, zo2.1], by
                rw [Bool.or_eq_true]; left; rw [hu_chi_inter]
                have h1 : (T1 ∪ T2) ∩ T1 = T1 := by ext k; simp
                rw [h1]; exact zo1.2⟩, ?_, ?_⟩
      · intro a b ha hb
        obtain ⟨hb1, hb2⟩ := hmax_or b hb
        rcases hmin_or a ha with ⟨ha1, hma1⟩ | ⟨ha2, hma2⟩
        · have heq : a ∩ b = a ∩ (b ∩ T1) := by
            ext k; simp only [Finset.mem_inter]
            exact ⟨fun ⟨hka, hkb⟩ => ⟨hka, hkb, ha1 hka⟩, fun ⟨hka, hkb, _⟩ => ⟨hka, hkb⟩⟩
          rw [heq]; exact int1 _ _ hma1 hb1
        · have heq : a ∩ b = a ∩ (b ∩ T2) := by
            ext k; simp only [Finset.mem_inter]
            exact ⟨fun ⟨hka, hkb⟩ => ⟨hka, hkb, ha2 hka⟩, fun ⟨hka, hkb, _⟩ => ⟨hka, hkb⟩⟩
          rw [heq]; exact int2 _ _ hma2 hb2
      · intro j hj
        obtain ⟨j1, hj1⟩ := hT1_ne T1 zo1.1 zo1.2
        obtain ⟨j2, hj2⟩ := hT2_ne T2 zo2.1 zo2.2
        obtain ⟨_, b1_any, _, hb1_any, _⟩ := r1 j1 hj1
        obtain ⟨_, b2_any, _, hb2_any, _⟩ := r2 j2 hj2
        have mkMax : ∀ b1 b2, isMax T1 u b1 → isMax T2 v b2 →
            isMax (T1 ∪ T2) (fun x => u x || v x) (b1 ∪ b2) := by
          intro b1 b2 h1 h2
          have h1i : (b1 ∪ b2) ∩ T1 = b1 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hk1⟩ => h.elim id (fun hk2 => absurd hk1 (Finset.disjoint_right.mp hd (h2.1 hk2))),
                   fun hk => ⟨Or.inl hk, h1.1 hk⟩⟩
          have h2i : (b1 ∪ b2) ∩ T2 = b2 := by
            ext k; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hk2⟩ => h.elim (fun hk1 => absurd hk2 (Finset.disjoint_left.mp hd (h1.1 hk1))) id,
                   fun hk => ⟨Or.inr hk, h2.1 hk⟩⟩
          refine ⟨Finset.union_subset_union h1.1 h2.1, ?_, fun i hi => ?_⟩
          · rw [Bool.or_eq_false_iff, hu_sdiff, hv_sdiff, h1i, h2i]; exact ⟨h1.2.1, h2.2.1⟩
          · rcases Finset.mem_union.mp hi with hi1 | hi2
            · have heq1 : ((b1 ∪ b2).erase i) ∩ T1 = b1.erase i := by
                ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
                constructor
                · rintro ⟨⟨hne, hk | hk⟩, hk1⟩
                  · exact ⟨hne, hk⟩
                  · exact absurd hk1 (Finset.disjoint_right.mp hd (h2.1 hk))
                · rintro ⟨hne, hk⟩; exact ⟨⟨hne, Or.inl hk⟩, h1.1 hk⟩
              rw [Bool.or_eq_true]; left; rw [hu_sdiff, heq1]; exact h1.2.2 i hi1
            · have heq2 : ((b1 ∪ b2).erase i) ∩ T2 = b2.erase i := by
                ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
                constructor
                · rintro ⟨⟨hne, hk | hk⟩, hk2⟩
                  · exact absurd hk2 (Finset.disjoint_left.mp hd (h1.1 hk))
                  · exact ⟨hne, hk⟩
                · rintro ⟨hne, hk⟩; exact ⟨⟨hne, Or.inr hk⟩, h2.1 hk⟩
              rw [Bool.or_eq_true]; right; rw [hv_sdiff, heq2]; exact h2.2.2 i hi2
        rcases Finset.mem_union.mp hj with hj1' | hj2'
        · obtain ⟨a1, b1, ha1, hb1, hjab⟩ := r1 j hj1'
          refine ⟨a1, b1 ∪ b2_any, ?_, mkMax b1 b2_any hb1 hb2_any, ?_⟩
          · refine ⟨ha1.1.trans Finset.subset_union_left, ?_, fun i hi => ?_⟩
            · rw [Bool.or_eq_true]; left
              rw [hu_chi_inter, Finset.inter_eq_left.mpr ha1.1]; exact ha1.2.1
            · rw [Bool.or_eq_false_iff, hu_chi_inter, hv_chi_inter,
                  Finset.inter_eq_left.mpr ((Finset.erase_subset i a1).trans ha1.1)]
              have hae2 : (a1.erase i) ∩ T2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left ((Finset.erase_subset i a1).trans ha1.1) hd)
              rw [hae2]
              exact ⟨ha1.2.2 i hi, zo2.1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hjab).1,
                                        Finset.mem_union_left _ (Finset.mem_inter.mp hjab).2⟩
        · obtain ⟨a2, b2, ha2, hb2, hjab⟩ := r2 j hj2'
          refine ⟨a2, b1_any ∪ b2, ?_, mkMax b1_any b2 hb1_any hb2, ?_⟩
          · refine ⟨ha2.1.trans Finset.subset_union_right, ?_, fun i hi => ?_⟩
            · rw [Bool.or_eq_true]; right
              rw [hv_chi_inter, Finset.inter_eq_left.mpr ha2.1]; exact ha2.2.1
            · rw [Bool.or_eq_false_iff, hu_chi_inter, hv_chi_inter,
                  Finset.inter_eq_left.mpr ((Finset.erase_subset i a2).trans ha2.1)]
              have hae1 : (a2.erase i) ∩ T1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left ((Finset.erase_subset i a2).trans ha2.1) hd.symm)
              rw [hae1]
              exact ⟨zo1.1, ha2.2.2 i hi⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hjab).1,
                                        Finset.mem_union_right _ (Finset.mem_inter.mp hjab).2⟩

private lemma exists_isMin {m : ℕ} {T : Finset (Fin m)} {g : W m → Bool} :
    ∀ {k : ℕ} {a : Finset (Fin m)}, a.card ≤ k → a ⊆ T → g (chi a) = true →
      ∃ a', a' ⊆ a ∧ isMin T g a'
  | 0, a, hk, hsub, ht => by
    have ha0 : a = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    exact ⟨a, Finset.Subset.refl _, hsub, ht, fun i hi => by rw [ha0] at hi; exact absurd hi (Finset.notMem_empty i)⟩
  | k + 1, a, hk, hsub, ht => by
    by_cases hmin : ∀ i ∈ a, g (chi (a.erase i)) = false
    · exact ⟨a, Finset.Subset.refl _, hsub, ht, hmin⟩
    · push_neg at hmin
      obtain ⟨i, hi, hne⟩ := hmin
      have ht' : g (chi (a.erase i)) = true := Bool.eq_true_of_not_eq_false hne
      have hcard : (a.erase i).card ≤ k := by
        have := Finset.card_erase_lt_of_mem hi; omega
      obtain ⟨a', ha'sub, ha'min⟩ := exists_isMin hcard ((Finset.erase_subset i a).trans hsub) ht'
      exact ⟨a', ha'sub.trans (Finset.erase_subset i a), ha'min⟩

private lemma exists_isMax {m : ℕ} {T : Finset (Fin m)} {g : W m → Bool} :
    ∀ {k : ℕ} {b : Finset (Fin m)}, b.card ≤ k → b ⊆ T → g (chi (T \ b)) = false →
      ∃ b', b' ⊆ b ∧ isMax T g b'
  | 0, b, hk, hsub, hf => by
    have hb0 : b = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    exact ⟨b, Finset.Subset.refl _, hsub, hf, fun i hi => by rw [hb0] at hi; exact absurd hi (Finset.notMem_empty i)⟩
  | k + 1, b, hk, hsub, hf => by
    by_cases hmax : ∀ i ∈ b, g (chi (T \ (b.erase i))) = true
    · exact ⟨b, Finset.Subset.refl _, hsub, hf, hmax⟩
    · push_neg at hmax
      obtain ⟨i, hi, hne⟩ := hmax
      have hf' : g (chi (T \ (b.erase i))) = false := Bool.eq_false_of_not_eq_true hne
      have hcard : (b.erase i).card ≤ k := by
        have := Finset.card_erase_lt_of_mem hi; omega
      obtain ⟨b', hb'sub, hb'max⟩ := exists_isMax hcard ((Finset.erase_subset i b).trans hsub) hf'
      exact ⟨b', hb'sub.trans (Finset.erase_subset i b), hb'max⟩

private def castAdd2 {n : ℕ} (i : Fin n) : Fin (n + 2) := ⟨i.val, by omega⟩

private def castU {n : ℕ} (c : Fin 2) : Fin (n + 2) := ⟨n + c.val, by omega⟩

private def liftX {n : ℕ} (x : W n) (v : Bool) : W (n + 2) :=
  fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else v

private def embedRU {n : ℕ} (R : Finset (Fin n)) (U : Finset (Fin 2)) : Finset (Fin (n + 2)) :=
  R.image castAdd2 ∪ U.image castU

private lemma castAdd2_inj {n : ℕ} : Function.Injective (@castAdd2 n) := by
  intro a b h
  exact Fin.ext (by simpa [castAdd2] using congrArg Fin.val h)

private lemma castU_inj {n : ℕ} : Function.Injective (@castU n) := by
  intro a b h
  have hv : n + a.val = n + b.val := by simpa [castU] using congrArg Fin.val h
  exact Fin.ext (by omega)

private lemma disjoint_embed {n : ℕ} (R : Finset (Fin n)) (U : Finset (Fin 2)) :
    Disjoint (R.image castAdd2) (U.image castU) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk1
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hk2
  have hv := congrArg Fin.val hc
  simp only [castAdd2, castU] at hv
  omega

private lemma leavesFn_embed_disj {n : ℕ} {R1 R2 : Finset (Fin n)} {U1 U2 : Finset (Fin 2)}
    (hdR : Disjoint R1 R2) (hdU : Disjoint U1 U2) :
    Disjoint (embedRU R1 U1) (embedRU R2 U2) := by
  unfold embedRU
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨Finset.disjoint_left.mpr (fun k h1 h2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_left.mp hdR ha (castAdd2_inj hab ▸ hb)), disjoint_embed R1 U2⟩,
          ⟨(disjoint_embed R2 U1).symm, Finset.disjoint_left.mpr (fun k h1 h2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_left.mp hdU ha (castU_inj hab ▸ hb))⟩⟩

private lemma multiset_split_leaves_rep {n : ℕ} {h : W n → Bool}
    {R : Finset (Fin n)} (hnh : ∀ i ∈ R, (fun x : W n => x i) ≠ h)
    {k : ℕ} {s1 s2 : Multiset (W n → Bool)}
    (heq : leavesFn R + Multiset.replicate k h = s1 + s2) :
    ∃ (R1 R2 : Finset (Fin n)) (k1 k2 : ℕ),
      Disjoint R1 R2 ∧ R = R1 ∪ R2 ∧ k = k1 + k2 ∧
      s1 = leavesFn R1 + Multiset.replicate k1 h ∧
      s2 = leavesFn R2 + Multiset.replicate k2 h := by
  classical
  let R1 := R.filter (fun i => (fun x : W n => x i) ∈ s1)
  let R2 := R \ R1
  let k1 := s1.count h
  let k2 := s2.count h
  have hcount_l : ∀ g : W n → Bool, (leavesFn R).count g = if ∃ i ∈ R, (fun x : W n => x i) = g then 1 else 0 := by
    intro g
    have hnd := leavesFn_nodup R
    by_cases hm : g ∈ leavesFn R
    · have h1 := Multiset.count_pos.mpr hm
      have h2 := Multiset.nodup_iff_count_le_one.mp hnd g
      rw [mem_leavesFn] at hm
      simp [hm]; omega
    · have h0 := Multiset.count_eq_zero.mpr hm
      rw [mem_leavesFn] at hm
      simp [hm, h0]
  have hch_l : (leavesFn R).count h = 0 := by
    rw [Multiset.count_eq_zero, mem_leavesFn]
    rintro ⟨i, hi, hig⟩; exact hnh i hi hig
  have hk : k = k1 + k2 := by
    have := congrArg (Multiset.count h) heq
    simp only [Multiset.count_add, hch_l, zero_add, Multiset.count_replicate_self] at this
    exact this
  have hci : ∀ i ∈ R, (s1 + s2).count (fun x : W n => x i) = 1 := by
    intro i hi
    have := congrArg (Multiset.count (fun x : W n => x i)) heq
    rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm (hnh i hi)), add_zero] at this
    rw [← this, hcount_l, if_pos ⟨i, hi, rfl⟩]
  have hdisj : Disjoint R1 R2 := Finset.disjoint_sdiff
  have hun : R = R1 ∪ R2 := by
    ext i; simp only [R1, R2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hcl : ∀ (A : Finset (Fin n)) (g : W n → Bool),
      (leavesFn A).count g = if ∃ i ∈ A, (fun x : W n => x i) = g then 1 else 0 := by
    intro A g
    have hnd := leavesFn_nodup A
    by_cases hm : g ∈ leavesFn A
    · have h1 := Multiset.count_pos.mpr hm
      have h2 := Multiset.nodup_iff_count_le_one.mp hnd g
      rw [mem_leavesFn] at hm
      simp [hm]; omega
    · have h0 := Multiset.count_eq_zero.mpr hm
      rw [mem_leavesFn] at hm
      simp [hm, h0]
  have hs1 : s1 = leavesFn R1 + Multiset.replicate k1 h := by
    ext g
    rw [Multiset.count_add, hcl, Multiset.count_replicate]
    by_cases hgh : g = h
    · subst g
      have : ¬ ∃ i ∈ R1, (fun x : W n => x i) = h := by
        rintro ⟨i, hi, hig⟩; exact hnh i (Finset.mem_filter.mp hi).1 hig
      simp [this, k1]
    · rw [if_neg (Ne.symm hgh), add_zero]
      by_cases hex : ∃ i ∈ R, (fun x : W n => x i) = g
      · obtain ⟨i, hiR, rfl⟩ := hex
        have htot := hci i hiR
        rw [Multiset.count_add] at htot
        by_cases hm1 : (fun x : W n => x i) ∈ s1
        · have hpos := Multiset.count_pos.mpr hm1
          have hex1 : ∃ j ∈ R1, (fun x : W n => x j) = (fun x : W n => x i) :=
            ⟨i, Finset.mem_filter.mpr ⟨hiR, hm1⟩, rfl⟩
          rw [if_pos hex1]; omega
        · have h0 := Multiset.count_eq_zero.mpr hm1
          have hnex1 : ¬ ∃ j ∈ R1, (fun x : W n => x j) = (fun x : W n => x i) := by
            rintro ⟨j, hj, hji⟩; have := varFn_inj_cert hji; subst j; exact hm1 (Finset.mem_filter.mp hj).2
          rw [if_neg hnex1, h0]
      · have htot := congrArg (Multiset.count g) heq
        rw [Multiset.count_add, Multiset.count_add, hcount_l, if_neg hex,
            Multiset.count_replicate, if_neg (Ne.symm hgh)] at htot
        have hnex1 : ¬ ∃ j ∈ R1, (fun x : W n => x j) = g := by
          rintro ⟨j, hj, hjg⟩; exact hex ⟨j, (Finset.mem_filter.mp hj).1, hjg⟩
        rw [if_neg hnex1]; omega
  have hs2 : s2 = leavesFn R2 + Multiset.replicate k2 h := by
    have hsum : leavesFn R1 + Multiset.replicate k1 h + (leavesFn R2 + Multiset.replicate k2 h) =
        leavesFn R1 + Multiset.replicate k1 h + s2 := by
      have : leavesFn R1 + leavesFn R2 = leavesFn R := by rw [← leavesFn_union hdisj, ← hun]
      have : Multiset.replicate k1 h + Multiset.replicate k2 h = Multiset.replicate k h := by
        rw [← Multiset.replicate_add, ← hk]
      calc leavesFn R1 + Multiset.replicate k1 h + (leavesFn R2 + Multiset.replicate k2 h)
          = (leavesFn R1 + leavesFn R2) + (Multiset.replicate k1 h + Multiset.replicate k2 h) := by
              ac_rfl
        _ = leavesFn R + Multiset.replicate k h := by rw [‹leavesFn R1 + leavesFn R2 = leavesFn R›, ‹Multiset.replicate k1 h + Multiset.replicate k2 h = Multiset.replicate k h›]
        _ = s1 + s2 := heq
        _ = leavesFn R1 + Multiset.replicate k1 h + s2 := by rw [hs1]
    exact (add_left_cancel hsum).symm
  exact ⟨R1, R2, k1, k2, hdisj, hun, hk, hs1, hs2⟩

private lemma finset_split_card {α : Type*} [DecidableEq α] {U : Finset α} {k1 k2 : ℕ}
    (hk : U.card = k1 + k2) :
    ∃ U1 U2 : Finset α, Disjoint U1 U2 ∧ U = U1 ∪ U2 ∧ U1.card = k1 ∧ U2.card = k2 := by
  obtain ⟨U1, hU1sub, hU1card⟩ := Finset.exists_subset_card_eq (by omega : k1 ≤ U.card)
  refine ⟨U1, U \ U1, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset hU1sub).symm, hU1card, ?_⟩
  have hc := Finset.card_sdiff_add_card_eq_card hU1sub; omega

private lemma treeP_lift {n : ℕ} {h : W n → Bool} {s : Multiset (W n → Bool)} {g : W n → Bool}
    (ht : treeP s g) :
    ∀ (R : Finset (Fin n)) (U : Finset (Fin 2)),
      (∀ i ∈ R, (fun x : W n => x i) ≠ h) →
      s = leavesFn R + Multiset.replicate U.card h →
      ∃ G : W (n + 2) → Bool, treeP (leavesFn (embedRU R U)) G ∧
        ∀ x : W n, g x = G (liftX x (h x)) := by
  apply ht (fun s' g' => ∀ (R : Finset (Fin n)) (U : Finset (Fin 2)),
      (∀ i ∈ R, (fun x : W n => x i) ≠ h) →
      s' = leavesFn R + Multiset.replicate U.card h →
      ∃ G : W (n + 2) → Bool, treeP (leavesFn (embedRU R U)) G ∧
        ∀ x : W n, g' x = G (liftX x (h x)))
  · intro g0 R U hnh heq
    have hcard := congrArg Multiset.card heq
    simp only [Multiset.card_singleton, Multiset.card_add, leavesFn, Multiset.card_map,
               Finset.card_val, Multiset.card_replicate] at hcard
    by_cases hU0 : U.card = 0
    · have hUemp : U = ∅ := Finset.card_eq_zero.mp hU0
      subst hUemp
      simp only [Finset.card_empty, Multiset.replicate_zero, add_zero] at heq
      obtain ⟨i, rfl, rfl⟩ := leavesFn_singleton_iff heq.symm
      refine ⟨fun y => y (castAdd2 i), ?_, fun x => ?_⟩
      · have hemb : embedRU {i} ∅ = {castAdd2 i} := by simp [embedRU]
        rw [hemb]; unfold leavesFn; simp only [Finset.singleton_val, Multiset.map_singleton]
        exact fun M hL _ => hL _
      · simp [liftX, castAdd2]
    · have hR0 : R.card = 0 := by omega
      have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
      have hU1 : U.card = 1 := by omega
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hU1
      subst hRemp
      simp only [leavesFn, Finset.empty_val, Multiset.map_zero, zero_add,
                 Finset.card_singleton, Multiset.replicate_one] at heq
      have hg0h : g0 = h := Multiset.singleton_inj.mp heq
      subst hg0h
      refine ⟨fun y => y (castU c), ?_, fun x => ?_⟩
      · have hemb : embedRU (∅ : Finset (Fin n)) {c} = {castU c} := by simp [embedRU]
        rw [hemb]; unfold leavesFn; simp only [Finset.singleton_val, Multiset.map_singleton]
        exact fun M hL _ => hL _
      · have hnot : ¬ (n + c.val < n) := by omega
        simp [liftX, castU, hnot]
  · intro s1 s2 u v ih1 ih2
    have hstep : ∀ (op : Bool → Bool → Bool)
        (hop : ∀ {M : Multiset (W (n + 2) → Bool) → (W (n + 2) → Bool) → Prop},
          (∀ a b x y, M a x → M b y → M (a + b) (fun w => x w && y w) ∧ M (a + b) (fun w => x w || y w)) →
          ∀ a b x y, M a x → M b y → M (a + b) (fun w => op (x w) (y w))),
        ∀ (R : Finset (Fin n)) (U : Finset (Fin 2)),
          (∀ i ∈ R, (fun x : W n => x i) ≠ h) →
          s1 + s2 = leavesFn R + Multiset.replicate U.card h →
          ∃ G : W (n + 2) → Bool, treeP (leavesFn (embedRU R U)) G ∧
            ∀ x : W n, op (u x) (v x) = G (liftX x (h x)) := by
      intro op hop R U hnh heq
      obtain ⟨R1, R2, k1, k2, hdR, hunR, hk, hs1, hs2⟩ := multiset_split_leaves_rep hnh heq.symm
      obtain ⟨U1, U2, hdU, hunU, hk1, hk2⟩ := finset_split_card hk
      obtain ⟨G1, hG1, hev1⟩ := ih1 R1 U1 (fun i hi => hnh i (hunR ▸ Finset.mem_union_left R2 hi)) (hk1 ▸ hs1)
      obtain ⟨G2, hG2, hev2⟩ := ih2 R2 U2 (fun i hi => hnh i (hunR ▸ Finset.mem_union_right R1 hi)) (hk2 ▸ hs2)
      have hunE : embedRU R U = embedRU R1 U1 ∪ embedRU R2 U2 := by
        rw [hunR, hunU]; unfold embedRU; rw [Finset.image_union, Finset.image_union]
        simp only [Finset.union_assoc, Finset.union_left_comm]
      have hdE := leavesFn_embed_disj hdR hdU
      refine ⟨fun y => op (G1 y) (G2 y), ?_, fun x => by rw [hev1 x, hev2 x]⟩
      rw [hunE, leavesFn_union hdE]
      exact fun M hL hS => hop hS _ _ _ _ (hG1 M hL hS) (hG2 M hL hS)
    exact ⟨hstep (· && ·) (fun hS a b x y ha hb => (hS a b x y ha hb).1),
           hstep (· || ·) (fun hS a b x y ha hb => (hS a b x y ha hb).2)⟩

private lemma cert_from_char {n : ℕ} (f : Finset (Fin n) → Bool)
    (hchar : let fW : W n → Bool := fun x => f (Finset.univ.filter (fun i => x i))
      treeP (leavesFn Finset.univ) fW ∨
      ∃ (S : Finset (Fin n)) (h : W n → Bool),
        treeP (leavesFn S) h ∧ treeP (leavesFn (Finset.univ \ S) + {h, h}) fW) :
    let pos := fun a : Finset (Fin n) => f a = true ∧ ∀ i ∈ a, f (a.erase i) = false
    let zero := fun b : Finset (Fin n) =>
      f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true
    (∀ a b, pos a → zero b → (a ∩ b).card ≤ 2) ∧
    ∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ i j : Fin n, i ≠ j →
      ((∃ a b, pos a ∧ zero b ∧ i ∈ a ∩ b ∧ j ∈ a ∩ b) ↔
        ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B))) := by
  classical
  dsimp only
  let fW : W n → Bool := fun x => f (Finset.univ.filter (fun i => x i))
  have hfW_chi : ∀ a : Finset (Fin n), fW (chi a) = f a := fun a => by
    have : Finset.univ.filter (fun i : Fin n => chi a i = true) = a := by
      ext i; simp [chi]
    simpa [fW] using congrArg f this
  have hpos_iff : ∀ a : Finset (Fin n),
      (f a = true ∧ ∀ i ∈ a, f (a.erase i) = false) ↔ isMin Finset.univ fW a := fun a => by
    simp only [isMin, Finset.subset_univ, true_and, hfW_chi]
  have hzero_iff : ∀ b : Finset (Fin n),
      (f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true) ↔
        isMax Finset.univ fW b := fun b => by
    simp only [isMax, Finset.subset_univ, true_and, hfW_chi]
  rcases hchar with h1 | ⟨S, h, hSh, hRf⟩
  · obtain ⟨_, _, _, hint, _⟩ := treeP_props h1 Finset.univ rfl
    refine ⟨fun a b ha hb => by
              have hc := hint a b ((hpos_iff a).mp ha) ((hzero_iff b).mp hb)
              omega,
            ∅, ∅, Finset.disjoint_empty_left _, fun i j hij => ?_⟩
    simp only [Finset.notMem_empty, and_self, or_self, iff_false, not_exists, not_and]
    intro a b ha hb hi hj
    have hc := hint a b ((hpos_iff a).mp ha) ((hzero_iff b).mp hb)
    have h2 : 2 ≤ (a ∩ b).card := by
      have : ({i, j} : Finset (Fin n)) ⊆ a ∩ b := by
        intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hi
        · rw [Finset.mem_singleton.mp hk']; exact hj
      calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card this
    omega
  · let R : Finset (Fin n) := Finset.univ \ S
    obtain ⟨hd_h, hm_h, hzo_h, hint_h, hreal_h⟩ := treeP_props hSh S rfl
    have hnh : ∀ i ∈ R, (fun x : W n => x i) ≠ h := by
      intro i hi heq
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have h01 := hd_h (fun _ => false) (Function.update (fun _ => false) i true)
        (fun j hj => (Function.update_of_ne (fun hji : j = i => hiS (hji ▸ hj)) true (fun _ : Fin n => false)).symm)
      rw [← heq] at h01
      simp only [Function.update_self] at h01
      exact Bool.noConfusion h01
    have hRf' : treeP (leavesFn R + Multiset.replicate (Finset.univ : Finset (Fin 2)).card h) fW := by
      have hrep : Multiset.replicate (Finset.univ : Finset (Fin 2)).card h = {h, h} := by
        change Multiset.replicate 2 h = {h, h}
        rfl
      rw [hrep]; exact hRf
    obtain ⟨G, hTG, hfG⟩ := treeP_lift hRf' R Finset.univ hnh rfl
    let T_G : Finset (Fin (n + 2)) := embedRU R Finset.univ
    obtain ⟨hd_G, hm_G, hzo_G, hint_G, _⟩ := treeP_props hTG T_G rfl
    have hG_lift_chi : ∀ (a : Finset (Fin n)) (v : Bool),
        G (liftX (chi a) v) =
          G (chi ((a ∩ R).image castAdd2 ∪ (if v then (Finset.univ : Finset (Fin 2)).image castU else ∅))) := by
      intro a v
      apply hd_G
      intro k hk
      rcases Finset.mem_union.mp hk with hkR | hkU
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hkR
        have hnotU : castAdd2 i ∉ (Finset.univ : Finset (Fin 2)).image castU :=
          Finset.disjoint_left.mp (disjoint_embed R Finset.univ) (Finset.mem_image_of_mem castAdd2 hiR)
        simp only [liftX, castAdd2, i.isLt, ↓reduceDIte, chi]
        have hiff : castAdd2 i ∈ (a ∩ R).image castAdd2 ∪
            (if v then (Finset.univ : Finset (Fin 2)).image castU else ∅) ↔ i ∈ a := by
          constructor
          · intro hm
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm1
              rw [← castAdd2_inj hji]; exact (Finset.mem_inter.mp hj).1
            · split_ifs at hm2
              · exact absurd hm2 hnotU
              · exact absurd hm2 (Finset.notMem_empty _)
          · intro hia
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem castAdd2 (Finset.mem_inter.mpr ⟨hia, hiR⟩))
        exact decide_eq_decide.mpr hiff.symm
      · obtain ⟨c, hcU, rfl⟩ := Finset.mem_image.mp hkU
        have hnotlt : ¬ (n + c.val < n) := by omega
        have hnotR : castU c ∉ (a ∩ R).image castAdd2 :=
          Finset.disjoint_right.mp (disjoint_embed (a ∩ R) Finset.univ) (Finset.mem_image_of_mem castU hcU)
        simp only [liftX, castU, hnotlt, ↓reduceDIte, chi]
        cases v
        · exact (decide_eq_false (fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact hnotR h1
            · exact Finset.notMem_empty _ h2)).symm
        · exact (decide_eq_true (Finset.mem_union_right _ (Finset.mem_image_of_mem castU hcU))).symm
    have hG_sdiff_chi : ∀ (b : Finset (Fin n)) (v : Bool),
        G (liftX (chi (Finset.univ \ b)) v) =
          G (chi (T_G \ ((b ∩ R).image castAdd2 ∪ (if v then ∅ else (Finset.univ : Finset (Fin 2)).image castU)))) := by
      intro b v
      apply hd_G
      intro k hk
      rcases Finset.mem_union.mp hk with hkR | hkU
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hkR
        have hnotU : castAdd2 i ∉ (Finset.univ : Finset (Fin 2)).image castU :=
          Finset.disjoint_left.mp (disjoint_embed R Finset.univ) (Finset.mem_image_of_mem castAdd2 hiR)
        simp only [liftX, castAdd2, i.isLt, ↓reduceDIte, chi, Finset.mem_sdiff, Finset.mem_univ, true_and]
        have hiff : castAdd2 i ∈ T_G ∧ castAdd2 i ∉ ((b ∩ R).image castAdd2 ∪
            (if v then ∅ else (Finset.univ : Finset (Fin 2)).image castU)) ↔ i ∉ b := by
          constructor
          · rintro ⟨_, hnot⟩ hib
            exact hnot (Finset.mem_union_left _ (Finset.mem_image_of_mem castAdd2 (Finset.mem_inter.mpr ⟨hib, hiR⟩)))
          · intro hnib
            refine ⟨hk, fun hm => ?_⟩
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm1
              exact hnib (castAdd2_inj hji ▸ (Finset.mem_inter.mp hj).1)
            · split_ifs at hm2
              · exact absurd hm2 (Finset.notMem_empty _)
              · exact absurd hm2 hnotU
        exact decide_eq_decide.mpr hiff.symm
      · obtain ⟨c, hcU, rfl⟩ := Finset.mem_image.mp hkU
        have hnotlt : ¬ (n + c.val < n) := by omega
        have hnotR : castU c ∉ (b ∩ R).image castAdd2 :=
          Finset.disjoint_right.mp (disjoint_embed (b ∩ R) Finset.univ) (Finset.mem_image_of_mem castU hcU)
        simp only [liftX, castU, hnotlt, ↓reduceDIte, chi, Finset.mem_sdiff]
        cases v
        · exact (decide_eq_false (fun h => h.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem castU hcU)))).symm
        · exact (decide_eq_true ⟨hk, fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact hnotR h1
            · exact Finset.notMem_empty _ h2⟩).symm
    have hh_inter : ∀ a : Finset (Fin n), h (chi a) = h (chi (a ∩ S)) := fun a =>
      hd_h _ _ (fun i hi => by simp [chi, hi])
    have hh_sdiff : ∀ b : Finset (Fin n), h (chi (Finset.univ \ b)) = h (chi (S \ (b ∩ S))) := fun b =>
      hd_h _ _ (fun i hi => by simp [chi, hi])
    have hpos_struct : ∀ a : Finset (Fin n),
        (f a = true ∧ ∀ i ∈ a, f (a.erase i) = false) →
        (∃ P, isMin T_G G P ∧ (a ∩ R).image castAdd2 ⊆ P) ∧
        ((a ∩ S = ∅) ∨ (isMin S h (a ∩ S) ∧ G (liftX (chi (a ∩ R)) false) = false ∧
          G (liftX (chi (a ∩ R)) true) = true ∧
          ∀ r ∈ a ∩ R, G (liftX (chi ((a ∩ R).erase r)) true) = false)) := by
      intro a ha
      have haW := (hpos_iff a).mp ha
      cases hha : h (chi a)
      · have haS0 : a ∩ S = ∅ := by
          by_contra hne
          obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hsa : s ∈ a := (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have h0 : fW (chi (a.erase s)) = false := haW.2.2 s hsa
          rw [hfG] at h0
          have h1 : G (liftX (chi a) false) = true := by
            have := haW.2.1; rw [hfG, hha] at this; exact this
          have hle : G (liftX (chi (a.erase s)) (h (chi (a.erase s)))) = true := by
            apply hm_G (liftX (chi a) false) _ _ h1
            intro k hk hk1
            rcases Finset.mem_union.mp hk with hkR | hkU
            · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hkR
              have his : i ≠ s := fun e => (Finset.mem_sdiff.mp hiR).2 (e ▸ hsS)
              simp only [liftX, castAdd2, i.isLt, ↓reduceDIte, chi, Finset.mem_erase] at hk1 ⊢
              exact decide_eq_true ⟨his, of_decide_eq_true hk1⟩
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hkU
              have hnotlt : ¬ (n + c.val < n) := by omega
              simp only [liftX, castU, hnotlt, ↓reduceDIte] at hk1
              exact Bool.noConfusion hk1
          rw [hle] at h0; exact Bool.noConfusion h0
        have hGa : G (chi ((a ∩ R).image castAdd2)) = true := by
          have := haW.2.1; rw [hfG, hha, hG_lift_chi] at this; simpa using this
        have hsubG : (a ∩ R).image castAdd2 ⊆ T_G :=
          Finset.Subset.trans (Finset.image_subset_image Finset.inter_subset_right) Finset.subset_union_left
        obtain ⟨P, hPsub, hPmin⟩ := exists_isMin le_rfl hsubG hGa
        have hPeq : (a ∩ R).image castAdd2 ⊆ P := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          by_contra hnr
          have hra : r ∈ a := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h0 : fW (chi (a.erase r)) = false := haW.2.2 r hra
          rw [hfG] at h0
          have hhr : h (chi (a.erase r)) = false := by
            rw [← hha]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          rw [hhr] at h0
          have ht : G (liftX (chi (a.erase r)) false) = true := by
            apply hm_G (chi P) _ _ hPmin.2.1
            intro x hx hxp
            have hxP : x ∈ P := of_decide_eq_true hxp
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hPsub hxP)
            have hjr : j ≠ r := fun e => hnr (e ▸ hxP)
            simp only [liftX, castAdd2, j.isLt, ↓reduceDIte, chi, Finset.mem_erase]
            exact decide_eq_true ⟨hjr, (Finset.mem_inter.mp hj).1⟩
          rw [ht] at h0; exact Bool.noConfusion h0
        exact ⟨⟨P, hPmin, hPeq⟩, Or.inl haS0⟩
      · have hGa : G (chi ((a ∩ R).image castAdd2 ∪ (Finset.univ : Finset (Fin 2)).image castU)) = true := by
          have := haW.2.1; rw [hfG, hha, hG_lift_chi] at this; simpa using this
        have hsubG : (a ∩ R).image castAdd2 ∪ (Finset.univ : Finset (Fin 2)).image castU ⊆ T_G :=
          Finset.union_subset_union (Finset.image_subset_image Finset.inter_subset_right) (Finset.Subset.refl _)
        obtain ⟨P, hPsub, hPmin⟩ := exists_isMin le_rfl hsubG hGa
        have hPeq : (a ∩ R).image castAdd2 ⊆ P := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          by_contra hnr
          have hra : r ∈ a := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h0 : fW (chi (a.erase r)) = false := haW.2.2 r hra
          rw [hfG] at h0
          have hhr : h (chi (a.erase r)) = true := by
            rw [← hha]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          rw [hhr] at h0
          have ht : G (liftX (chi (a.erase r)) true) = true := by
            apply hm_G (chi P) _ _ hPmin.2.1
            intro x hx hxp
            have hxP : x ∈ P := of_decide_eq_true hxp
            rcases Finset.mem_union.mp (hPsub hxP) with hx1 | hx2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
              have hjr : j ≠ r := fun e => hnr (e ▸ hxP)
              simp only [liftX, castAdd2, j.isLt, ↓reduceDIte, chi, Finset.mem_erase]
              exact decide_eq_true ⟨hjr, (Finset.mem_inter.mp hj).1⟩
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx2
              have hnotlt : ¬ (n + c.val < n) := by omega
              simp [liftX, castU, hnotlt]
          rw [ht] at h0; exact Bool.noConfusion h0
        have haSne : (a ∩ S).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hh_inter, hem, hzo_h.1] at hha; exact Bool.noConfusion hha
        have hminS : isMin S h (a ∩ S) := by
          refine ⟨Finset.inter_subset_right, hh_inter a ▸ hha, fun s hs => ?_⟩
          have hsa : s ∈ a := (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have h0 : fW (chi (a.erase s)) = false := haW.2.2 s hsa
          rw [hfG] at h0
          have heqR : (a.erase s) ∩ R = a ∩ R := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hka⟩, hkR⟩ => ⟨hka, hkR⟩,
                   fun ⟨hka, hkR⟩ => ⟨⟨fun e => (Finset.mem_sdiff.mp hkR).2 (e ▸ hsS), hka⟩, hkR⟩⟩
          have heqS : (a.erase s) ∩ S = (a ∩ S).erase s := by ext k; simp
          by_contra hne
          have hht : h (chi ((a ∩ S).erase s)) = true := Bool.eq_true_of_not_eq_false hne
          have hht' : h (chi (a.erase s)) = true := by rw [hh_inter, heqS]; exact hht
          rw [hht', hG_lift_chi, heqR] at h0
          simp only [↓reduceIte] at h0
          rw [hGa] at h0
          exact Bool.noConfusion h0
        have hG0 : G (liftX (chi (a ∩ R)) false) = false := by
          obtain ⟨s, hs⟩ := haSne
          have h0 : fW (chi (a.erase s)) = false := haW.2.2 s (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have heqR : (a.erase s) ∩ R = a ∩ R := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hka⟩, hkR⟩ => ⟨hka, hkR⟩,
                   fun ⟨hka, hkR⟩ => ⟨⟨fun e => (Finset.mem_sdiff.mp hkR).2 (e ▸ hsS), hka⟩, hkR⟩⟩
          have heqS : (a.erase s) ∩ S = (a ∩ S).erase s := by ext k; simp
          have hhs0 : h (chi (a.erase s)) = false := by
            rw [hh_inter, heqS]; exact hminS.2.2 s hs
          rw [hfG, hhs0, hG_lift_chi, heqR] at h0
          rw [hG_lift_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right]; exact h0
        have hG1 : G (liftX (chi (a ∩ R)) true) = true := by
          rw [hG_lift_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right]; exact hGa
        have hGr : ∀ r ∈ a ∩ R, G (liftX (chi ((a ∩ R).erase r)) true) = false := by
          intro r hr
          have hra : r ∈ a := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h0 : fW (chi (a.erase r)) = false := haW.2.2 r hra
          have hhr : h (chi (a.erase r)) = true := by
            rw [← hha]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          have heqR : (a.erase r) ∩ R = (a ∩ R).erase r := by ext k; simp
          rw [hfG, hhr, hG_lift_chi, heqR] at h0
          rw [hG_lift_chi, Finset.inter_eq_left.mpr ((Finset.erase_subset r (a ∩ R)).trans Finset.inter_subset_right)]
          exact h0
        exact ⟨⟨P, hPmin, hPeq⟩, Or.inr ⟨hminS, hG0, hG1, hGr⟩⟩
    have hzero_struct : ∀ b : Finset (Fin n),
        (f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true) →
        (∃ Q, isMax T_G G Q ∧ (b ∩ R).image castAdd2 ⊆ Q) ∧
        ((b ∩ S = ∅) ∨ (isMax S h (b ∩ S) ∧ G (liftX (chi (Finset.univ \ (b ∩ R))) true) = true ∧
          G (liftX (chi (Finset.univ \ (b ∩ R))) false) = false ∧
          ∀ r ∈ b ∩ R, G (liftX (chi (Finset.univ \ ((b ∩ R).erase r))) false) = true)) := by
      intro b hb
      have hbW := (hzero_iff b).mp hb
      cases hhb : h (chi (Finset.univ \ b))
      · have hGb : G (chi (T_G \ ((b ∩ R).image castAdd2 ∪ (Finset.univ : Finset (Fin 2)).image castU))) = false := by
          have := hbW.2.1; rw [hfG, hhb, hG_sdiff_chi] at this; simpa using this
        have hsubG : (b ∩ R).image castAdd2 ∪ (Finset.univ : Finset (Fin 2)).image castU ⊆ T_G :=
          Finset.union_subset_union (Finset.image_subset_image Finset.inter_subset_right) (Finset.Subset.refl _)
        obtain ⟨Q, hQsub, hQmax⟩ := exists_isMax le_rfl hsubG hGb
        have hQeq : (b ∩ R).image castAdd2 ⊆ Q := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          by_contra hnr
          have hrb : r ∈ b := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h1 : fW (chi (Finset.univ \ (b.erase r))) = true := hbW.2.2 r hrb
          rw [hfG] at h1
          have hhr : h (chi (Finset.univ \ (b.erase r))) = false := by
            rw [← hhb]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          rw [hhr] at h1
          have hle : G (chi (T_G \ Q)) = true := by
            apply hm_G (liftX (chi (Finset.univ \ (b.erase r))) false) _ _ h1
            intro x hx hxl
            rcases Finset.mem_union.mp hx with hxR | hxU
            · obtain ⟨j, hjR, rfl⟩ := Finset.mem_image.mp hxR
              simp only [liftX, castAdd2, j.isLt, ↓reduceDIte, chi, Finset.mem_sdiff, Finset.mem_univ,
                         true_and, Finset.mem_erase] at hxl ⊢
              have hjnot : ¬ (j ≠ r ∧ j ∈ b) := of_decide_eq_true hxl
              have hnotQ : castAdd2 j ∉ Q := by
                intro hjQ
                rcases Finset.mem_union.mp (hQsub hjQ) with hm1 | hm2
                · obtain ⟨j', hj', heqj⟩ := Finset.mem_image.mp hm1
                  have hjjeq : j' = j := castAdd2_inj heqj
                  subst j'
                  by_cases hje : j = r
                  · subst hje; exact hnr hjQ
                  · exact hjnot ⟨hje, (Finset.mem_inter.mp hj').1⟩
                · exact Finset.disjoint_left.mp (disjoint_embed R Finset.univ)
                    (Finset.mem_image_of_mem castAdd2 hjR) hm2
              exact decide_eq_true ⟨hx, hnotQ⟩
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxU
              have hnotlt : ¬ (n + c.val < n) := by omega
              simp only [liftX, castU, hnotlt, ↓reduceDIte] at hxl
              exact Bool.noConfusion hxl
          rw [hQmax.2.1] at hle; exact Bool.noConfusion hle
        have hbSne : (b ∩ S).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hh_sdiff, hem, Finset.sdiff_empty, hzo_h.2] at hhb; exact Bool.noConfusion hhb
        have hmaxS : isMax S h (b ∩ S) := by
          refine ⟨Finset.inter_subset_right, hh_sdiff b ▸ hhb, fun s hs => ?_⟩
          have hsb : s ∈ b := (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have h1 : fW (chi (Finset.univ \ (b.erase s))) = true := hbW.2.2 s hsb
          rw [hfG] at h1
          have heqR : (b.erase s) ∩ R = b ∩ R := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hkb⟩, hkR⟩ => ⟨hkb, hkR⟩,
                   fun ⟨hkb, hkR⟩ => ⟨⟨fun e => (Finset.mem_sdiff.mp hkR).2 (e ▸ hsS), hkb⟩, hkR⟩⟩
          have heqS : (b.erase s) ∩ S = (b ∩ S).erase s := by ext k; simp
          by_contra hne
          have hhf : h (chi (S \ ((b ∩ S).erase s))) = false := Bool.eq_false_of_not_eq_true hne
          have hhf' : h (chi (Finset.univ \ (b.erase s))) = false := by rw [hh_sdiff, heqS]; exact hhf
          rw [hhf', hG_sdiff_chi, heqR] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rw [hGb] at h1; exact Bool.noConfusion h1
        have hG1 : G (liftX (chi (Finset.univ \ (b ∩ R))) true) = true := by
          obtain ⟨s, hs⟩ := hbSne
          have h1 : fW (chi (Finset.univ \ (b.erase s))) = true := hbW.2.2 s (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have heqR : (b.erase s) ∩ R = b ∩ R := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hkb⟩, hkR⟩ => ⟨hkb, hkR⟩,
                   fun ⟨hkb, hkR⟩ => ⟨⟨fun e => (Finset.mem_sdiff.mp hkR).2 (e ▸ hsS), hkb⟩, hkR⟩⟩
          have heqS : (b.erase s) ∩ S = (b ∩ S).erase s := by ext k; simp
          have hhs1 : h (chi (Finset.univ \ (b.erase s))) = true := by
            rw [hh_sdiff, heqS]; exact hmaxS.2.2 s hs
          rw [hfG, hhs1, hG_sdiff_chi, heqR] at h1
          rw [hG_sdiff_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right]; exact h1
        have hG0 : G (liftX (chi (Finset.univ \ (b ∩ R))) false) = false := by
          rw [hG_sdiff_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right]
          simpa using hGb
        have hGr : ∀ r ∈ b ∩ R, G (liftX (chi (Finset.univ \ ((b ∩ R).erase r))) false) = true := by
          intro r hr
          have hrb : r ∈ b := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h1 : fW (chi (Finset.univ \ (b.erase r))) = true := hbW.2.2 r hrb
          have hhr : h (chi (Finset.univ \ (b.erase r))) = false := by
            rw [← hhb]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          have heqR : (b.erase r) ∩ R = (b ∩ R).erase r := by ext k; simp
          rw [hfG, hhr, hG_sdiff_chi, heqR] at h1
          rw [hG_sdiff_chi, Finset.inter_eq_left.mpr ((Finset.erase_subset r (b ∩ R)).trans Finset.inter_subset_right)]
          exact h1
        exact ⟨⟨Q, hQmax, hQeq⟩, Or.inr ⟨hmaxS, hG1, hG0, hGr⟩⟩
      · have hbS0 : b ∩ S = ∅ := by
          by_contra hne
          obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hsb : s ∈ b := (Finset.mem_inter.mp hs).1
          have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
          have h1 : fW (chi (Finset.univ \ (b.erase s))) = true := hbW.2.2 s hsb
          rw [hfG] at h1
          have h0 : G (liftX (chi (Finset.univ \ b)) true) = false := by
            have := hbW.2.1; rw [hfG, hhb] at this; exact this
          have hle : G (liftX (chi (Finset.univ \ b)) true) = true := by
            apply hm_G (liftX (chi (Finset.univ \ (b.erase s))) (h (chi (Finset.univ \ (b.erase s))))) _ _ h1
            intro k hk hk1
            rcases Finset.mem_union.mp hk with hkR | hkU
            · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hkR
              have his : i ≠ s := fun e => (Finset.mem_sdiff.mp hiR).2 (e ▸ hsS)
              simp only [liftX, castAdd2, i.isLt, ↓reduceDIte, chi, Finset.mem_sdiff, Finset.mem_univ,
                         true_and, Finset.mem_erase] at hk1 ⊢
              exact decide_eq_true (fun hib => of_decide_eq_true hk1 ⟨his, hib⟩)
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hkU
              have hnotlt : ¬ (n + c.val < n) := by omega
              simp [liftX, castU, hnotlt]
          rw [hle] at h0; exact Bool.noConfusion h0
        have hGb : G (chi (T_G \ ((b ∩ R).image castAdd2))) = false := by
          have := hbW.2.1; rw [hfG, hhb, hG_sdiff_chi] at this; simpa using this
        have hsubG : (b ∩ R).image castAdd2 ⊆ T_G :=
          Finset.Subset.trans (Finset.image_subset_image Finset.inter_subset_right) Finset.subset_union_left
        obtain ⟨Q, hQsub, hQmax⟩ := exists_isMax le_rfl hsubG hGb
        have hQeq : (b ∩ R).image castAdd2 ⊆ Q := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          by_contra hnr
          have hrb : r ∈ b := (Finset.mem_inter.mp hr).1
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hrS : r ∉ S := (Finset.mem_sdiff.mp hrR).2
          have h1 : fW (chi (Finset.univ \ (b.erase r))) = true := hbW.2.2 r hrb
          rw [hfG] at h1
          have hhr : h (chi (Finset.univ \ (b.erase r))) = true := by
            rw [← hhb]; apply hd_h; intro j hj
            simp only [chi, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
            have hjr : j ≠ r := fun e => hrS (e ▸ hj)
            simp [hjr]
          rw [hhr] at h1
          have hle : G (chi (T_G \ Q)) = true := by
            apply hm_G (liftX (chi (Finset.univ \ (b.erase r))) true) _ _ h1
            intro x hx hxl
            rcases Finset.mem_union.mp hx with hxR | hxU
            · obtain ⟨j, hjR, rfl⟩ := Finset.mem_image.mp hxR
              simp only [liftX, castAdd2, j.isLt, ↓reduceDIte, chi, Finset.mem_sdiff, Finset.mem_univ,
                         true_and, Finset.mem_erase] at hxl ⊢
              have hjnot : ¬ (j ≠ r ∧ j ∈ b) := of_decide_eq_true hxl
              have hnotQ : castAdd2 j ∉ Q := by
                intro hjQ
                obtain ⟨j', hj', heqj⟩ := Finset.mem_image.mp (hQsub hjQ)
                have hjjeq : j' = j := castAdd2_inj heqj
                subst j'
                by_cases hje : j = r
                · subst hje; exact hnr hjQ
                · exact hjnot ⟨hje, (Finset.mem_inter.mp hj').1⟩
              exact decide_eq_true ⟨hx, hnotQ⟩
            · obtain ⟨c, hcU, rfl⟩ := Finset.mem_image.mp hxU
              have hnotQ : castU c ∉ Q := fun hq =>
                Finset.disjoint_right.mp (disjoint_embed (b ∩ R) Finset.univ)
                  (Finset.mem_image_of_mem castU hcU) (hQsub hq)
              simp [chi, Finset.mem_sdiff, hx, hnotQ]
          rw [hQmax.2.1] at hle; exact Bool.noConfusion hle
        exact ⟨⟨Q, hQmax, hQeq⟩, Or.inl hbS0⟩
    have hcard_R_S : ∀ a b, (f a = true ∧ ∀ i ∈ a, f (a.erase i) = false) →
        (f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true) →
        ((a ∩ b) ∩ R).card ≤ 1 ∧ ((a ∩ b) ∩ S).card ≤ 1 := by
      intro a b ha hb
      obtain ⟨⟨P, hPmin, hPsub⟩, haS⟩ := hpos_struct a ha
      obtain ⟨⟨Q, hQmax, hQsub⟩, hbS⟩ := hzero_struct b hb
      constructor
      · have himg : ((a ∩ b) ∩ R).image castAdd2 ⊆ P ∩ Q := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
          simp only [Finset.mem_inter] at hr ⊢
          exact ⟨hPsub (Finset.mem_image_of_mem castAdd2 (Finset.mem_inter.mpr ⟨hr.1.1, hr.2⟩)),
                 hQsub (Finset.mem_image_of_mem castAdd2 (Finset.mem_inter.mpr ⟨hr.1.2, hr.2⟩))⟩
        calc ((a ∩ b) ∩ R).card
            = (((a ∩ b) ∩ R).image castAdd2).card := (Finset.card_image_of_injective _ castAdd2_inj).symm
          _ ≤ (P ∩ Q).card := Finset.card_le_card himg
          _ = 1 := hint_G P Q hPmin hQmax
      · have heq : (a ∩ b) ∩ S = (a ∩ S) ∩ (b ∩ S) := by ext k; simp
        rw [heq]
        rcases haS with h0 | ⟨hminS, _⟩
        · rw [h0]; simp
        · rcases hbS with h0 | ⟨hmaxS, _⟩
          · rw [h0]; simp
          · rw [hint_h _ _ hminS hmaxS]
    refine ⟨fun a b ha hb => ?_, ?_⟩
    · obtain ⟨hR, hS⟩ := hcard_R_S a b ha hb
      have hpart : a ∩ b = ((a ∩ b) ∩ R) ∪ ((a ∩ b) ∩ S) := by
        ext k; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [hpart]
      have hd : Disjoint ((a ∩ b) ∩ R) ((a ∩ b) ∩ S) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hk1).2).2 (Finset.mem_inter.mp hk2).2
      rw [Finset.card_union_of_disjoint hd]
      omega
    · let A : Finset (Fin n) := R.filter (fun r =>
        ∃ a b, (f a = true ∧ ∀ i ∈ a, f (a.erase i) = false) ∧
               (f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true) ∧
               r ∈ a ∩ b ∧ ((a ∩ b) ∩ S).Nonempty)
      refine ⟨A, S, ?_, fun i j hij => ?_⟩
      · rw [Finset.disjoint_left]
        intro k hkA hkS
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkA).1).2 hkS
      · constructor
        · rintro ⟨a, b, ha, hb, hi, hj⟩
          obtain ⟨hR, hS⟩ := hcard_R_S a b ha hb
          by_cases hiS : i ∈ S
          · by_cases hjS : j ∈ S
            · exfalso
              have h2 : 2 ≤ ((a ∩ b) ∩ S).card := by
                have hsub : ({i, j} : Finset (Fin n)) ⊆ (a ∩ b) ∩ S := by
                  intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
                  · exact Finset.mem_inter.mpr ⟨hi, hiS⟩
                  · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_inter.mpr ⟨hj, hjS⟩
                calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
                  _ ≤ ((a ∩ b) ∩ S).card := Finset.card_le_card hsub
              omega
            · right
              have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
              exact ⟨Finset.mem_filter.mpr ⟨hjR, a, b, ha, hb, hj, ⟨i, Finset.mem_inter.mpr ⟨hi, hiS⟩⟩⟩, hiS⟩
          · by_cases hjS : j ∈ S
            · left
              have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              exact ⟨Finset.mem_filter.mpr ⟨hiR, a, b, ha, hb, hi, ⟨j, Finset.mem_inter.mpr ⟨hj, hjS⟩⟩⟩, hjS⟩
            · exfalso
              have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
              have h2 : 2 ≤ ((a ∩ b) ∩ R).card := by
                have hsub : ({i, j} : Finset (Fin n)) ⊆ (a ∩ b) ∩ R := by
                  intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
                  · exact Finset.mem_inter.mpr ⟨hi, hiR⟩
                  · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_inter.mpr ⟨hj, hjR⟩
                calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
                  _ ≤ ((a ∩ b) ∩ R).card := Finset.card_le_card hsub
              omega
        · have hdir : ∀ r s : Fin n, r ∈ A → s ∈ S →
              ∃ a b, (f a = true ∧ ∀ k ∈ a, f (a.erase k) = false) ∧
                     (f (Finset.univ \ b) = false ∧ ∀ k ∈ b, f (Finset.univ \ (b.erase k)) = true) ∧
                     r ∈ a ∩ b ∧ s ∈ a ∩ b := by
            intro r s hrA hsS
            obtain ⟨hrR, a0, b0, ha0, hb0, hr0, ⟨s0, hs0⟩⟩ := Finset.mem_filter.mp hrA
            obtain ⟨_, ha0S⟩ := hpos_struct a0 ha0
            obtain ⟨_, hb0S⟩ := hzero_struct b0 hb0
            have ha0_not0 : a0 ∩ S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
              ⟨s0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hs0).1).1,
                                         (Finset.mem_inter.mp hs0).2⟩⟩
            have hb0_not0 : b0 ∩ S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
              ⟨s0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hs0).1).2,
                                         (Finset.mem_inter.mp hs0).2⟩⟩
            obtain ⟨_, hGa0, hGa1, hGar⟩ := ha0S.resolve_left ha0_not0
            obtain ⟨_, hGb1, hGb0, hGbr⟩ := hb0S.resolve_left hb0_not0
            obtain ⟨aS, bS, haS_min, hbS_max, hsab⟩ := hreal_h s hsS
            let a := (a0 ∩ R) ∪ aS
            let b := (b0 ∩ R) ∪ bS
            have haR_eq : a ∩ R = a0 ∩ R := by
              ext k; simp only [a, Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hkR⟩ => h.elim id (fun hkS => absurd (haS_min.1 hkS) (Finset.mem_sdiff.mp hkR).2),
                     fun hk => ⟨Or.inl hk, hk.2⟩⟩
            have haS_eq : a ∩ S = aS := by
              ext k; simp only [a, Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hkS⟩ => h.elim (fun hkR => absurd hkS (Finset.mem_sdiff.mp hkR.2).2) id,
                     fun hk => ⟨Or.inr hk, haS_min.1 hk⟩⟩
            have hbR_eq : b ∩ R = b0 ∩ R := by
              ext k; simp only [b, Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hkR⟩ => h.elim id (fun hkS => absurd (hbS_max.1 hkS) (Finset.mem_sdiff.mp hkR).2),
                     fun hk => ⟨Or.inl hk, hk.2⟩⟩
            have hbS_eq : b ∩ S = bS := by
              ext k; simp only [b, Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hkS⟩ => h.elim (fun hkR => absurd hkS (Finset.mem_sdiff.mp hkR.2).2) id,
                     fun hk => ⟨Or.inr hk, hbS_max.1 hk⟩⟩
            have ha_pos : f a = true ∧ ∀ k ∈ a, f (a.erase k) = false := by
              rw [hpos_iff]; refine ⟨Finset.subset_univ _, ?_, fun k hk => ?_⟩
              · rw [hfG, hh_inter, haS_eq, haS_min.2.1, hG_lift_chi, haR_eq]
                rw [hG_lift_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right] at hGa1
                exact hGa1
              · rcases Finset.mem_union.mp hk with hkR | hkS
                · have hkS' : k ∉ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hkR).2).2
                  have heqS : (a.erase k) ∩ S = aS := by
                    rw [← haS_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
                    exact ⟨fun ⟨⟨_, ha⟩, hxS⟩ => ⟨ha, hxS⟩,
                           fun ⟨ha, hxS⟩ => ⟨⟨fun e => hkS' (e ▸ hxS), ha⟩, hxS⟩⟩
                  have heqR : (a.erase k) ∩ R = (a0 ∩ R).erase k := by
                    rw [← haR_eq]; ext x; simp
                  rw [hfG, hh_inter, heqS, haS_min.2.1, hG_lift_chi, heqR]
                  have h1 := hGar k hkR
                  rw [hG_lift_chi, Finset.inter_eq_left.mpr ((Finset.erase_subset k (a0 ∩ R)).trans Finset.inter_subset_right)] at h1
                  exact h1
                · have hkR' : k ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (haS_min.1 hkS)
                  have heqS : (a.erase k) ∩ S = aS.erase k := by
                    rw [← haS_eq]; ext x; simp
                  have heqR : (a.erase k) ∩ R = a0 ∩ R := by
                    rw [← haR_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
                    exact ⟨fun ⟨⟨_, ha⟩, hxR⟩ => ⟨ha, hxR⟩,
                           fun ⟨ha, hxR⟩ => ⟨⟨fun e => hkR' (e ▸ hxR), ha⟩, hxR⟩⟩
                  rw [hfG, hh_inter, heqS, haS_min.2.2 k hkS, hG_lift_chi, heqR]
                  rw [hG_lift_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right] at hGa0
                  exact hGa0
            have hb_zero : f (Finset.univ \ b) = false ∧ ∀ k ∈ b, f (Finset.univ \ (b.erase k)) = true := by
              rw [hzero_iff]; refine ⟨Finset.subset_univ _, ?_, fun k hk => ?_⟩
              · rw [hfG, hh_sdiff, hbS_eq, hbS_max.2.1, hG_sdiff_chi, hbR_eq]
                rw [hG_sdiff_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right] at hGb0
                exact hGb0
              · rcases Finset.mem_union.mp hk with hkR | hkS
                · have hkS' : k ∉ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hkR).2).2
                  have heqS : (b.erase k) ∩ S = bS := by
                    rw [← hbS_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
                    exact ⟨fun ⟨⟨_, hb⟩, hxS⟩ => ⟨hb, hxS⟩,
                           fun ⟨hb, hxS⟩ => ⟨⟨fun e => hkS' (e ▸ hxS), hb⟩, hxS⟩⟩
                  have heqR : (b.erase k) ∩ R = (b0 ∩ R).erase k := by
                    rw [← hbR_eq]; ext x; simp
                  rw [hfG, hh_sdiff, heqS, hbS_max.2.1, hG_sdiff_chi, heqR]
                  have h1 := hGbr k hkR
                  rw [hG_sdiff_chi, Finset.inter_eq_left.mpr ((Finset.erase_subset k (b0 ∩ R)).trans Finset.inter_subset_right)] at h1
                  exact h1
                · have hkR' : k ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (hbS_max.1 hkS)
                  have heqS : (b.erase k) ∩ S = bS.erase k := by
                    rw [← hbS_eq]; ext x; simp
                  have heqR : (b.erase k) ∩ R = b0 ∩ R := by
                    rw [← hbR_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
                    exact ⟨fun ⟨⟨_, hb⟩, hxR⟩ => ⟨hb, hxR⟩,
                           fun ⟨hb, hxR⟩ => ⟨⟨fun e => hkR' (e ▸ hxR), hb⟩, hxR⟩⟩
                  rw [hfG, hh_sdiff, heqS, hbS_max.2.2 k hkS, hG_sdiff_chi, heqR]
                  rw [hG_sdiff_chi, Finset.inter_eq_left.mpr Finset.inter_subset_right] at hGb1
                  exact hGb1
            refine ⟨a, b, ha_pos, hb_zero, ?_, ?_⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr0).1, hrR⟩),
                                          Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr0).2, hrR⟩)⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hsab).1,
                                          Finset.mem_union_right _ (Finset.mem_inter.mp hsab).2⟩
          rintro (⟨hiA, hjS⟩ | ⟨hjA, hiS⟩)
          · exact hdir i j hiA hjS
          · obtain ⟨a, b, ha, hb, hj, hi⟩ := hdir j i hjA hiS
            exact ⟨a, b, ha, hb, hi, hj⟩


private lemma main_std (n : ℕ) (f : Finset (Fin n) → Bool)
    (hmono : ∀ a b, a ⊆ b → f a = true → f b = true)
    (hsens : ∀ i : Fin n, ∃ a, i ∉ a ∧ f a = false ∧ f (insert i a) = true)
    (C : Circuit) (neg : Bool)
    (hF : FanInTwo C)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) =
      (if neg then !(f (Finset.univ.filter (fun i => x i))) else f (Finset.univ.filter (fun i => x i))))
    (hlen : (C.gates.filter (fun g => !isNotOp g.op)).length ≤ n) :
    let pos := fun a : Finset (Fin n) => f a = true ∧ ∀ i ∈ a, f (a.erase i) = false
    let zero := fun b : Finset (Fin n) =>
      f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true
    (∀ a b, pos a → zero b → (a ∩ b).card ≤ 2) ∧
    ∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ i j : Fin n, i ≠ j →
      ((∃ a b, pos a ∧ zero b ∧ i ∈ a ∩ b ∧ j ∈ a ∩ b) ↔
        ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B))) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun a b _ _ => by
      have : a ∩ b = ∅ := Finset.eq_empty_of_isEmpty _
      rw [this]; simp,
      ∅, ∅, Finset.disjoint_empty_left _, fun i => Fin.elim0 i⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let fW : W n → Bool := fun x => f (Finset.univ.filter (fun i => x i))
    have hmonoW : ∀ x y : W n, (∀ i, x i = true → y i = true) → fW x = true → fW y = true := by
      intro x y hxy hx
      apply hmono _ _ _ hx
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hxy i hi
    have hsensW : ∀ i : Fin n, ∃ x : W n,
        fW (Function.update x i false) = false ∧ fW (Function.update x i true) = true := by
      intro i
      obtain ⟨a, hia, hfa0, hfa1⟩ := hsens i
      refine ⟨chi a, ?_, ?_⟩
      · have h0 : Finset.univ.filter (fun j : Fin n => Function.update (chi a) i false j = true) = a := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; simp [hia]
          · simp [Function.update_of_ne hji, chi]
        simpa [fW, h0] using hfa0
      · have h1 : Finset.univ.filter (fun j : Fin n => Function.update (chi a) i true j = true) = insert i a := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, chi, hji]
        simpa [fW, h1] using hfa1
    have hchar := fwd_dir hn fW hmonoW hsensW neg ⟨C, hF, hlen, hev⟩
    exact cert_from_char f hchar

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n : Nat) (f : Finset (Fin n) → Bool),
      (∀ a b, a ⊆ b → f a = true → f b = true) →
      (∀ i : Fin n, ∃ a, i ∉ a ∧ f a = false ∧ f (insert i a) = true) →
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : Bool),
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) =
        (if neg then !(f (Finset.univ.filter (fun i => x i))) else f (Finset.univ.filter (fun i => x i)))) →
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ n →
      let pos := fun a : Finset (Fin n) => f a = true ∧ ∀ i ∈ a, f (a.erase i) = false
      let zero := fun b : Finset (Fin n) =>
        f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true
      (∀ a b, pos a → zero b → (a ∩ b).card ≤ 2) ∧
      ∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ i j : Fin n, i ≠ j →
        ((∃ a b, pos a ∧ zero b ∧ i ∈ a ∩ b ∧ j ∈ a ∩ b) ↔
          ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B))) := by
  intro n f hmono hsens C neg hF hev hlen
  have hflt : C.gates.filter (fun g => !isNotOp g.op) =
      C.gates.filter (fun g => @decide (g.op ≠ GateOp.not) (Classical.propDecidable _)) := by
    congr 1; funext g
    cases hg : g.op <;> simp [isNotOp]
  have hlen' : (C.gates.filter (fun g => !isNotOp g.op)).length ≤ n := by
    rw [hflt]; exact hlen
  have hev' : ∀ x : Fin n → Bool, C.eval (List.ofFn x) =
      (if neg then !(f (Finset.univ.filter (fun i => x i))) else f (Finset.univ.filter (fun i => x i))) := by
    intro x
    convert hev x
  have hhsens' : ∀ i : Fin n, ∃ a, i ∉ a ∧ f a = false ∧ f (insert i a) = true := by
    intro i
    obtain ⟨a, hia, h0, h1⟩ := hsens i
    exact ⟨a, hia, h0, by convert h1⟩
  have hres := main_std n f hmono hhsens' C neg hF hev' hlen'
  dsimp only at hres ⊢
  refine ⟨fun a b ha hb => by convert hres.1 a b (by convert ha) (by convert hb), ?_⟩
  obtain ⟨A, B, hAB, hiff⟩ := hres.2
  refine ⟨A, B, hAB, fun i j hij => ?_⟩
  convert hiff i j hij

end PEqualNP.Outside.L_lib_3377

theorem PEqualNP.Outside.L_lib_3377 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n : Nat) (f : Finset (Fin n) → Bool),
      (∀ a b, a ⊆ b → f a = true → f b = true) →
      (∀ i : Fin n, ∃ a, i ∉ a ∧ f a = false ∧ f (insert i a) = true) →
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : Bool),
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) =
        (if neg then !(f (Finset.univ.filter (fun i => x i))) else f (Finset.univ.filter (fun i => x i)))) →
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ n →
      let pos := fun a : Finset (Fin n) => f a = true ∧ ∀ i ∈ a, f (a.erase i) = false
      let zero := fun b : Finset (Fin n) =>
        f (Finset.univ \ b) = false ∧ ∀ i ∈ b, f (Finset.univ \ (b.erase i)) = true
      (∀ a b, pos a → zero b → (a ∩ b).card ≤ 2) ∧
      ∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ i j : Fin n, i ≠ j →
        ((∃ a b, pos a ∧ zero b ∧ i ∈ a ∩ b ∧ j ∈ a ∩ b) ↔
          ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B)))
  := PEqualNP.Outside.L_lib_3377.main
