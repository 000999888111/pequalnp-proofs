import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127870__k14

namespace SynthesisBounds
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def full64 : Nat := 18446744073709551615
def varTabs : List Nat :=
  [12297829382473034410,14757395258967641292,17361641481138401520,
   18374966859414961920,18446462603027742720,18446744069414584320]
def kt (mask x : Nat) : Nat :=
  let nx := x ^^^ mask
  if x < nx then x else nx
def jt (u : Bool) (Z w : Nat) : Nat :=
  let wz := w &&& Z
  if u then kt Z wz else wz
def jv (_u : Bool) (Z w : Nat) : Bool :=
  let wz := w &&& Z
  wz == 0 || wz == Z
def km (u : Bool) : Nat :=
  if u then 4 else 2
def opU (u : Bool) (d a b : Nat) : Nat :=
  if d = 0 then a &&& b
  else if d = 1 then a ||| b
  else if !u then 0
  else if d = 2 then a &&& (b ^^^ full64)
  else (a ^^^ full64) &&& b
def jk (u : Bool) (d : Nat) : Nat :=
  if !u then d else if d = 2 then 3 else if d = 3 then 2 else d
def k2 (u : Bool) (Z d a b : Nat) : Nat :=
  jt u Z (opU u d a b)
def ko (u : Bool) (S : List Nat) (p q : Nat) : Bool :=
  if u then S.all (fun w => w.testBit p == w.testBit q)
  else S.all (fun w => !(w.testBit p) || w.testBit q)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool :=
  T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def j9 (p : Nat) (i : Fin 6) : Bool :=
  (varTabs.getD i.val 0).testBit p
set_option maxHeartbeats 0 in
lemma ks : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (j9 p) = p.val := by
  decide +kernel
lemma qv (p : Nat) (hp : p < 64) : full64.testBit p = true := by
  have hf : ∀ q : Fin 64,full64.testBit q.val = true := by decide +kernel
  exact hf ⟨p,hp⟩
lemma qw : full64 = 2 ^ 64 - 1 := rfl
lemma u3 : (0 : Nat) < 2 ^ 64 := by decide
lemma ym {a p : Nat} (hp : p < 64) : (a &&& full64).testBit p = a.testBit p := by
  rw [Nat.testBit_and,qv p hp,Bool.and_true]
lemma yl {a p : Nat} (hp : p < 64) : (a ^^^ full64).testBit p = !(a.testBit p) := by
  rw [Nat.testBit_xor,qv p hp]
  cases a.testBit p <;> rfl
lemma yz (i : Nat) : varTabs.getD i 0 < 2 ^ 64 := by
  have : ∀ j : Fin 7,varTabs.getD j.val 0 < 2 ^ 64 := by decide +kernel
  rcases Nat.lt_or_ge i 7 with h | h
  · exact this ⟨i,h⟩
  · have : varTabs.getD i 0 = 0 := by
      simp [List.getD,List.getElem?_eq_none (by simp [varTabs];omega : varTabs.length ≤ i)]
    rw [this];exact u3
def vi (g : Gate) (ws : List Nat) : Nat :=
  match g.op with
  | GateOp.and => g.inputs.foldl (fun acc j => acc &&& ws.getD j 0) full64
  | GateOp.or => g.inputs.foldl (fun acc j => acc ||| ws.getD j 0) 0
  | GateOp.not =>
    match g.inputs with
    | [] => full64
    | j :: _ => (ws.getD j 0) ^^^ full64
  | _ => 0
def w0 (gs : List Gate) (init : List Nat) : List Nat :=
  gs.foldl (fun ws g => ws ++ [vi g ws]) init
lemma yn (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.all_cons,id_eq,ih,Bool.and_assoc]
lemma y4 (l : List Bool) (b : Bool) :
    l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.any_cons,id_eq,ih,Bool.or_assoc]
lemma y6 (g : Gate) (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (ws : List Nat) (p : Nat) (hp : p < 64) :
    (vi g ws).testBit p = g.op.eval (g.inputs.map fun j => (ws.getD j 0).testBit p) := by
  rcases hg with h | h | h
  · unfold vi GateOp.eval;rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool),acc.testBit p = b →
        (xs.foldl (fun a j => a &&& ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· && ·) b by
      have hfin := this g.inputs full64 true (qv p hp)
      rw [hfin,yn,Bool.true_and]
    intro xs
    induction xs with
    | nil => intro acc b hb;exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons,List.map_cons]
      apply ih
      rw [Nat.testBit_and,hb]
  · unfold vi GateOp.eval;rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool),acc.testBit p = b →
        (xs.foldl (fun a j => a ||| ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· || ·) b by
      have hfin := this g.inputs 0 false (Nat.zero_testBit p)
      rw [hfin,y4,Bool.false_or]
    intro xs
    induction xs with
    | nil => intro acc b hb;exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons,List.map_cons]
      apply ih
      rw [Nat.testBit_or,hb]
  · simp only [Set.mem_singleton_iff] at h
    unfold vi GateOp.eval;rw [h]
    cases g.inputs with
    | nil => simp [qv p hp]
    | cons j _ => simp [yl hp]
lemma yq (gs : List Gate)
    (hgs : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (init : List Nat) (p : Nat) (hp : p < 64) :
    (w0 gs init).map (fun w => w.testBit p) =
      Circuit.wires ⟨gs,0⟩ (init.map (fun w => w.testBit p)) := by
  unfold w0 Circuit.wires
  dsimp only
  suffices ∀ (initW : List Nat),
      (gs.foldl (fun ws g => ws ++ [vi g ws]) initW).map (fun w => w.testBit p) =
        gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (initW.map (fun w => w.testBit p)) from this init
  induction gs with
  | nil => intro initW;rfl
  | cons g rest ih =>
    intro initW
    have hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) := hgs g (by simp)
    have hrest : ∀ g' ∈ rest,g'.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) :=
      fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons]
    have hstep : (initW ++ [vi g initW]).map (fun w => w.testBit p) =
        initW.map (fun w => w.testBit p) ++
          [g.op.eval (g.inputs.map fun i => (initW.map (fun w => w.testBit p)).getD i false)] := by
      simp only [List.map_append,List.map_singleton,y6 g hg initW p hp]
      congr 1;congr 1;congr 1
      apply List.map_congr_left
      intro i _
      cases hnone : initW[i]? with
      | none =>
        have hlen : initW.length ≤ i := List.getElem?_eq_none_iff.mp hnone
        have hlen2 : (initW.map (fun w => w.testBit p)).length ≤ i := by simpa using hlen
        simp [List.getD,hnone,Nat.zero_testBit,List.getElem?_eq_none_iff.mpr hlen2]
      | some w => simp [List.getD,hnone]
    rw [ih hrest (initW ++ [vi g initW]),hstep]
lemma zi (C : Circuit) (hC : FanInTwo C) (init : List Nat) (i p : Nat) (hp : p < 64) :
    ((w0 C.gates init).getD i 0).testBit p =
      (C.wires (init.map (fun w => w.testBit p))).getD i false := by
  have hmap := yq C.gates (fun g hg => (hC g hg).1) init p hp
  have heq := congrArg (fun l => l.getD i false) hmap
  unfold Circuit.wires at heq ⊢
  rw [← heq]
  cases hget : (w0 C.gates init)[i]? with
  | none =>
    have hlen : (w0 C.gates init).length ≤ i := List.getElem?_eq_none_iff.mp hget
    simp [List.getD,hget,List.getElem?_eq_none_iff.mpr hlen,Nat.zero_testBit]
  | some w => simp [List.getD,hget]
def jp (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false
lemma q2 (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩) (hno : ∀ g ∈ gs,jp g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (hgs g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have hn := hno g hg
    simp [jp,h] at hn
lemma qj (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (_hlen : a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
      g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq,forall_exists_index,and_imp]
    intro ha _ j hj rfl
    exact hle j (ha _ j hj rfl)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨_,⟨j,hj,rfl⟩,hb⟩
    exact ⟨b.getD j false,⟨j,hj,rfl⟩,hle j hb⟩
lemma yu (xs : List Bool) (v : Bool) : (xs ++ [v]).getD xs.length false = v := by
  simp [List.getD]
lemma xh (xs : List Bool) (v : Bool) {j : Nat} (hj : xs.length < j) :
    (xs ++ [v]).getD j false = false := by
  have hj2 : (xs ++ [v]).length ≤ j := by simp;omega
  simp [List.getD,List.getElem?_eq_none hj2]
lemma um (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) (k : Nat) :
    ((⟨gs,k⟩ : Circuit).wires a).getD k false = true →
      ((⟨gs,k⟩ : Circuit).wires b).getD k false = true := by
  suffices ∀ (xs ys : List Bool),xs.length = ys.length →
      (∀ i,xs.getD i false = true → ys.getD i false = true) →
      ∀ i,(gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) xs).getD i false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) ys).getD i false = true from
    this a b hlen hle k
  induction gs with
  | nil => intro xs ys _ hxy i hi;exact hxy i hi
  | cons g rest ih =>
    intro xs ys hxy hlxy i hi
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g (by simp)
    have hrest : ∀ g' ∈ rest,g'.op = GateOp.and ∨ g'.op = GateOp.or := fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons] at hi ⊢
    apply ih hrest (xs ++ [g.op.eval (g.inputs.map fun j => xs.getD j false)])
      (ys ++ [g.op.eval (g.inputs.map fun j => ys.getD j false)])
    · simp [hxy]
    · intro j hj
      rcases Nat.lt_or_ge j xs.length with hlt | hge
      · have hy : j < ys.length := hxy ▸ hlt
        simp only [List.getD,List.getElem?_append_left hlt,List.getElem?_append_left hy] at hj ⊢
        exact hlxy j (by simpa [List.getD,List.getElem?_eq_getElem hlt] using hj)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · rw [yu] at hj
          rw [hxy,yu]
          exact qj g hg xs ys hxy hlxy hj
        · rw [xh _ _ hgt] at hj
          exact Bool.noConfusion hj
    · exact hi
lemma u8 {p q : Nat} (hq : q < 64) (hle : p &&& q = p) (i : Nat) :
    (List.ofFn (j9 p)).getD i false = true → (List.ofFn (j9 q)).getD i false = true := by
  intro hi
  rcases Nat.lt_or_ge i 6 with h | h
  · simp only [List.getD,List.getElem?_ofFn,h,↓reduceDIte,Option.getD_some,j9] at hi ⊢
    have hp : (varTabs.getD i 0).testBit p = true := hi
    have : ∀ j : Fin 6,∀ a b : Fin 64,a.val &&& b.val = a.val →
        (varTabs.getD j.val 0).testBit a.val = true → (varTabs.getD j.val 0).testBit b.val = true := by
      decide +kernel
    rcases Nat.lt_or_ge p 64 with hp64 | hp64
    · exact this ⟨i,h⟩ ⟨p,hp64⟩ ⟨q,hq⟩ hle hp
    · exfalso
      have hr : (varTabs.getD i 0).testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (yz i) (Nat.pow_le_pow_right (by decide) hp64))
      rw [hr] at hp;exact Bool.noConfusion hp
  · simp only [List.getD,List.getElem?_ofFn,not_lt.mpr h,↓reduceDIte,Option.getD_none] at hi
    exact Bool.noConfusion hi
lemma yy {C : Circuit} {tab p q : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf tab x)
    (hp : p < 64) (hq : q < 64) (hle : p &&& q = p)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false) :
    1 ≤ C.gates.countP jp := by
  by_contra h0
  have hcnt : C.gates.countP jp = 0 := by omega
  have hno : ∀ g ∈ C.gates,jp g = false := by
    intro g hg
    by_contra hc
    have : jp g = true := by cases h : jp g <;> simp_all
    have hpos : 0 < C.gates.countP jp := List.countP_pos_iff.mpr ⟨g,hg,this⟩
    omega
  have hp_eval : C.eval (List.ofFn (j9 p)) = true := by
    rw [computes (j9 p)];unfold fOf;rw [ks ⟨p,hp⟩];exact htp
  have hq_eval : C.eval (List.ofFn (j9 q)) = false := by
    rw [computes (j9 q)];unfold fOf;rw [ks ⟨q,hq⟩];exact htq
  have hlen : (List.ofFn (j9 p)).length = (List.ofFn (j9 q)).length := by simp
  have hm := um C.gates (q2 C.gates legal hno) (List.ofFn (j9 p)) (List.ofFn (j9 q))
    hlen (u8 hq hle) C.output hp_eval
  simp only [Circuit.eval] at hq_eval
  rw [hm] at hq_eval
  exact Bool.noConfusion hq_eval
lemma y1 (gs : List Gate) (h : gs.countP jp = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ jp g = true ∧
      (∀ q ∈ pre,jp q = false) ∧ (∀ q ∈ post,jp q = false) := by
  induction gs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : jp x
    · rw [List.countP_cons,hx] at h;simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at h
      obtain ⟨pre,g,post,heq,hgn,hp,hq⟩ := ih h
      refine ⟨x :: pre,g,post,by rw [heq];rfl,hgn,?_,hq⟩
      intro y hy;simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hp y hy
    · rw [List.countP_cons,hx] at h;simp only [ite_true] at h
      have hz : xs.countP jp = 0 := by omega
      refine ⟨[],x,xs,rfl,hx,by simp,?_⟩
      intro y hy
      by_contra hc
      have hy1 : jp y = true := by cases hn : jp y <;> simp_all
      have hpos : 0 < xs.countP jp := List.countP_pos_iff.mpr ⟨y,hy,hy1⟩
      omega
lemma u9 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) a).length =
      a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g rest ih => simp only [List.foldl_cons,ih,List.length_append,List.length_singleton,List.length_cons,List.length_nil];omega
lemma v3 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (heqv : va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  rcases Nat.lt_or_ge i wa.length with hlt | hge
  · have hy : i < wb.length := hlen ▸ hlt
    simp only [List.getD,List.getElem?_append_left hlt,List.getElem?_append_left hy] at hi ⊢
    exact hle i (by simpa [List.getD,List.getElem?_eq_getElem hlt] using hi)
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [yu] at hi
      rw [hlen,yu]
      exact heqv ▸ hi
    · rw [xh _ _ hgt] at hi
      exact Bool.noConfusion hi
lemma x6 (g : Gate) (hg : jp g = true) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true)
    (h1 : g.op.eval (g.inputs.map fun i => wb.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => wa.getD i false) = true := by
  cases hgop : g.op <;> simp [jp,hgop] at hg
  cases hgi : g.inputs with
  | nil => simp [GateOp.eval,hgop,hgi]
  | cons j _ =>
    simp only [GateOp.eval,hgop,hgi,List.map_cons,List.headD_cons] at h1 ⊢
    cases hwa : wa.getD j false
    · rfl
    · have := hle j hwa
      rw [this] at h1
      exact Bool.noConfusion h1
lemma markov2_of_chain {C : Circuit} {tab p0 p1 p2 p3 : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf tab x)
    (hp0 : p0 < 64) (hp1 : p1 < 64) (hp2 : p2 < 64) (hp3 : p3 < 64)
    (h01 : p0 &&& p1 = p0) (h12 : p1 &&& p2 = p1) (h23 : p2 &&& p3 = p2)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (ht2 : tab.testBit p2 = true) (ht3 : tab.testBit p3 = false) :
    2 ≤ C.gates.countP jp := by
  by_contra hlt2
  rcases Nat.eq_or_lt_of_le (by omega : C.gates.countP jp ≤ 1) with h1 | h0
  · obtain ⟨pre,g,post,heq,hgn,hpre,hpost⟩ := y1 C.gates h1
    have hp_legal : FanInTwo ⟨pre,0⟩ := fun q hq => legal q (by rw [heq];simp [hq])
    have hq_legal : FanInTwo ⟨post,0⟩ := fun q hq => legal q (by rw [heq];simp [hq])
    let x := fun p => List.ofFn (j9 p)
    let preW := fun p => (⟨pre,0⟩ : Circuit).wires (x p)
    let gval := fun p => g.op.eval (g.inputs.map fun i => (preW p).getD i false)
    have wsplit : ∀ p,C.wires (x p) =
        (⟨post,C.output⟩ : Circuit).wires (preW p ++ [gval p]) := by
      intro p
      simp only [Circuit.wires,heq,List.foldl_append,List.foldl_cons]
      rfl
    have eval_bit : ∀ (p : Nat),p < 64 → (C.wires (x p)).getD C.output false = tab.testBit p := by
      intro p hp
      have := computes (j9 p)
      unfold Circuit.eval fOf at this
      rw [ks ⟨p,hp⟩] at this
      exact this
    have l01 : (preW p0).length = (preW p1).length := by dsimp only [preW,Circuit.wires];rw [u9,u9];simp [x]
    have l12 : (preW p1).length = (preW p2).length := by dsimp only [preW,Circuit.wires];rw [u9,u9];simp [x]
    have l23 : (preW p2).length = (preW p3).length := by dsimp only [preW,Circuit.wires];rw [u9,u9];simp [x]
    have mpre := q2 pre hp_legal hpre
    have mpost := q2 post hq_legal hpost
    have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
      fun i hi => um pre mpre (x p0) (x p1) (by simp [x]) (u8 hp1 h01) i hi
    have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
      fun i hi => um pre mpre (x p1) (x p2) (by simp [x]) (u8 hp2 h12) i hi
    have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
      fun i hi => um pre mpre (x p2) (x p3) (by simp [x]) (u8 hp3 h23) i hi
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        cases h2 : gval p2
        · rfl
        · have := x6 g hgn hpre12 h2
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        cases h3 : gval p3
        · rfl
        · have := x6 g hgn hpre23 h3
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
      have hstep23 := v3 l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply um post mpost (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3])
          (by simp [l23]) hstep23 C.output
        rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := x6 g hgn hpre01 hv1
      have hstep01 := v3 l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply um post mpost (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1])
          (by simp [l01]) hstep01 C.output
        rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  · have h1 := yy legal computes hp0 hp1 h01 ht0 ht1
    omega
lemma wg (gs : List Gate) :
    gs.countP (fun q => !jp q) + gs.countP jp = gs.length := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    cases hn : jp g <;> simp [List.countP_cons,hn,List.length_cons] <;> omega
def qf (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S,[],T => T ∈ S
  | S,(a,b,d) :: rest,T =>
    a ∈ S ∧ b ∈ S ∧ d < km u ∧ qf u Z (k2 u Z d a b :: S) rest T
def jg (u : Bool) (Z : Nat) : List Nat :=
  (varTabs.map (jt u Z)).filter (fun w => !jv u Z w)
def LowU (u : Bool) (Z tab L : Nat) : Prop :=
  ∀ (P : List (Nat × Nat × Nat)),
    qf u Z (jg u Z) P (jt u Z tab) → L ≤ P.length
lemma xx {m x : Nat} (hx : x &&& m = x) :
    kt m x = x ∨ kt m x = x ^^^ m := by
  unfold kt
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma yv {m x : Nat} (hm : m ≤ full64) (hx : x &&& m = x) :
    kt m (x ^^^ m) = kt m x := by
  have hlt : m < 2 ^ 64 := by rw [qw] at hm;omega
  have hxlt : x < 2 ^ 64 := by
    have hxm : x ≤ m := hx ▸ Nat.and_le_right
    omega
  have hxx : (x ^^^ m) ^^^ m = x := by
    apply Nat.eq_of_testBit_eq;intro p
    simp only [Nat.testBit_xor]
    cases x.testBit p <;> cases m.testBit p <;> rfl
  unfold kt
  dsimp only
  rw [hxx]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · have he : x = x ^^^ m := by omega
    rw [← he]
lemma xq {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) (hu : u = true) :
    jt u Z (w ^^^ full64) = jt u Z w := by
  subst hu
  unfold jt
  dsimp only [ite_true]
  have heq : (w ^^^ full64) &&& Z = (w &&& Z) ^^^ Z := by
    apply Nat.eq_of_testBit_eq;intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and,Nat.testBit_xor,yl hp]
      cases w.testBit p <;> cases Z.testBit p <;> rfl
    · have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
      have hZp : Z.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and,Nat.testBit_xor,hZp]
  rw [heq]
  exact yv hZ (by apply Nat.eq_of_testBit_eq;intro p;simp only [Nat.testBit_and];cases w.testBit p <;> cases Z.testBit p <;> rfl)
lemma xn {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) :
    jt u Z (w &&& full64) = jt u Z w := by
  have heq : (w &&& full64) &&& Z = w &&& Z := by
    apply Nat.eq_of_testBit_eq;intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and,ym hp]
    · have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
      have hZp : Z.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and,hZp]
  unfold jt;rw [heq]
def eqZ (u : Bool) (Z a b : Nat) : Bool :=
  let az := a &&& Z
  let bz := b &&& Z
  az == bz || (u && az == (bz ^^^ Z))
lemma v5 (a Z : Nat) : (a &&& Z) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq;intro p
  simp only [Nat.testBit_and];cases a.testBit p <;> cases Z.testBit p <;> rfl
lemma wu {Z Z1 a : Nat} (hsub : Z &&& Z1 = Z) : (a &&& Z1) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq;intro p
  have h1 := congrArg (fun n => n.testBit p) hsub
  simp only [Nat.testBit_and] at h1 ⊢
  cases hz : Z.testBit p <;> cases hz1 : Z1.testBit p <;> cases ha : a.testBit p <;> simp_all
lemma qy (u : Bool) (Z w : Nat) :
    jv u Z w = true ↔ (w &&& Z = 0) ∨ (w &&& Z = Z) := by
  unfold jv
  simp only [Bool.or_eq_true,beq_iff_eq]
lemma vu (u : Bool) {Z w : Nat} (hZ : Z ≤ full64) :
    jv u Z (jt u Z w) = jv u Z w := by
  cases u
  · simp [jt,jv,v5]
  · unfold jt;simp only [ite_true]
    rcases xx (v5 w Z) with hm | hm <;> rw [hm]
    · simp [jv,v5]
    · apply Bool.eq_iff_iff.mpr
      rw [qy,qy]
      have hx : ((w &&& Z) ^^^ Z) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq;intro p
        simp only [Nat.testBit_and,Nat.testBit_xor]
        cases w.testBit p <;> cases Z.testBit p <;> rfl
      rw [hx]
      have hxx : ∀ a b : Nat,(a ^^^ Z = b ↔ a = b ^^^ Z) := by
        intro a b
        constructor
        · intro h;rw [← h];apply Nat.eq_of_testBit_eq;intro p
          simp only [Nat.testBit_xor];cases a.testBit p <;> cases Z.testBit p <;> rfl
        · intro h;rw [h];apply Nat.eq_of_testBit_eq;intro p
          simp only [Nat.testBit_xor];cases b.testBit p <;> cases Z.testBit p <;> rfl
      have hz0 : 0 ^^^ Z = Z := by
        apply Nat.eq_of_testBit_eq;intro p;simp only [Nat.testBit_xor,Nat.zero_testBit];cases Z.testBit p <;> rfl
      have hzz : Z ^^^ Z = 0 := by
        apply Nat.eq_of_testBit_eq;intro p;simp only [Nat.testBit_xor,Nat.zero_testBit];cases Z.testBit p <;> rfl
      rw [hxx (w &&& Z) 0,hz0,hxx (w &&& Z) Z,hzz,or_comm]
lemma kv (u : Bool) {Z a b : Nat} (hZ : Z ≤ full64) :
    eqZ u Z a b = true ↔ jt u Z a = jt u Z b := by
  unfold eqZ jt
  cases u
  · simp only [Bool.false_and,Bool.or_false,beq_iff_eq,Bool.false_eq_true,ite_false]
  · simp only [Bool.true_and,Bool.or_eq_true,beq_iff_eq,ite_true]
    constructor
    · rintro (h | h)
      · rw [h]
      · rw [h];exact yv hZ (v5 b Z)
    · intro h
      have ha := xx (v5 a Z)
      have hb := xx (v5 b Z)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left;exact ha.symm.trans (h.trans hb)
      · right;exact ha.symm.trans (h.trans hb)
      · right
        have h1 : (a &&& Z) ^^^ Z = b &&& Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq;intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and,Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all
      · left
        have h1 : (a &&& Z) ^^^ Z = (b &&& Z) ^^^ Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq;intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and,Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all
lemma ul (u : Bool) {Z Z1 w : Nat} (hZ : Z ≤ full64) (hsub : Z &&& Z1 = Z) :
    jt u Z (jt u Z1 w) = jt u Z w := by
  cases u
  · unfold jt;simp only [Bool.false_eq_true,ite_false];exact wu hsub
  · unfold jt;simp only [ite_true]
    rcases xx (v5 w Z1) with hm | hm
    · rw [hm,wu hsub]
    · rw [hm]
      have heq : ((w &&& Z1) ^^^ Z1) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq;intro p
        have h1 := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and,Nat.testBit_xor] at h1 ⊢
        cases hw : w.testBit p <;> cases hz1 : Z1.testBit p <;> cases hz : Z.testBit p <;> simp_all
      rw [heq]
      exact yv hZ (v5 w Z)
lemma xu {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) :
    jt u Z (k2 u Z d a b) = k2 u Z d a b :=
  ul u hZ (Nat.and_self Z)
lemma wk {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < km u) :
    k2 u Z d a b = k2 u Z (jk u d) b a := by
  unfold k2 jt jk opU
  have heq : ∀ x y : Nat,(x &&& Z) = (y &&& Z) →
      (if u then kt Z (x &&& Z) else x &&& Z) =
        (if u then kt Z (y &&& Z) else y &&& Z) := fun _ _ h => by rw [h]
  apply heq
  apply Nat.eq_of_testBit_eq;intro p
  rcases Nat.lt_or_ge p 64 with hp | hp
  · cases hu : u <;> simp [km,hu] at hd ⊢
    · rcases Nat.lt_or_ge d 1 with h0 | h0
      · have : d = 0 := by omega
        subst this;simp [Nat.testBit_and,Bool.and_comm]
      · have : d = 1 := by omega
        subst this;simp [Nat.testBit_and,Nat.testBit_or,Bool.or_comm]
    · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [Nat.testBit_and,Nat.testBit_or,yl hp,Bool.and_comm,Bool.or_comm,Bool.and_left_comm]
  · have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
    have hZp : Z.testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
    simp [Nat.testBit_and,hZp]
lemma u5 (u : Bool) {d : Nat} (hd : d < km u) : jk u d < km u := by
  cases u <;> simp only [jk,km] at hd ⊢ <;> split_ifs at * <;> omega
def opB (u : Bool) (d : Nat) (a b : Bool) : Bool :=
  if d = 0 then a && b
  else if d = 1 then a || b
  else if !u then false
  else if d = 2 then a && !b
  else (!a) && b
def jz (fa fb : Bool) (d : Nat) : Nat :=
  if !fa && !fb then d
  else if !fa && fb then (if d = 0 then 2 else if d = 1 then 3 else if d = 2 then 0 else 1)
  else if fa && !fb then (if d = 0 then 3 else if d = 1 then 2 else if d = 2 then 1 else 0)
  else (if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2)
lemma kf (fa fb : Bool) (d : Fin 4) : jz fa fb d.val < 4 := by
  revert fa fb d;decide
lemma uk (d : Fin 4) (fa fb a b : Bool) :
    opB true d.val a b =
      (let v := opB true (jz fa fb d.val) (if fa then !a else a) (if fb then !b else b)
       if (!fa && fb && (d.val = 1 || d.val = 3)) || (fa && !fb && (d.val = 1 || d.val = 2)) ||
          (fa && fb && (d.val = 0 || d.val = 1)) then !v else v) := by
  revert d fa fb a b;decide
lemma v9 (u : Bool) (d : Fin 4) (ta : Bool) :
    d.val < km u →
      (∀ b,opB u d.val ta b = false) ∨
      (∀ b,opB u d.val ta b = true) ∨
      (∀ b,opB u d.val ta b = b) ∨
      (u = true ∧ ∀ b,opB u d.val ta b = !b) := by
  revert u d ta;decide
lemma w7 (u : Bool) (d a b p : Nat) (hp : p < 64) :
    (opU u d a b).testBit p = opB u d (a.testBit p) (b.testBit p) := by
  unfold opU opB
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · split_ifs with h0 h1 hu h2 <;> simp [Nat.testBit_and,Nat.testBit_or,yl hp,Nat.zero_testBit]
  · split_ifs with h0 h1 hu h2 <;> try omega
    · simp [Nat.zero_testBit]
    · simp [Nat.testBit_and,yl hp]
lemma zy {u : Bool} {Z Z1 d a b : Nat} (hZ : Z ≤ full64) (hZ1 : Z1 ≤ full64)
    (hsub : Z &&& Z1 = Z) (hd : d < km u) :
    ∃ d' < km u,k2 u Z d a b = k2 u Z d' (jt u Z1 a) (jt u Z1 b) := by
  have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
  have mask_bit : ∀ p,64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  cases u
  · refine ⟨d,hd,?_⟩
    show jt false Z (opU false d a b) = jt false Z (opU false d (jt false Z1 a) (jt false Z1 b))
    unfold jt;simp only [Bool.false_eq_true,↓reduceIte]
    have h01 : d = 0 ∨ d = 1 := by unfold km at hd;dsimp at hd;omega
    apply Nat.eq_of_testBit_eq;intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and,w7 false d a b p hp,
        w7 false d (a &&& Z1) (b &&& Z1) p hp]
      have hz := congrArg (fun n => n.testBit p) hsub
      simp only [Nat.testBit_and] at hz
      rcases h01 with rfl | rfl <;>
        (simp only [opB] at *;cases hpa : a.testBit p <;> cases hpb : b.testBit p <;>
          cases hpz : Z.testBit p <;> cases hpz1 : Z1.testBit p <;> simp_all)
    · simp [Nat.testBit_and,mask_bit p hp]
  · let a1 := jt true Z1 a
    let b1 := jt true Z1 b
    have ha : a1 &&& Z = a &&& Z ∨ a1 &&& Z = (a &&& Z) ^^^ Z := by
      rcases xx (v5 a Z1) with hm | hm
      · left;simpa [a1,jt,hm] using wu hsub
      · right
        have ha1 : a1 = (a &&& Z1) ^^^ Z1 := by simp [a1,jt,hm]
        apply Nat.eq_of_testBit_eq;intro p
        have hp1 := congrArg (fun n => n.testBit p) ha1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and,Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpa : a.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hb : b1 &&& Z = b &&& Z ∨ b1 &&& Z = (b &&& Z) ^^^ Z := by
      rcases xx (v5 b Z1) with hm | hm
      · left;simpa [b1,jt,hm] using wu hsub
      · right
        have hb1 : b1 = (b &&& Z1) ^^^ Z1 := by simp [b1,jt,hm]
        apply Nat.eq_of_testBit_eq;intro p
        have hp1 := congrArg (fun n => n.testBit p) hb1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and,Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpb : b.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hd4 : d < 4 := by simpa [km] using hd
    let fa := !(a1 &&& Z == a &&& Z)
    let fb := !(b1 &&& Z == b &&& Z)
    have hfa : ∀ p,Z.testBit p = true → a1.testBit p = if fa then !(a.testBit p) else a.testBit p := by
      intro p hZp
      rcases ha with h | h
      · have he : fa = false := by simp [fa,h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and,hZp,Bool.and_true] at hp
        simp [he,hp]
      · cases hfz : fa
        · have heq : a1 &&& Z = a &&& Z := by simpa [fa] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and,hZp,Bool.and_true] at hp;simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and,Nat.testBit_xor,hZp,Bool.and_true] at hp;simp [hp]
    have hfb : ∀ p,Z.testBit p = true → b1.testBit p = if fb then !(b.testBit p) else b.testBit p := by
      intro p hZp
      rcases hb with h | h
      · have he : fb = false := by simp [fb,h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and,hZp,Bool.and_true] at hp
        simp [he,hp]
      · cases hfz : fb
        · have heq : b1 &&& Z = b &&& Z := by simpa [fb] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and,hZp,Bool.and_true] at hp;simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and,Nat.testBit_xor,hZp,Bool.and_true] at hp;simp [hp]
    let d' := jz fa fb d
    have hd' : d' < km true := by simpa [km] using kf fa fb ⟨d,hd4⟩
    refine ⟨d',hd',?_⟩
    show jt true Z (opU true d a b) = jt true Z (opU true d' a1 b1)
    unfold jt;simp only [ite_true]
    let flipOut := (!fa && fb && (d = 1 || d = 3)) || (fa && !fb && (d = 1 || d = 2)) ||
      (fa && fb && (d = 0 || d = 1))
    have hraw : opU true d a b &&& Z =
        if flipOut then (opU true d' a1 b1 &&& Z) ^^^ Z else opU true d' a1 b1 &&& Z := by
      split_ifs with hf
      · apply Nat.eq_of_testBit_eq;intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and,Nat.testBit_xor,hZp]
          · have hsp := uk ⟨d,hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = true := hf
            dsimp only at hsp
            rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,hZp,Bool.and_true,Bool.and_true,
              w7 true d a b p hp,w7 true d' a1 b1 p hp,hfa p hZp,hfb p hZp]
            simpa [flipOut,d',hfl] using hsp
        · simp [Nat.testBit_and,Nat.testBit_xor,mask_bit p hp]
      · apply Nat.eq_of_testBit_eq;intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and,hZp]
          · have hsp := uk ⟨d,hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = false := by cases hc : flipOut <;> simp_all
            dsimp only at hsp
            rw [Nat.testBit_and,Nat.testBit_and,hZp,Bool.and_true,Bool.and_true,
              w7 true d a b p hp,w7 true d' a1 b1 p hp,hfa p hZp,hfb p hZp]
            simpa [flipOut,d',hfl] using hsp
        · simp [Nat.testBit_and,mask_bit p hp]
    rw [hraw]
    split_ifs
    · exact yv hZ (v5 (opU true d' a1 b1) Z)
    · rfl
lemma yg {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < km u)
    (ht : jv u Z a = true) :
    jv u Z (k2 u Z d a b) = true ∨
      eqZ u Z (k2 u Z d a b) a = true ∨
      eqZ u Z (k2 u Z d a b) b = true := by
  have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
  have mask_bit : ∀ p,64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  suffices hraw : jv u Z (opU u d a b) = true ∨
      eqZ u Z (opU u d a b) a = true ∨ eqZ u Z (opU u d a b) b = true by
    rcases hraw with h | h | h
    · left;simpa [k2,vu u hZ] using h
    · right;left;rw [kv u hZ] at h ⊢;unfold k2;rwa [ul u hZ (Nat.and_self Z)]
    · right;right;rw [kv u hZ] at h ⊢;unfold k2;rwa [ul u hZ (Nat.and_self Z)]
  have hd4 : d < 4 := by cases u <;> simp [km] at hd <;> omega
  rw [qy] at ht
  rcases ht with ha0 | haZ
  · rcases v9 u ⟨d,hd4⟩ false hd with h | h | h | ⟨hu,h⟩
    · left;rw [qy];left;apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and,Nat.zero_testBit,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),Bool.false_and,Nat.zero_testBit]
      · simp [Nat.testBit_and,mask_bit p hp]
    · left;rw [qy];right;apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and,Nat.zero_testBit,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),Bool.true_and,hZp]
      · simp [Nat.testBit_and,mask_bit p hp]
    · right;right;unfold eqZ;simp only [Bool.or_eq_true,beq_iff_eq];left
      apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and,Nat.zero_testBit,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),hZp,Bool.and_true]
      · simp [Nat.testBit_and,mask_bit p hp]
    · subst hu;right;right;unfold eqZ;simp only [Bool.true_and,Bool.or_eq_true,beq_iff_eq];right
      apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,Nat.testBit_xor,hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and,Nat.zero_testBit,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,w7 true d a b p hp,h0,h (b.testBit p),hZp,Bool.and_true,Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and,Nat.testBit_xor,mask_bit p hp]
  · rcases v9 u ⟨d,hd4⟩ true hd with h | h | h | ⟨hu,h⟩
    · left;rw [qy];left;apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),Bool.false_and,Nat.zero_testBit]
      · simp [Nat.testBit_and,mask_bit p hp]
    · left;rw [qy];right;apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),Bool.true_and,hZp]
      · simp [Nat.testBit_and,mask_bit p hp]
    · right;right;unfold eqZ;simp only [Bool.or_eq_true,beq_iff_eq];left
      apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,Nat.testBit_and,w7 u d a b p hp,h0,h (b.testBit p),hZp,Bool.and_true]
      · simp [Nat.testBit_and,mask_bit p hp]
    · subst hu;right;right;unfold eqZ;simp only [Bool.true_and,Bool.or_eq_true,beq_iff_eq];right
      apply Nat.eq_of_testBit_eq;intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and,Nat.testBit_xor,hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and,hZp,Bool.and_true] at h0
          rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,w7 true d a b p hp,h0,h (b.testBit p),hZp,Bool.and_true,Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and,Nat.testBit_xor,mask_bit p hp]
lemma y7 {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < km u)
    (ht : jv u Z a = true ∨ jv u Z b = true) :
    jv u Z (k2 u Z d a b) = true ∨
      eqZ u Z (k2 u Z d a b) a = true ∨
      eqZ u Z (k2 u Z d a b) b = true := by
  rcases ht with ha | hb
  · exact yg hZ hd ha
  · rw [wk hZ hd]
    rcases yg hZ (u5 u hd) hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
lemma z3 {u : Bool} {Z w : Nat} (hZ : Z ≤ full64)
    (hw : w ∈ varTabs) (hnt : !jv u Z w = true) :
    jt u Z w ∈ jg u Z := by
  unfold jg
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
  rw [Bool.not_eq_true'] at hnt ⊢
  rw [vu u hZ]
  exact hnt
lemma yk (u : Bool) (g : Gate) (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (hno : u = false → jp g = false)
    (ws S : List Nat) (hws : ∀ j,jv u full64 (ws.getD j 0) = true ∨ jt u full64 (ws.getD j 0) ∈ S) :
    (jv u full64 (vi g ws) = true) ∨
      (jt u full64 (vi g ws) ∈ S) ∨
      (jp g = false ∧ ∃ a ∈ S,∃ b ∈ S,∃ d < km u,
        jt u full64 (vi g ws) = k2 u full64 d a b) := by
  have hF : full64 ≤ full64 := Nat.le_refl _
  rcases hg with h | h | h
  · have hni : jp g = false := by simp [jp,h]
    cases hi0 : g.inputs with
    | nil =>
      left;simp [vi,h,hi0,jv]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : vi g ws = full64 &&& ws.getD i 0 := by simp [vi,h,hi0,hi1]
        have hn : jt u full64 (vi g ws) = jt u full64 (ws.getD i 0) := by
          rw [hr];unfold jt
          have ha : (full64 &&& ws.getD i 0) &&& full64 = ws.getD i 0 &&& full64 := by
            apply Nat.eq_of_testBit_eq;intro p
            rcases Nat.lt_or_ge p 64 with hp | hp
            · simp [Nat.testBit_and,qv p hp]
            · have hf64 : full64 < 2 ^ 64 := by rw [qw];omega
              have hfp : full64.testBit p = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
              simp [Nat.testBit_and,hfp]
          rw [ha]
        rcases hws i with ht | hm
        · left;rw [← vu u hF,hn,vu u hF];exact ht
        · right;left;rw [hn];exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0,hi1] at hlen;simp only [List.length_cons] at hlen;exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : vi g ws = (full64 &&& ws.getD i 0) &&& ws.getD j 0 := by
          simp [vi,h,hi0,hi1]
        have heq_raw : (vi g ws) &&& full64 = opU u 0 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr];unfold opU;simp only [ite_true]
          apply Nat.eq_of_testBit_eq;intro p
          rcases Nat.lt_or_ge p 64 with hp | hp
          · simp [Nat.testBit_and,qv p hp]
          · have hf64 : full64 < 2 ^ 64 := by rw [qw];omega
            have hfp : full64.testBit p = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
            simp [Nat.testBit_and,hfp]
        have hn_raw : jt u full64 (vi g ws) = k2 u full64 0 (ws.getD i 0) (ws.getD j 0) := by
          unfold k2 jt;rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases y7 hF (d := 0) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left;rw [← vu u hF,hn_raw];exact ht
          · rw [kv u hF,xu hF] at he;left;rw [← vu u hF,hn_raw,he,vu u hF];exact hti
          · rw [kv u hF,xu hF] at he
            rcases hws j with htj | hmj
            · left;rw [← vu u hF,hn_raw,he,vu u hF];exact htj
            · right;left;rw [hn_raw,he];exact hmj
        · rcases hws j with htj | hmj
          · rcases y7 hF (d := 0) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left;rw [← vu u hF,hn_raw];exact ht
            · rw [kv u hF,xu hF] at he;right;left;rw [hn_raw,he];exact hmi
            · rw [kv u hF,xu hF] at he;left;rw [← vu u hF,hn_raw,he,vu u hF];exact htj
          · obtain ⟨d',hd',hstp⟩ := zy (u := u) hF hF (Nat.and_self full64)
              (d := 0) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right;right;exact ⟨hni,_,hmi,_,hmj,d',hd',hn_raw.trans hstp⟩
  · have hni : jp g = false := by simp [jp,h]
    cases hi0 : g.inputs with
    | nil => left;simp [vi,h,hi0,jv]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : vi g ws = 0 ||| ws.getD i 0 := by simp [vi,h,hi0,hi1]
        have hn : jt u full64 (vi g ws) = jt u full64 (ws.getD i 0) := by
          rw [hr];simp [Nat.zero_or]
        rcases hws i with ht | hm
        · left;rw [← vu u hF,hn,vu u hF];exact ht
        · right;left;rw [hn];exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0,hi1] at hlen;simp only [List.length_cons] at hlen;exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : vi g ws = (0 ||| ws.getD i 0) ||| ws.getD j 0 := by
          simp [vi,h,hi0,hi1]
        have heq_raw : (vi g ws) &&& full64 = opU u 1 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr];unfold opU;simp [Nat.zero_or]
        have hn_raw : jt u full64 (vi g ws) = k2 u full64 1 (ws.getD i 0) (ws.getD j 0) := by
          unfold k2 jt;rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases y7 hF (d := 1) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left;rw [← vu u hF,hn_raw];exact ht
          · rw [kv u hF,xu hF] at he;left;rw [← vu u hF,hn_raw,he,vu u hF];exact hti
          · rw [kv u hF,xu hF] at he
            rcases hws j with htj | hmj
            · left;rw [← vu u hF,hn_raw,he,vu u hF];exact htj
            · right;left;rw [hn_raw,he];exact hmj
        · rcases hws j with htj | hmj
          · rcases y7 hF (d := 1) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left;rw [← vu u hF,hn_raw];exact ht
            · rw [kv u hF,xu hF] at he;right;left;rw [hn_raw,he];exact hmi
            · rw [kv u hF,xu hF] at he;left;rw [← vu u hF,hn_raw,he,vu u hF];exact htj
          · obtain ⟨d',hd',hstp⟩ := zy (u := u) hF hF (Nat.and_self full64)
              (d := 1) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right;right;exact ⟨hni,_,hmi,_,hmj,d',hd',hn_raw.trans hstp⟩
  · simp only [Set.mem_singleton_iff] at h
    have hu : u = true := by
      cases hu0 : u
      · have hn := hno hu0;simp [jp,h] at hn
      · rfl
    subst hu
    cases hi0 : g.inputs with
    | nil => left;simp [vi,h,hi0,jv]
    | cons j _ =>
      have hr : vi g ws = (ws.getD j 0) ^^^ full64 := by simp [vi,h,hi0]
      have hn : jt true full64 (vi g ws) = jt true full64 (ws.getD j 0) := by
        rw [hr];exact xq hF rfl
      rcases hws j with htj | hmj
      · left;rw [← vu true hF,hn,vu true hF];exact htj
      · right;left;rw [hn];exact hmj
def k3 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: k3 x ys
def qn (l : List Nat) : List Nat :=
  l.foldr k3 []
lemma vq {x z : Nat} {l : List Nat} : z ∈ k3 x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [k3]
  | cons y ys ih =>
    unfold k3
    split_ifs with h1 h2
    · simp
    · subst h2;simp
    · simp only [List.mem_cons,ih];tauto
lemma yj {x : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (k3 x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [k3]
  | cons y ys ih =>
    unfold k3
    split_ifs with h1 h2
    · refine List.Pairwise.cons ?_ hl
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact h1
      · exact Nat.lt_trans h1 (List.rel_of_pairwise_cons hl hzy)
    · exact hl
    · have hy := ih (List.pairwise_cons.mp hl).2
      refine List.Pairwise.cons ?_ hy
      intro z hz
      rw [vq] at hz
      rcases hz with rfl | hzy
      · omega
      · exact List.rel_of_pairwise_cons hl hzy
lemma x2 {l : List Nat} {x : Nat} : x ∈ qn l ↔ x ∈ l := by
  induction l with
  | nil => simp [qn]
  | cons y ys ih => simp only [qn,List.foldr_cons] at ih ⊢;rw [vq,ih];simp
lemma z6 (l : List Nat) : (qn l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [qn]
  | cons y ys ih => exact yj ih
def ur (u : Bool) (Z : Nat) : List Nat :=
  qn (jg u Z)
def u6 (S : List Nat) (a b c : Nat) (ka kb : Bool) : List Nat :=
  k3 c (S.filter (fun w => (w != a || ka) && (w != b || kb)))
lemma x5 {S : List Nat} {a b c x : Nat} {ka kb : Bool} :
    x ∈ u6 S a b c ka kb ↔
      x = c ∨ (x ∈ S ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  unfold u6
  rw [vq,List.mem_filter]
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq]
lemma z8 {S : List Nat} {a b c : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) : (u6 S a b c ka kb).Pairwise (· < ·) :=
  yj (hs.filter _)
def jo (S : List Nat) (Z : Nat) : Nat :=
  (S.filter (fun w => jv true Z w)).length
lemma zv {x : Nat} {l : List Nat} (hx : x ∉ l) :
    (k3 x l).length = l.length + 1 := by
  induction l with
  | nil => simp [k3]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold k3
    by_cases h1 : x < y
    · simp [h1]
    · simp [h1,hxy,ih hxys]
lemma yh {l : List Nat} (hl : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) hl
lemma zt {S : List Nat} (hs : S.Nodup) {a b : Nat} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (ka kb : Bool) :
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length =
      S.length - (if !ka then 1 else 0) - (if !kb then 1 else 0) ∧
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 ≥ S.length - 1 := by
  suffices ∀ (l : List Nat),l.Nodup →
      let flt := l.filter (fun w => (w != a || ka) && (w != b || kb))
      flt.length + (if !ka && a ∈ l then 1 else 0) + (if !kb && b ∈ l then 1 else 0) = l.length by
    have he := this S hs
    simp only [ha,hb,decide_true,Bool.and_true] at he
    cases ka <;> cases kb <;> simp at he ⊢ <;> omega
  intro l hnd
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxnd := List.nodup_cons.mp hnd
    have ihl := ih hxnd.2
    simp only [List.filter_cons,List.mem_cons]
    by_cases hxa : x = a
    · rcases hxa with rfl
      have hxb : x ≠ b := hab
      have hax : x ∉ xs := hxnd.1
      cases ka <;> simp [hxb,Ne.symm hxb,hax] at ihl ⊢ <;> omega
    · by_cases hxb : x = b
      · rcases hxb with rfl
        have hbx : x ∉ xs := hxnd.1
        cases kb <;> simp [hxa,Ne.symm hxa,hbx] at ihl ⊢ <;> omega
      · have hna : (x != a) = true := bne_iff_ne.mpr hxa
        have hnb : (x != b) = true := bne_iff_ne.mpr hxb
        simp only [hna,hnb,Bool.true_or,Bool.and_true,↓reduceIte,List.length_cons]
        simp only [hxa,Ne.symm hxa,hxb,Ne.symm hxb,false_or] at ihl ⊢
        omega
lemma yp {S : List Nat} (hs : S.Pairwise (· < ·))
    {a b c Z : Nat} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (ka kb : Bool) :
    jo (u6 S a b c ka kb) Z =
      jo S Z - (if !ka && jv true Z a then 1 else 0) -
        (if !kb && jv true Z b then 1 else 0) + (if jv true Z c then 1 else 0) := by
  have hnd := yh hs
  unfold jo u6
  have hcflt : c ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have hlen_ins : ∀ (l : List Nat),c ∉ l →
      ((k3 c l).filter (fun w => jv true Z w)).length =
        (l.filter (fun w => jv true Z w)).length + (if jv true Z c then 1 else 0) := by
    intro l hcl
    induction l with
    | nil => by_cases hcZ : jv true Z c = true <;> simp [k3,hcZ]
    | cons y ys ih =>
      have hcy : c ≠ y := fun h => hcl (h ▸ List.mem_cons_self)
      have hcys : c ∉ ys := fun h => hcl (List.mem_cons_of_mem _ h)
      by_cases h1 : c < y
      · simp only [k3,h1,↓reduceIte,List.filter_cons]
        cases hcZ : jv true Z c <;> cases hyZ : jv true Z y <;> simp [hcZ,hyZ] <;> omega
      · simp only [k3,h1,hcy,↓reduceIte,List.filter_cons]
        have ihl := ih hcys
        cases hcZ : jv true Z c <;> cases hyZ : jv true Z y <;> simp [hcZ,hyZ] at ihl ⊢ <;> omega
  have hbase : ∀ (l : List Nat),l.Nodup →
      let p := fun w => jv true Z w
      let l1 := (l.filter (fun w => (w != a || ka) && (w != b || kb))).filter p
      l1.length + (if !ka && p a && a ∈ l then 1 else 0) + (if !kb && p b && b ∈ l then 1 else 0) =
        (l.filter p).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hxnd := List.nodup_cons.mp hl
      have ihl := ih hxnd.2
      simp only [List.filter_cons,List.mem_cons]
      by_cases hxa : x = a
      · rcases hxa with rfl
        have hax : x ∉ xs := hxnd.1
        cases ka <;> cases hp : jv true Z x <;> simp [Nat.ne_of_lt hab,(Nat.ne_of_lt hab).symm,hax,hp] at ihl ⊢ <;> omega
      · by_cases hxb : x = b
        · rcases hxb with rfl
          have hbx : x ∉ xs := hxnd.1
          cases kb <;> cases hp : jv true Z x <;> simp [hxa,Ne.symm hxa,hbx,hp] at ihl ⊢ <;> omega
        · cases hp : jv true Z x <;> simp [hxa,Ne.symm hxa,hxb,Ne.symm hxb,hp] at ihl ⊢ <;> omega
  have hbS := hbase S hnd
  simp only [ha,hb,decide_true,Bool.and_true] at hbS
  rw [hlen_ins _ hcflt]
  cases hc1 : (!ka && jv true Z a) <;> cases hc2 : (!kb && jv true Z b) <;> cases hc3 : jv true Z c <;>
    simp [hc1,hc2,hc3] at hbS ⊢ <;> omega
def uc (u : Bool) (Z : Nat) (S : List Nat) (a b c : Nat) : Bool :=
  jv u Z a || jv u Z b || jv u Z c ||
    eqZ u Z c a || eqZ u Z c b || S.any (fun w => eqZ u Z c w)
def kc (u : Bool) (Z T : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat × Nat × Bool × Bool) → Prop
  | _,_,_,_,S,[] => S = [T]
  | lkOut,lkA,lkB,lkOp,S,(a,b,d,ka,kb) :: rest =>
    S.Pairwise (· < ·) ∧
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < km u ∧
    let c := k2 u Z d a b
    !jv u Z c = true ∧ c ∉ S ∧
    (lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
      lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) ∧
    kc u Z T c a b d (u6 S a b c ka kb) rest
lemma z4 {u : Bool} {Z T lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (h : kc u Z T lkOut lkA lkB lkOp S steps) :
    S.length - 1 ≤ steps.length := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil => simp [kc] at h;subst h;simp
  | cons st rest ih =>
    rcases st with ⟨a,b,d,ka,kb⟩
    rcases h with ⟨hs,ha,hb,hab,hd,hnt,hc,hpor,hrest⟩
    have ihr := ih hrest
    have hlf := (zt (yh hs) (Nat.ne_of_lt hab) ha hb ka kb).2
    have hcf : k2 u Z d a b ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
      fun h => hc (List.mem_filter.mp h).1
    have hlen : (u6 S a b (k2 u Z d a b) ka kb).length =
        (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
      zv hcf
    simp only [List.length_cons] at ihr ⊢
    omega
lemma zl {u : Bool} {Z a b d p q : Nat} (hZ : Z ≤ full64)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true) (hd : d < km u)
    (hpq : if u then (a.testBit p == a.testBit q) && (b.testBit p == b.testBit q)
           else (!(a.testBit p) || a.testBit q) && (!(b.testBit p) || b.testBit q)) :
    let c := k2 u Z d a b
    if u then c.testBit p == c.testBit q else !(c.testBit p) || c.testBit q := by
  have hp64 : p < 64 := by
    by_contra hc;have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ p)))
    rw [this] at hZp;exact Bool.noConfusion hZp
  have hq64 : q < 64 := by
    by_contra hc;have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ q)))
    rw [this] at hZq;exact Bool.noConfusion hZq
  unfold k2 jt
  cases hu : u <;> simp only [hu] at hpq hd ⊢
  · simp only [Bool.false_eq_true,ite_false,Nat.testBit_and,hZp,hZq,Bool.and_true,
      w7 false d a b p hp64,w7 false d a b q hq64]
    have h01 : d = 0 ∨ d = 1 := by simp [km,hu] at hd;omega
    rcases h01 with rfl | rfl <;> revert hpq <;> cases a.testBit p <;> cases a.testBit q <;>
      cases b.testBit p <;> cases b.testBit q <;> decide
  · simp only [ite_true]
    have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [km,hu] at hd;omega
    have hap : (opU true d a b).testBit p = (opU true d a b).testBit q := by
      rw [w7 true d a b p hp64,w7 true d a b q hq64]
      rcases h4 with rfl | rfl | rfl | rfl <;> revert hpq <;>
        cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> decide
    rcases xx (v5 (opU true d a b) Z) with hm | hm <;> rw [hm]
    · simp [Nat.testBit_and,hZp,hZq,hap]
    · simp [Nat.testBit_xor,Nat.testBit_and,hZp,hZq,hap]
lemma yd {u : Bool} {Z T tab p q lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hT : T = jt u Z tab)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false)
    (hpf : ko u S p q = true) :
    ¬ kc u Z T lkOut lkA lkB lkOp S steps := by
  intro hpor
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [kc] at hpor;subst hpor
    unfold ko at hpf
    cases hu : u
    · simp only [hu,List.all_cons,List.all_nil,Bool.and_true] at hpf
      have hb : T.testBit p = false ∨ T.testBit q = true := by
        cases h1 : T.testBit p <;> cases h2 : T.testBit q <;> simp_all
      unfold jt at hT;simp only [hu,Bool.false_eq_true,ite_false] at hT
      rw [hT,Nat.testBit_and,Nat.testBit_and,hZp,hZq,htp,htq] at hb
      simp at hb
    · simp only [hu,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq] at hpf
      unfold jt at hT;simp only [hu,ite_true] at hT
      rcases xx (v5 tab Z) with hm | hm <;> rw [hm] at hT
      · rw [hT,Nat.testBit_and,Nat.testBit_and,hZp,hZq,htp,htq] at hpf;simp at hpf
      · rw [hT,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,hZp,hZq,htp,htq] at hpf
        simp at hpf
  | cons st rest ih =>
    rcases st with ⟨a,b,d,ka,kb⟩
    rcases hpor with ⟨_,ha,hb,_,hd,_,_,_,hrest⟩
    apply ih _ hrest
    cases hu : u
    · simp only [ko,hu,Bool.false_eq_true,↓reduceIte,List.all_eq_true] at hpf ⊢
      intro x hx
      rw [x5] at hx
      rcases hx with rfl | ⟨hxS,_⟩
      · have hstep := zl hZ hZp hZq hd (by
          simp only [hu,Bool.false_eq_true,ite_false,Bool.and_eq_true];exact ⟨hpf a ha,hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS
    · simp only [ko,hu,↓reduceIte,List.all_eq_true] at hpf ⊢
      intro x hx
      rw [x5] at hx
      rcases hx with rfl | ⟨hxS,_⟩
      · have hstep := zl hZ hZp hZq hd (by
          simp only [hu,ite_true,Bool.and_eq_true];exact ⟨hpf a ha,hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS
def wo (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _,[] => 0
  | S,(a,b,d,ka,kb) :: rest =>
    let c := k2 u Z d a b
    (if uc u Zr S a b c then 0 else 1) +
      wo u Z Zr (u6 S a b c ka kb) rest
def xm (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _,[] => 0
  | S,(a,b,d,ka,kb) :: rest =>
    let c := k2 u Z d a b
    (if uc u Zr S a b c then 1 else 0) +
      xm u Z Zr (u6 S a b c ka kb) rest
lemma yf (u : Bool) (Z Zr : Nat) (S : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) :
    wo u Z Zr S steps + xm u Z Zr S steps = steps.length := by
  induction steps generalizing S with
  | nil => simp [wo,xm]
  | cons st rest ih =>
    rcases st with ⟨a,b,d,ka,kb⟩
    simp only [wo,xm,List.length_cons]
    have h := ih (u6 S a b (k2 u Z d a b) ka kb)
    cases uc u Zr S a b (k2 u Z d a b) <;> simp <;> omega
lemma zz {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hsubZ : Zr &&& Z = Zr)
    (hnt : !jv u Zr T = true)
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : kc u Z T lkOut lkA lkB lkOp S steps) :
    jo S Zr ≤ xm u Z Zr S steps := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [kc] at hpor;subst hpor
    have htr : jv true Zr T = false := by
      change (!jv true Zr T) = true at hnt
      cases h : jv true Zr T <;> simp_all
    simp [jo,xm,htr]
  | cons st rest ih =>
    rcases st with ⟨a,b,d,ka,kb⟩
    rcases hpor with ⟨hs,ha,hb,hab,hd,_,hc,_,hrest⟩
    have ihr := ih hrest
    have hzc := yp hs (Z := Zr) hab ha hb hc ka kb
    simp only [xm]
    cases htr : uc u Zr S a b (k2 u Z d a b)
    · have hta : jv u Zr a = false := by
        by_contra h
        have h1 : jv u Zr a = true := Bool.eq_true_of_not_eq_false h
        have htr1 : uc u Zr S a b (k2 u Z d a b) = true := by simp [uc,h1]
        rw [htr1] at htr;exact Bool.noConfusion htr
      have htb : jv u Zr b = false := by
        by_contra h
        have h1 : jv u Zr b = true := Bool.eq_true_of_not_eq_false h
        have htr1 : uc u Zr S a b (k2 u Z d a b) = true := by simp [uc,h1]
        rw [htr1] at htr;exact Bool.noConfusion htr
      have htc : jv u Zr (k2 u Z d a b) = false := by
        by_contra h
        have h1 : jv u Zr (k2 u Z d a b) = true := Bool.eq_true_of_not_eq_false h
        have htr1 : uc u Zr S a b (k2 u Z d a b) = true := by simp [uc,h1]
        rw [htr1] at htr;exact Bool.noConfusion htr
      have hta1 : jv true Zr a = false := by simpa [jv] using hta
      have htb1 : jv true Zr b = false := by simpa [jv] using htb
      have htc1 : jv true Zr (k2 u Z d a b) = false := by simpa [jv] using htc
      simp only [hta1,htb1,htc1,Bool.and_false,↓reduceIte,Nat.sub_zero,Nat.add_zero] at hzc
      omega
    · simp only [↓reduceIte]
      have hboth : jv true Zr a = true → jv true Zr b = true →
          jv true Zr (k2 u Z d a b) = true := by
        intro ha_tr hb_tr
        have ha_u : jv u Zr a = true := by simpa [jv] using ha_tr
        have hnorm : jt u Zr (k2 u Z d a b) = k2 u Zr d a b := by
          unfold k2;exact ul u hZr hsubZ
        have heq_u : jv true Zr (k2 u Z d a b) = jv u Zr (k2 u Zr d a b) := by
          change jv u Zr (k2 u Z d a b) = jv u Zr (k2 u Zr d a b)
          rw [← vu u hZr (w := k2 u Z d a b),hnorm]
        rw [heq_u]
        rcases y7 hZr hd (Or.inl ha_u) (b := b) with ht | he | he
        · exact ht
        · rw [kv u hZr,xu hZr] at he
          rw [he,vu u hZr];exact ha_u
        · rw [kv u hZr,xu hZr] at he
          rw [he,vu u hZr];simpa [jv] using hb_tr
      cases ha_t : jv true Zr a <;> cases hb_t : jv true Zr b <;>
        cases hc_t : jv true Zr (k2 u Z d a b)
      all_goals
        try (have hcc := hboth ha_t hb_t;rw [hcc] at hc_t;exact Bool.noConfusion hc_t)
      all_goals
        (cases ka <;> cases kb <;> simp [ha_t,hb_t,hc_t] at hzc <;> omega)
lemma zf {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hZ : Z ≤ full64) (hsubZ : Zr &&& Z = Zr)
    {S S_pool : List Nat} (hsub : ∀ w ∈ S,!jv u Zr w = true → jt u Zr w ∈ S_pool)
    {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : kc u Z T lkOut lkA lkB lkOp S steps)
    (hntT : !jv u Zr T = true) :
    ∃ P' : List (Nat × Nat × Nat),
      P'.length ≤ wo u Z Zr S steps ∧
      qf u Zr S_pool P' (jt u Zr T) := by
  induction steps generalizing lkOut lkA lkB lkOp S S_pool with
  | nil =>
    simp [kc] at hpor;subst hpor
    exact ⟨[],by simp [wo],hsub T List.mem_cons_self hntT⟩
  | cons st rest ih =>
    rcases st with ⟨a,b,d,ka,kb⟩
    rcases hpor with ⟨_,ha,hb,_,hd,_,_,_,hrest⟩
    let c := k2 u Z d a b
    have hc_norm : jt u Zr c = k2 u Zr d a b := by
      unfold c k2;exact ul u hZr hsubZ
    simp only [wo]
    cases htr : uc u Zr S a b c
    · simp only [Bool.false_eq_true,↓reduceIte]
      have hta : !jv u Zr a = true := by cases h : jv u Zr a <;> simp_all [uc]
      have htb : !jv u Zr b = true := by cases h : jv u Zr b <;> simp_all [uc]
      obtain ⟨d',hd',hstp⟩ := zy hZr hZr (Nat.and_self Zr) hd (a := a) (b := b)
      have hnc : jt u Zr c = k2 u Zr d' (jt u Zr a) (jt u Zr b) := hc_norm.trans hstp
      have haP : jt u Zr a ∈ S_pool := hsub a ha hta
      have hbP : jt u Zr b ∈ S_pool := hsub b hb htb
      obtain ⟨P',hPlen,hP⟩ := ih (S_pool := jt u Zr c :: S_pool) (by
        intro w hw hwnt
        rw [x5] at hw
        rcases hw with rfl | ⟨hwS,_⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub w hwS hwnt)) hrest
      refine ⟨(jt u Zr a,jt u Zr b,d') :: P',by simp;omega,⟨haP,hbP,hd',?_⟩⟩
      simpa [← hnc] using hP
    · simp only [↓reduceIte,Nat.zero_add]
      have hsame : ∀ w ∈ u6 S a b c ka kb,!jv u Zr w = true → jt u Zr w ∈ S_pool := by
        intro w hw hwnt
        rw [x5] at hw
        rcases hw with rfl | ⟨hwS,_⟩
        · unfold uc at htr
          simp only [Bool.or_eq_true,List.any_eq_true] at htr
          rcases htr with (((((ht | ht) | ht) | heq) | heq) | ⟨u1,hu1,heq⟩)
          · rcases y7 hZr hd (Or.inl ht) with hc0 | heq | heq
            · rw [← hc_norm,vu u hZr] at hc0;rw [hc0] at hwnt;exact absurd hwnt (by decide)
            · rw [kv u hZr,xu hZr] at heq
              rw [← hc_norm] at heq;rw [heq];apply hsub a ha
              rw [← vu u hZr (w := a),← heq,vu u hZr];exact hwnt
            · rw [kv u hZr,xu hZr] at heq
              rw [← hc_norm] at heq;rw [heq];apply hsub b hb
              rw [← vu u hZr (w := b),← heq,vu u hZr];exact hwnt
          · rcases y7 hZr hd (Or.inr ht) with hc0 | heq | heq
            · rw [← hc_norm,vu u hZr] at hc0;rw [hc0] at hwnt;exact absurd hwnt (by decide)
            · rw [kv u hZr,xu hZr] at heq
              rw [← hc_norm] at heq;rw [heq];apply hsub a ha
              rw [← vu u hZr (w := a),← heq,vu u hZr];exact hwnt
            · rw [kv u hZr,xu hZr] at heq
              rw [← hc_norm] at heq;rw [heq];apply hsub b hb
              rw [← vu u hZr (w := b),← heq,vu u hZr];exact hwnt
          · rw [ht] at hwnt;exact absurd hwnt (by decide)
          · rw [kv u hZr] at heq;rw [heq];apply hsub a ha
            rw [← vu u hZr,← heq,vu u hZr];exact hwnt
          · rw [kv u hZr] at heq;rw [heq];apply hsub b hb
            rw [← vu u hZr,← heq,vu u hZr];exact hwnt
          · rw [kv u hZr] at heq;rw [heq];apply hsub u1 hu1
            rw [← vu u hZr,← heq,vu u hZr];exact hwnt
        · exact hsub w hwS hwnt
      obtain ⟨P',hPlen,hP⟩ := ih hsame hrest
      exact ⟨P',by simpa [c] using hPlen,hP⟩
def q0 (g1 g2 : Nat × Nat × Nat) : Bool :=
  g1.1 < g2.1 || (g1.1 == g2.1 && (g1.2.1 < g2.2.1 || (g1.2.1 == g2.2.1 && g1.2.2 < g2.2.2)))
def qp (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S,[],T => T ∈ S
  | S,(a,b,d) :: rest,T =>
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < km u ∧
    let c := k2 u Z d a b
    !jv u Z c = true ∧ c ∉ S ∧ qp u Z (c :: S) rest T
lemma z7 {u : Bool} {Z : Nat} (hZ : Z ≤ full64) {S_orig S_clean : List Nat}
    (hS : ∀ w ∈ S_orig,jv u Z w = true ∨ w ∈ S_clean)
    (hS_norm : ∀ w ∈ S_clean,jt u Z w = w ∧ !jv u Z w = true)
    {P : List (Nat × Nat × Nat)} {T : Nat} (hntT : !jv u Z T = true) (hnT : jt u Z T = T)
    (hv : qf u Z S_orig P T) :
    ∃ P' : List (Nat × Nat × Nat),P'.length ≤ P.length ∧ qp u Z S_clean P' T := by
  induction P generalizing S_orig S_clean with
  | nil =>
    simp [qf] at hv
    rcases hS T hv with ht | hm
    · rw [ht] at hntT;exact absurd hntT (by decide)
    · exact ⟨[],Nat.le_refl _,hm⟩
  | cons st rest ih =>
    rcases st with ⟨a,b,d⟩
    rcases hv with ⟨ha,hb,hd,hrest⟩
    let c := k2 u Z d a b
    have hnorm_c : jt u Z c = c := xu hZ
    have skip_step : (jv u Z c = true ∨ c ∈ S_clean) →
        ∃ P',P'.length ≤ rest.length + 1 ∧ qp u Z S_clean P' T := by
      intro hc_skip
      have hS2 : ∀ w ∈ c :: S_orig,jv u Z w = true ∨ w ∈ S_clean := by
        intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hc_skip
        · exact hS w hw
      obtain ⟨P',hPlen,hP⟩ := ih hS2 hS_norm hrest
      exact ⟨P',Nat.le_succ_of_le hPlen,hP⟩
    rcases hS a ha with hta | haC
    · apply skip_step
      rcases y7 hZ hd (Or.inl hta) with htc | he | he
      · left;exact htc
      · rw [kv u hZ,hnorm_c] at he
        rcases hS a ha with hta2 | haC2
        · left;rw [he,vu u hZ];exact hta2
        · right;rw [he,(hS_norm a haC2).1];exact haC2
      · rw [kv u hZ,hnorm_c] at he
        rcases hS b hb with htb2 | hbC2
        · left;rw [he,vu u hZ];exact htb2
        · right;rw [he,(hS_norm b hbC2).1];exact hbC2
    · rcases hS b hb with htb | hbC
      · apply skip_step
        rcases y7 hZ hd (Or.inr htb) with htc | he | he
        · left;exact htc
        · right;rw [kv u hZ,hnorm_c] at he;rw [he,(hS_norm a haC).1];exact haC
        · rw [kv u hZ,hnorm_c] at he
          rcases hS b hb with htb2 | hbC2
          · left;rw [he,vu u hZ];exact htb2
          · right;rw [he,(hS_norm b hbC2).1];exact hbC2
      · by_cases hab_eq : a = b
        · subst hab_eq
          apply skip_step
          cases u
          · have h01 : d = 0 ∨ d = 1 := by unfold km at hd;dsimp at hd;omega
            rcases h01 with rfl | rfl
            · right;have he : c = jt false Z a := by
                unfold c k2 jt opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq;intro p;simp [Nat.testBit_and]
                simp [haeq]
              rw [he,(hS_norm a haC).1];exact haC
            · right;have he : c = jt false Z a := by
                unfold c k2 jt opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq;intro p;simp [Nat.testBit_and,Nat.testBit_or]
                simp [haeq]
              rw [he,(hS_norm a haC).1];exact haC
          · have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by unfold km at hd;dsimp at hd;omega
            rcases h4 with rfl | rfl | rfl | rfl
            · right;have he : c = jt true Z a := by
                unfold c k2 jt opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq;intro p;simp [Nat.testBit_and]
                simp [haeq]
              rw [he,(hS_norm a haC).1];exact haC
            · right;have he : c = jt true Z a := by
                unfold c k2 jt opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq;intro p;simp [Nat.testBit_and,Nat.testBit_or]
                simp [haeq]
              rw [he,(hS_norm a haC).1];exact haC
            · left
              have hz : opU true 2 a a &&& Z = 0 := by
                unfold opU;simp only [ite_true]
                apply Nat.eq_of_testBit_eq;intro p;rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and,yl hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and,hZp]
              have hm0 : kt Z 0 = 0 := by unfold kt;simp
              unfold c k2 jt jv;simp [hz,hm0]
            · left
              have hz : opU true 3 a a &&& Z = 0 := by
                unfold opU
                apply Nat.eq_of_testBit_eq;intro p;rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and,yl hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [qw] at hZ;omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and,hZp]
              have hm0 : kt Z 0 = 0 := by unfold kt;simp
              unfold c k2 jt jv;simp [hz,hm0]
        · cases htc : jv u Z c
          · by_cases hcm : c ∈ S_clean
            · exact skip_step (Or.inr hcm)
            · have hS2 : ∀ w ∈ c :: S_orig,jv u Z w = true ∨ w ∈ c :: S_clean := by
                intro w hw;simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · right;exact List.mem_cons_self
                · rcases hS w hw with ht | hm
                  · left;exact ht
                  · right;exact List.mem_cons_of_mem _ hm
              have hS2_norm : ∀ w ∈ c :: S_clean,jt u Z w = w ∧ !jv u Z w = true := by
                intro w hw;simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact ⟨hnorm_c,by simp [htc]⟩
                · exact hS_norm w hw
              obtain ⟨P',hPlen,hP⟩ := ih hS2 hS2_norm hrest
              rcases Nat.lt_or_ge a b with hab_lt | hab_gt
              · refine ⟨(a,b,d) :: P',Nat.succ_le_succ hPlen,haC,hbC,hab_lt,hd,by show !jv u Z c = true;simp [htc],hcm,hP⟩
              · have hba_lt : b < a := by omega
                have hfl : k2 u Z (jk u d) b a = c := (wk hZ hd).symm
                refine ⟨(b,a,jk u d) :: P',Nat.succ_le_succ hPlen,
                  hbC,haC,hba_lt,u5 u hd,by show !jv u Z (k2 u Z (jk u d) b a) = true;simp [hfl,htc],by simp [hfl,hcm],?_⟩
                simpa [hfl] using hP
          · exact skip_step (Or.inl htc)
def jq (w T : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => w == T
  | (a,b,_) :: rest => a == w || b == w || jq w T rest
def vt (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | (a,b,d) :: rest =>
    if rest.isEmpty then none
    else if !jq (k2 u Z d a b) T rest then some rest
    else (vt u Z T rest).map (fun r => (a,b,d) :: r)
def k9 (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (a,b,d) :: rest =>
    if k2 u Z d a b == T then [(a,b,d)] else (a,b,d) :: k9 u Z T rest
def kx (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => False
  | [(a,b,d)] => k2 u Z d a b = T
  | (a,b,d) :: rest => k2 u Z d a b ≠ T ∧ kx u Z T rest
lemma xy {u : Bool} {Z T : Nat} {S : List Nat} {P : List (Nat × Nat × Nat)}
    (hTS : T ∉ S) (hc : qp u Z S P T) :
    let Pc := k9 u Z T P
    Pc.length ≤ P.length ∧ qp u Z S Pc T ∧ kx u Z T Pc := by
  induction P generalizing S with
  | nil => simp [qp] at hc;exact absurd hc hTS
  | cons st rest ih =>
    rcases st with ⟨a,b,d⟩
    rcases hc with ⟨ha,hb,hab,hd,hnt,hcm,hrest⟩
    let c := k2 u Z d a b
    simp only [k9]
    by_cases hcT : (k2 u Z d a b == T) = true
    · have hcTeq : c = T := Nat.eq_of_beq_eq_true hcT
      simp only [hcT,↓reduceIte,List.length_singleton,kx]
      exact ⟨by simp,⟨ha,hb,hab,hd,hnt,hcm,hcTeq ▸ List.mem_cons_self⟩,hcTeq⟩
    · simp only [hcT,Bool.false_eq_true,↓reduceIte]
      have hcNe : c ≠ T := fun h => hcT (by simp [c,h])
      have hTS2 : T ∉ c :: S := by
        intro h;rcases List.mem_cons.mp h with rfl | h
        · exact hcNe rfl
        · exact hTS h
      obtain ⟨hl,hcl,hlt⟩ := ih hTS2 hrest
      refine ⟨Nat.succ_le_succ hl,⟨ha,hb,hab,hd,hnt,hcm,hcl⟩,?_⟩
      cases hcp : k9 u Z T rest with
      | nil => simp [hcp,kx] at hlt
      | cons _ _ => simp only [kx];rw [← hcp];exact ⟨hcNe,hlt⟩
lemma zm {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : qp u Z S P T) (hl : kx u Z T P) (hd1 : vt u Z T P = some P') :
    P'.length + 1 = P.length ∧ qp u Z S P' T ∧ kx u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [vt] at hd1
  | cons st rest ih =>
    rcases st with ⟨a,b,d⟩
    rcases hc with ⟨ha,hb,hab,hd,hnt,hcm,hrest⟩
    unfold vt at hd1
    split_ifs at hd1 with h1 h2
    · injection hd1 with hP'
      subst hP'
      have hl_rest : kx u Z T rest := by
        cases hrc : rest with
        | nil => simp [hrc] at h1
        | cons _ _ => rw [hrc] at hl;simp only [kx] at hl;exact hl.2
      suffices ∀ (P0 : List (Nat × Nat × Nat)) (S0 : List Nat) (x : Nat),
          x ∉ S0 → !jq x T P0 = true → qp u Z (x :: S0) P0 T →
          qp u Z S0 P0 T by
        exact ⟨rfl,this rest S (k2 u Z d a b) hcm h2 hrest,hl_rest⟩
      intro P0
      induction P0 with
      | nil =>
        intro S0 x hxs hnu hcl
        simp [jq] at hnu
        simp [qp] at hcl ⊢
        rcases hcl with rfl | h
        · exact absurd rfl hnu
        · exact h
      | cons g rs ihr =>
        intro S0 x hxs hnu hcl
        rcases g with ⟨ga,gb,gd⟩
        simp only [jq,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,beq_iff_eq,not_or] at hnu
        rcases hcl with ⟨hga,hgb,hgab,hgd,hgnt,hgc,hgr⟩
        simp only [List.mem_cons] at hga hgb
        have hx_ne_a : ga ≠ x := hnu.1.1
        have hx_ne_b : gb ≠ x := hnu.1.2
        have hsw : ∀ w,w ∈ k2 u Z gd ga gb :: x :: S0 ↔ w ∈ x :: k2 u Z gd ga gb :: S0 := by
          intro w;simp [List.mem_cons];tauto
        refine ⟨hga.resolve_left hx_ne_a,hgb.resolve_left hx_ne_b,hgab,hgd,hgnt,
          fun h => hgc (List.mem_cons_of_mem _ h),ihr (k2 u Z gd ga gb :: S0) x
          (fun h => by rcases List.mem_cons.mp h with he | he;exact hgc (he ▸ List.mem_cons_self);exact hxs he)
          (by simp [Bool.eq_false_iff.mpr hnu.2]) (by
            suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat),(∀ w,w ∈ A ↔ w ∈ B) →
                qp u Z A Q T → qp u Z B Q T from
              this rs _ _ hsw hgr
            intro Q
            induction Q with
            | nil => intro A B hAB hA;exact (hAB T).mp hA
            | cons q qs ihq =>
              rcases q with ⟨qa,qb,qd⟩
              intro A B hAB ⟨qaA,qbA,qab,qd',qnt,qcm,qr⟩
              exact ⟨(hAB qa).mp qaA,(hAB qb).mp qbA,qab,qd',qnt,
                fun h => qcm ((hAB _).mpr h),
                ihq _ _ (fun w => by simp [List.mem_cons,hAB w]) qr⟩)⟩
    · rcases hopt : vt u Z T rest with _ | r'
      · rw [hopt] at hd1;simp at hd1
      · rw [hopt] at hd1;injection hd1 with hP';subst hP'
        have hl_rest : kx u Z T rest := by
          cases hrc : rest with
          | nil => simp [hrc] at h1
          | cons _ _ => rw [hrc] at hl;simp only [kx] at hl;exact hl.2
        obtain ⟨hln,hrc,hrl⟩ := ih hrest hl_rest hopt
        have hr'_ne : r' ≠ [] := by
          intro he;subst he;simp [kx] at hrl
        refine ⟨by simp;omega,⟨ha,hb,hab,hd,hnt,hcm,hrc⟩,?_⟩
        cases hrc2 : r' with
        | nil => exact absurd hrc2 hr'_ne
        | cons _ _ =>
          rw [← hrc2];simp only [kx]
          refine ⟨?_,hrl⟩
          cases hrest2 : rest with
          | nil => simp [hrest2] at h1
          | cons _ _ => rw [hrest2] at hl;simp only [kx] at hl;exact hl.1
def y5 (u : Bool) (Z T : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0,P => P
  | n + 1,P => match vt u Z T P with | none => P | some P' => y5 u Z T n P'
lemma zn {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      P.length ≤ n → qp u Z S P T → kx u Z T P →
      let P' := y5 u Z T n P
      P'.length ≤ P.length ∧ qp u Z S P' T ∧ kx u Z T P' ∧ vt u Z T P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hlen hc hl
    have : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this;simp [kx] at hl
  | succ m ih =>
    intro P hlen hc hl
    simp only [y5]
    cases hopt : vt u Z T P with
    | none => exact ⟨Nat.le_refl _,hc,hl,hopt⟩
    | some P1 =>
      dsimp only
      obtain ⟨hln,hc1,hl1⟩ := zm hc hl hopt
      obtain ⟨hl2,hc2,hl2',hd2⟩ := ih P1 (by omega) hc1 hl1
      exact ⟨by omega,hc2,hl2',hd2⟩
def ku (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (a,b,d) :: rest => (rest = [] ∨ jq (k2 u Z d a b) T rest = true) ∧ ku u Z T rest
lemma ze {u : Bool} {Z T : Nat} (P : List (Nat × Nat × Nat))
    (h : vt u Z T P = none) : ku u Z T P := by
  induction P with
  | nil => simp [ku]
  | cons st rest ih =>
    rcases st with ⟨a,b,d⟩
    unfold vt at h
    split_ifs at h with h1 h2
    · exact ⟨Or.inl (List.isEmpty_iff.mp h1),ih (by simp [List.isEmpty_iff.mp h1,vt])⟩
    · have hrest_none : vt u Z T rest = none := by
        cases hopt : vt u Z T rest <;> simp_all
      exact ⟨Or.inr (by cases hv : jq (k2 u Z d a b) T rest <;> simp_all),ih hrest_none⟩
def q9 (u : Bool) (Z : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | [_] => none
  | g1 :: g2 :: rest =>
    let c1 := k2 u Z g1.2.2 g1.1 g1.2.1
    if g2.1 != c1 && g2.2.1 != c1 && q0 g2 g1 then
      some (g2 :: g1 :: rest)
    else
      (q9 u Z (g2 :: rest)).map (fun r => g1 :: r)
def qh (g : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | h :: hs => (if q0 h g then 1 else 0) + qh g hs
def kl : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | g :: gs => qh g gs + kl gs
lemma xf (P : List (Nat × Nat × Nat)) : kl P ≤ P.length * P.length := by
  have hi : ∀ g l,qh g l ≤ l.length := by
    intro g l;induction l with
    | nil => simp [qh]
    | cons x xs ih => simp [qh];split_ifs <;> omega
  induction P with
  | nil => simp [kl]
  | cons x xs ih =>
    simp only [kl,List.length_cons]
    have h1 := hi x xs
    nlinarith
lemma z1 (g x y : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) :
    qh g (x :: y :: l) = qh g (y :: x :: l) := by
  simp [qh];omega
lemma xi {g1 g2 : Nat × Nat × Nat} (h : q0 g2 g1 = true) :
    q0 g1 g2 = false := by
  unfold q0 at h ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,
    decide_eq_false_iff_not,not_lt]
  rcases h with h1 | ⟨heq1,h2 | ⟨heq2,h3⟩⟩
  · exact ⟨by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,Or.inr ⟨by omega,Or.inl (by omega)⟩⟩
  · exact ⟨by omega,Or.inr ⟨by omega,Or.inr (by omega)⟩⟩
lemma yi {u : Bool} {Z : Nat} {P P' : List (Nat × Nat × Nat)}
    (h : q9 u Z P = some P') : P'.length = P.length ∧ kl P' + 1 ≤ kl P := by
  induction P generalizing P' with
  | nil => simp [q9] at h
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [q9] at h
    | cons g2 rest =>
      unfold q9 at h
      dsimp only at h
      split_ifs at h with hcond
      · injection h with hP';subst hP'
        simp only [Bool.and_eq_true] at hcond
        have hsl : q0 g2 g1 = true := hcond.2
        have hn : q0 g1 g2 = false := xi hsl
        simp only [kl,qh,List.length_cons,hsl,hn,z1 g1]
        have : ∀ l,qh g1 (g2 :: l) = (if q0 g2 g1 then 1 else 0) + qh g1 l := fun _ => rfl
        simp [qh,hsl,hn]
        omega
      · cases hopt : q9 u Z (g2 :: rest) with
        | none => rw [hopt] at h;simp at h
        | some r2 =>
          rw [hopt] at h;injection h with hP';subst hP'
          obtain ⟨hl,hi⟩ := ih hopt
          have hinvs_perm : ∀ (x : Nat × Nat × Nat) (A B : List (Nat × Nat × Nat)),
              q9 u Z A = some B → qh x B = qh x A := by
            intro x A
            induction A with
            | nil => intro B hB;simp [q9] at hB
            | cons a1 ar ihA =>
              intro B hB
              cases ar with
              | nil => simp [q9] at hB
              | cons a2 as =>
                unfold q9 at hB
                dsimp only at hB
                split_ifs at hB
                · injection hB with hB';subst hB';exact (z1 x a1 a2 as).symm
                · cases hopt2 : q9 u Z (a2 :: as) with
                  | none => rw [hopt2] at hB;simp at hB
                  | some bs =>
                    rw [hopt2] at hB;injection hB with hB';subst hB'
                    simp only [qh,ihA bs hopt2]
          refine ⟨by simp [hl],?_⟩
          change qh g1 r2 + kl r2 + 1 ≤ qh g1 (g2 :: rest) + kl (g2 :: rest)
          rw [hinvs_perm g1 (g2 :: rest) r2 hopt]
          omega
lemma z9 {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : qp u Z S P T) (hl : kx u Z T P) (hau : ku u Z T P)
    (hs : q9 u Z P = some P') :
    qp u Z S P' T ∧ kx u Z T P' ∧ ku u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [q9] at hs
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [q9] at hs
    | cons g2 rest =>
      rcases g1 with ⟨a1,b1,d1⟩
      rcases g2 with ⟨a2,b2,d2⟩
      rcases hc with ⟨ha1,hb1,hab1,hd1,hnt1,hc1,ha2,hb2,hab2,hd2,hnt2,hc2,hrest⟩
      unfold q9 at hs
      dsimp only at hs
      split_ifs at hs with hcond
      · injection hs with hP';subst hP'
        simp only [Bool.and_eq_true,bne_iff_ne] at hcond
        have ha2_ne : a2 ≠ k2 u Z d1 a1 b1 := hcond.1.1
        have hb2_ne : b2 ≠ k2 u Z d1 a1 b1 := hcond.1.2
        simp only [List.mem_cons] at ha2 hb2 hc2
        have ha2S : a2 ∈ S := ha2.resolve_left ha2_ne
        have hb2S : b2 ∈ S := hb2.resolve_left hb2_ne
        have hc2_ne : k2 u Z d2 a2 b2 ≠ k2 u Z d1 a1 b1 := fun h => hc2 (Or.inl h)
        have hc2S : k2 u Z d2 a2 b2 ∉ S := fun h => hc2 (Or.inr h)
        have ha1_ne2 : a1 ≠ k2 u Z d2 a2 b2 := fun h => hc2S (h ▸ ha1)
        have hb1_ne2 : b1 ≠ k2 u Z d2 a2 b2 := fun h => hc2S (h ▸ hb1)
        have hc1_not : k2 u Z d1 a1 b1 ∉ k2 u Z d2 a2 b2 :: S := by
          intro h;rcases List.mem_cons.mp h with h | h
          · exact hc2_ne h.symm
          · exact hc1 h
        have hsw : ∀ w,w ∈ k2 u Z d1 a1 b1 :: k2 u Z d2 a2 b2 :: S ↔
            w ∈ k2 u Z d2 a2 b2 :: k2 u Z d1 a1 b1 :: S := by
          intro w;simp [List.mem_cons];tauto
        have hrest' : qp u Z (k2 u Z d1 a1 b1 :: k2 u Z d2 a2 b2 :: S) rest T := by
          suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat),(∀ w,w ∈ A ↔ w ∈ B) →
              qp u Z A Q T → qp u Z B Q T from
            this rest _ _ (fun w => (hsw w).symm) hrest
          intro Q;induction Q with
          | nil => intro A B hAB hA;exact (hAB T).mp hA
          | cons q qs ihq =>
            rcases q with ⟨qa,qb,qd⟩
            intro A B hAB ⟨qaA,qbA,qab,qd',qnt,qcm,qr⟩
            exact ⟨(hAB qa).mp qaA,(hAB qb).mp qbA,qab,qd',qnt,
              fun h => qcm ((hAB _).mpr h),
              ihq _ _ (fun w => by simp [List.mem_cons,hAB w]) qr⟩
        have hrest_ne : rest ≠ [] := by
          intro hr_eq;subst hr_eq
          rcases hau.1 with he | hu
          · simp at he
          · simp [jq] at hu
            rcases hu with (h | h) | h
            · exact ha2_ne h
            · exact hb2_ne h
            · exact hl.1 h
        have hl1 : k2 u Z d1 a1 b1 ≠ T := hl.1
        have hl2 : k2 u Z d2 a2 b2 ≠ T := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl;exact hl.2.1
        have hlr : kx u Z T rest := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl;exact hl.2.2
        have hlt_new : kx u Z T ((a2,b2,d2) :: (a1,b1,d1) :: rest) := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => simp only [kx];rw [← hrc];exact ⟨hl2,hl1,hlr⟩
        have hau1 : jq (k2 u Z d1 a1 b1) T rest = true := by
          rcases hau.1 with he | hu
          · cases he
          · simp only [jq,Bool.or_eq_true,beq_iff_eq] at hu
            rcases hu with (h | h) | h
            · exact absurd h ha2_ne
            · exact absurd h hb2_ne
            · exact h
        have hau2 : jq (k2 u Z d2 a2 b2) T ((a1,b1,d1) :: rest) = true := by
          rcases hau.2.1 with he | hu
          · exact absurd he hrest_ne
          · simp only [jq,Bool.or_eq_true,beq_iff_eq]
            exact Or.inr hu
        refine ⟨⟨ha2S,hb2S,hab2,hd2,hnt2,hc2S,
          List.mem_cons_of_mem _ ha1,List.mem_cons_of_mem _ hb1,hab1,hd1,hnt1,hc1_not,hrest'⟩,
          hlt_new,⟨Or.inr hau2,⟨Or.inr hau1,hau.2.2⟩⟩⟩
      · cases hopt : q9 u Z ((a2,b2,d2) :: rest) with
        | none => rw [hopt] at hs;simp at hs
        | some r2 =>
          rw [hopt] at hs;injection hs with hP';subst hP'
          have hl2 : kx u Z T ((a2,b2,d2) :: rest) := hl.2
          obtain ⟨hc2',hl2',hau2'⟩ := ih ⟨ha2,hb2,hab2,hd2,hnt2,hc2,hrest⟩ hl2 hau.2 hopt
          have hc_eq_len := (yi hopt).1
          have hr2_ne : r2 ≠ [] := by intro he;rw [he] at hc_eq_len;simp at hc_eq_len
          have hau1_new : jq (k2 u Z d1 a1 b1) T r2 = true := by
            suffices ∀ A B,q9 u Z A = some B → ∀ x,jq x T A = jq x T B by
              rcases hau.1 with he | hu
              · cases he
              · rw [← this _ _ hopt];exact hu
            intro A
            induction A with
            | nil => intro B hB;simp [q9] at hB
            | cons u1 us ihA =>
              intro B hB x
              cases us with
              | nil => simp [q9] at hB
              | cons u2 vs =>
                rcases u1 with ⟨u1a,u1b,u1d⟩
                rcases u2 with ⟨u2a,u2b,u2d⟩
                unfold q9 at hB;dsimp only at hB
                split_ifs at hB
                · injection hB with hB';subst hB'
                  apply Bool.eq_iff_iff.mpr;simp only [jq,Bool.or_eq_true];tauto
                · cases ho : q9 u Z ((u2a,u2b,u2d) :: vs) with
                  | none => rw [ho] at hB;simp at hB
                  | some bs =>
                    rw [ho] at hB;injection hB with hB';subst hB'
                    change (u1a == x || u1b == x || jq x T ((u2a,u2b,u2d) :: vs)) =
                      (u1a == x || u1b == x || jq x T bs)
                    rw [ihA bs ho x]
          refine ⟨⟨ha1,hb1,hab1,hd1,hnt1,hc1,hc2'⟩,?_,⟨Or.inr hau1_new,hau2'⟩⟩
          cases hr2c : r2 with
          | nil => exact absurd hr2c hr2_ne
          | cons _ _ => rw [← hr2c];simp only [kx];exact ⟨hl.1,hl2'⟩
def vf (u : Bool) (Z : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0,P => P
  | n + 1,P => match q9 u Z P with | none => P | some P' => vf u Z n P'
lemma yt {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      kl P ≤ n → qp u Z S P T → kx u Z T P → ku u Z T P →
      let P' := vf u Z n P
      P'.length = P.length ∧ qp u Z S P' T ∧ kx u Z T P' ∧ ku u Z T P' ∧ q9 u Z P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hi hc hl hau
    have h0 : kl P = 0 := Nat.le_zero.mp hi
    have hn : q9 u Z P = none := by
      cases hopt : q9 u Z P with
      | none => rfl
      | some P1 =>
        have := (yi hopt).2
        omega
    exact ⟨rfl,hc,hl,hau,hn⟩
  | succ m ih =>
    intro P hi hc hl hau
    simp only [vf]
    cases hopt : q9 u Z P with
    | none => exact ⟨rfl,hc,hl,hau,hopt⟩
    | some P1 =>
      obtain ⟨hln,hi1⟩ := yi hopt
      obtain ⟨hc1,hl1,hau1⟩ := z9 hc hl hau hopt
      obtain ⟨hl2,hc2,hl2',hau2,hn2⟩ := ih P1 (by omega) hc1 hl1 hau1
      exact ⟨hl2.trans hln,hc2,hl2',hau2,hn2⟩
lemma zg {a b : List Nat} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : ∀ x,x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases b with
    | nil => exact absurd ((h x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      have hx_ne : x ∉ xs := fun hm => Nat.lt_irrefl x (List.rel_of_pairwise_cons ha hm)
      have hy_ne : y ∉ ys := fun hm => Nat.lt_irrefl y (List.rel_of_pairwise_cons hb hm)
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxs
        · rfl
        · have hyx : y ∈ x :: xs := (h y).mpr List.mem_cons_self
          rcases List.mem_cons.mp hyx with h1 | h2
          · exact h1.symm
          · have hlt1 := List.rel_of_pairwise_cons hb hxs
            have hlt2 := List.rel_of_pairwise_cons ha h2
            omega
      subst hxy
      congr 1
      apply ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      intro z
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor <;> intro hm
      · rcases hz.mp (Or.inr hm) with rfl | hy
        · exact absurd hm hx_ne
        · exact hy
      · rcases hz.mpr (Or.inr hm) with rfl | hx
        · exact absurd hm hy_ne
        · exact hx
lemma zp {a1 b1 d1 a2 b2 d2 : Nat}
    (hne : ¬ (a1 = a2 ∧ b1 = b2 ∧ d1 = d2))
    (hns : q0 (a2,b2,d2) (a1,b1,d1) = false) :
    q0 (a1,b1,d1) (a2,b2,d2) = true := by
  unfold q0 at hns ⊢
  simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,
    decide_eq_false_iff_not,not_lt] at hns
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rcases Nat.lt_or_eq_of_le hns.1 with h1 | h1
  · exact Or.inl h1
  · right;refine ⟨h1,?_⟩
    have hns2 : a2 ≠ a1 ∨ b1 ≤ b2 ∧ (b2 ≠ b1 ∨ d1 ≤ d2) := by
      rcases hns.2 with hn | ⟨hbe,hn2⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hbe,hn2⟩
    rcases hns2 with hn | ⟨hble,hrest⟩
    · exact absurd h1.symm hn
    · rcases Nat.lt_or_eq_of_le hble with hb | hb
      · exact Or.inl hb
      · right;refine ⟨hb,?_⟩
        rcases hrest with hn | hdle
        · exact absurd hb.symm hn
        · omega
lemma zu {u : Bool} {Z T : Nat} :
    ∀ {P : List (Nat × Nat × Nat)} {S_pool : List Nat} (lkOut lkA lkB lkOp : Nat),
      S_pool.Pairwise (· < ·) → T ∉ S_pool →
      qp u Z S_pool P T → kx u Z T P → ku u Z T P →
      q9 u Z P = none →
      (P = [] ∨ lkOut = 0 ∨
        match P with
        | [] => True
        | (a,b,d) :: _ => lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
            lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) →
      ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀ = S_pool.filter (fun w => jq w T P) ∧
        kc u Z T lkOut lkA lkB lkOp S₀ steps ∧ steps.length = P.length := by
  intro P
  induction P with
  | nil =>
    intro S_pool _ _ _ _ _ _ hc hl _ _ _
    simp [kx] at hl
  | cons st rest ih =>
    intro S_pool lkOut lkA lkB lkOp hSpw hTS hc hl hau hp hlk
    rcases st with ⟨a,b,d⟩
    rcases hc with ⟨ha,hb,hab,hd,hnt,hcm,hrest⟩
    let c := k2 u Z d a b
    let S₀ := S_pool.filter (fun w => jq w T ((a,b,d) :: rest))
    have hS0_pw : S₀.Pairwise (· < ·) := hSpw.filter _
    have haS0 : a ∈ S₀ := List.mem_filter.mpr ⟨ha,by simp [jq]⟩
    have hbS0 : b ∈ S₀ := List.mem_filter.mpr ⟨hb,by simp [jq]⟩
    have hcS0 : c ∉ S₀ := fun h => hcm (List.mem_filter.mp h).1
    have hpor_now : lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
        lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d))) := by
      rcases hlk with h | h | h
      · cases h
      · exact Or.inl h
      · exact h
    let ka := jq a T rest
    let kb := jq b T rest
    cases hrc : rest with
    | nil =>
      subst hrc
      have hcT : c = T := hl
      have hka_f : ka = false := by
        simp only [ka,jq,beq_eq_false_iff_ne]
        intro heq;subst heq;exact hTS ha
      have hkb_f : kb = false := by
        simp only [kb,jq,beq_eq_false_iff_ne]
        intro heq;subst heq;exact hTS hb
      have hnxt_eq : u6 S₀ a b c ka kb = [T] := by
        apply zg (z8 hS0_pw) (List.pairwise_singleton _ _)
        intro x
        rw [x5,List.mem_singleton]
        constructor
        · rintro (rfl | ⟨hx,h1,h2⟩)
          · exact hcT
          · have hx_used := (List.mem_filter.mp hx).2
            simp only [jq,Bool.or_eq_true,beq_iff_eq] at hx_used
            rcases hx_used with (rfl | rfl) | rfl
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hka_f;cases hka_f
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hkb_f;cases hkb_f
            · exact rfl
        · intro rfl;left;exact hcT.symm
      refine ⟨S₀,[(a,b,d,ka,kb)],rfl,?_,by simp⟩
      refine ⟨hS0_pw,haS0,hbS0,hab,hd,hnt,hcS0,hpor_now,?_⟩
      simpa [kc,c,hnxt_eq]
    | cons g2 rest2 =>
      subst hrc
      rcases g2 with ⟨a2,b2,d2⟩
      have hl_rest : kx u Z T ((a2,b2,d2) :: rest2) := hl.2
      have hrest_por : q9 u Z ((a2,b2,d2) :: rest2) = none := by
        unfold q9 at hp;dsimp only at hp
        split_ifs at hp
        cases hopt : q9 u Z ((a2,b2,d2) :: rest2) <;> simp_all
      have hcond2 : a2 = c ∨ b2 = c ∨
          (a < a2 ∨ (a = a2 ∧ (b < b2 ∨ (b = b2 ∧ d < d2)))) := by
        unfold q9 at hp;dsimp only at hp
        split_ifs at hp with hcond
        have hnot : ¬ (a2 ≠ c ∧ b2 ≠ c ∧ q0 (a2,b2,d2) (a,b,d) = true) := by
          intro hh
          have : (a2 != c && b2 != c && q0 (a2,b2,d2) (a,b,d)) = true := by
            simp [hh.1,hh.2.1,hh.2.2]
          exact hcond this
        by_cases ha2c : a2 = c
        · exact Or.inl ha2c
        · by_cases hb2c : b2 = c
          · exact Or.inr (Or.inl hb2c)
          · right;right
            have hns : q0 (a2,b2,d2) (a,b,d) = false := by
              cases hst : q0 (a2,b2,d2) (a,b,d)
              · rfl
              · exact absurd ⟨ha2c,hb2c,hst⟩ hnot
            have hne : ¬ (a = a2 ∧ b = b2 ∧ d = d2) := by
              rintro ⟨rfl,rfl,rfl⟩
              exact hrest.2.2.2.2.2.1 List.mem_cons_self
            have hsl := zp hne hns
            unfold q0 at hsl
            simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hsl
            exact hsl
      let S1 := k3 c S_pool
      have hS1_pw : S1.Pairwise (· < ·) := yj hSpw
      have hTS1 : T ∉ S1 := by
        intro hm;rw [vq] at hm
        rcases hm with rfl | h
        · exact hl.1 rfl
        · exact hTS h
      have hsw : ∀ w,w ∈ c :: S_pool ↔ w ∈ S1 := fun w => by rw [vq,List.mem_cons]
      have hrest_clean : qp u Z S1 ((a2,b2,d2) :: rest2) T := by
        suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat),(∀ w,w ∈ A ↔ w ∈ B) →
            qp u Z A Q T → qp u Z B Q T from
          this _ _ _ hsw hrest
        intro Q;induction Q with
        | nil => intro A B hAB hA;exact (hAB T).mp hA
        | cons q qs ihq =>
          rcases q with ⟨qa,qb,qd⟩
          intro A B hAB ⟨qaA,qbA,qab,qd',qnt,qcm,qr⟩
          exact ⟨(hAB qa).mp qaA,(hAB qb).mp qbA,qab,qd',qnt,
            fun h => qcm ((hAB _).mpr h),
            ihq _ _ (fun w => by simp [List.mem_cons,hAB w]) qr⟩
      obtain ⟨S1',steps',hS1'_eq,hpor',hslen'⟩ := ih c a b d hS1_pw hTS1 hrest_clean hl_rest hau.2 hrest_por
        (Or.inr (Or.inr (by dsimp only;exact Or.inr hcond2)))
      have hnxt_eq : u6 S₀ a b c ka kb = S1' := by
        rw [hS1'_eq]
        apply zg (z8 hS0_pw) (hS1_pw.filter _)
        intro x
        dsimp only [S1]
        rw [x5];rw [List.mem_filter];rw [List.mem_filter,vq]
        simp only [jq,Bool.or_eq_true,beq_iff_eq]
        constructor
        · rintro (rfl | ⟨hx,h1,h2⟩)
          · refine ⟨Or.inl rfl,?_⟩
            rcases hau.1 with he | hu
            · contradiction
            · simpa [jq] using hu
          · rcases hx with ⟨hxP,hxU⟩
            refine ⟨Or.inr hxP,?_⟩
            rcases hxU with (rfl | rfl) | hrem
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · simpa [ka,jq] using hk
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · simpa [kb,jq] using hk
            · exact hrem
        · rintro ⟨rfl | hxP,hxU⟩
          · left;rfl
          · right
            have hxa : x ≠ a ∨ ka = true := by
              by_cases he : x = a
              · subst he;right;simpa [ka,jq] using hxU
              · left;exact he
            have hxb : x ≠ b ∨ kb = true := by
              by_cases he : x = b
              · subst he;right;simpa [kb,jq] using hxU
              · left;exact he
            exact ⟨⟨hxP,Or.inr hxU⟩,hxa,hxb⟩
      refine ⟨S₀,(a,b,d,ka,kb) :: steps',rfl,?_,by simp [hslen']⟩
      refine ⟨hS0_pw,haS0,hbS0,hab,hd,hnt,hcS0,hpor_now,?_⟩
      simpa [c,hnxt_eq] using hpor'
lemma zj {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    (hnt : !jv u Z tab = true) (hTnot : jt u Z tab ∉ ur u Z)
    {P : List (Nat × Nat × Nat)} (hv : qf u Z (jg u Z) P (jt u Z tab)) :
    ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
      (∀ w ∈ S₀,w ∈ ur u Z) ∧ S₀.Pairwise (· < ·) ∧
      kc u Z (jt u Z tab) 0 0 0 0 S₀ steps ∧ steps.length ≤ P.length := by
  let ZV := ur u Z
  let T := jt u Z tab
  have hS : ∀ w ∈ jg u Z,jv u Z w = true ∨ w ∈ ZV := fun w hw => Or.inr (x2.mpr hw)
  have hS_norm : ∀ w ∈ ZV,jt u Z w = w ∧ !jv u Z w = true := by
    intro w hw
    have hwv := x2.mp hw
    unfold jg at hwv
    rw [List.mem_filter,List.mem_map] at hwv
    rcases hwv with ⟨⟨x,_,rfl⟩,hntw⟩
    exact ⟨ul u hZ (Nat.and_self Z),hntw⟩
  have hnT : jt u Z T = T := ul u hZ (Nat.and_self Z)
  have hntT : !jv u Z T = true := by simpa [T,vu u hZ] using hnt
  obtain ⟨P1,hPlen1,hc1⟩ := z7 hZ hS hS_norm hntT hnT hv
  obtain ⟨hPlen2,hc2,hl2⟩ := xy hTnot hc1
  let P2 := k9 u Z T P1
  have hPr := zn P2.length P2 (Nat.le_refl _) hc2 hl2
  let P3 := y5 u Z T P2.length P2
  have hau3 := ze P3 hPr.2.2.2
  have hPs := yt (P3.length * P3.length) P3 (xf P3) hPr.2.1 hPr.2.2.1 hau3
  let P4 := vf u Z (P3.length * P3.length) P3
  obtain ⟨S₀,steps,hS0_eq,hpor,hslen⟩ := zu 0 0 0 0
    (z6 (jg u Z)) hTnot hPs.2.1 hPs.2.2.1 hPs.2.2.2.1 hPs.2.2.2.2 (Or.inr (Or.inl rfl))
  have hS0pw : S₀.Pairwise (· < ·) := by rw [hS0_eq];exact (z6 (jg u Z)).filter _
  have hS0mem : ∀ w ∈ S₀,w ∈ ZV := fun w hw => by rw [hS0_eq] at hw;exact (List.mem_filter.mp hw).1
  have hl1 : P4.length = P3.length := hPs.1
  have hl2_len : P3.length ≤ P2.length := hPr.1
  have hPlen2' : P2.length ≤ P1.length := hPlen2
  have hslen' : steps.length = P4.length := hslen
  exact ⟨S₀,steps,hS0mem,hS0pw,hpor,by omega⟩
def qx (Z p acc : Nat) : List Nat → Bool
  | [] => acc == 0
  | w :: ws =>
    let acc1 := acc &&& (if w.testBit p then w else w ^^^ Z)
    if acc1 == 0 then true else qx Z p acc1 ws
def jx (Z mask : Nat) (S : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => qx Z p mask S && jx Z mask S ps
def uw (p ju acc : Nat) : List Nat → Bool
  | [] => (acc &&& ju) == 0
  | w :: ws =>
    let acc1 := if w.testBit p then acc &&& w else acc
    if (acc1 &&& ju) == 0 then true else uw p ju acc1 ws
def jr (Z ju : Nat) (S : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => uw p ju Z S && jr Z ju S ps
def k0 (u : Bool) (Z mask : Nat) (S pts : List Nat) : Bool :=
  if u then jx Z mask S pts else jr Z mask S pts
def qm (u flip : Bool) (Z tab mask : Nat) (pts : List Nat) : Bool :=
  (mask ≤ full64) &&
  if u && flip then
    (mask == tab &&& Z) && pts.all (fun p => p < 64 && Z.testBit p && !(tab.testBit p))
  else
    (mask == (tab ^^^ full64) &&& Z) && pts.all (fun p => p < 64 && Z.testBit p && tab.testBit p)
lemma y8 {a : Nat} (ha0 : a ≠ 0) (ha64 : a ≤ full64) :
    ∃ q < 64,a.testBit q = true := by
  by_contra hnone
  push_neg at hnone
  have h64 : full64 < 2 ^ 64 := by decide
  have ha_lt : a < 2 ^ 64 := by omega
  have heq : a = 0 := Nat.eq_of_testBit_eq fun q => by
    rcases Nat.lt_or_ge q 64 with hq | hq
    · have := hnone q hq
      cases hb : a.testBit q <;> simp_all
    · have h0 : a < 2 ^ q := Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hq)
      simp [Nat.testBit_lt_two_pow h0]
  exact ha0 heq
lemma y9 {Z p : Nat} :
    ∀ (ws : List Nat) (acc : Nat),acc ≤ full64 → qx Z p acc ws = false →
      ∃ q < 64,acc.testBit q = true ∧ (Z.testBit q = true → ∀ w ∈ ws,w.testBit q = w.testBit p) := by
  intro ws
  induction ws with
  | nil =>
    intro acc ha hf
    simp only [qx,beq_eq_false_iff_ne] at hf
    obtain ⟨q,hq,hbq⟩ := y8 hf ha
    exact ⟨q,hq,hbq,fun _ _ hw => by simp at hw⟩
  | cons w ws ih =>
    intro acc ha hf
    unfold qx at hf;dsimp only at hf
    let acc1 := acc &&& (if w.testBit p then w else w ^^^ Z)
    by_cases h0 : (acc1 == 0) = true
    · simp [acc1,h0] at hf
    · simp only [acc1,h0,↓reduceIte] at hf
      have hle1 : acc1 ≤ full64 := Nat.le_trans Nat.and_le_left ha
      obtain ⟨q,hq,hbq,hrest⟩ := ih acc1 hle1 hf
      dsimp only [acc1] at hbq
      rw [Nat.testBit_and] at hbq
      simp only [Bool.and_eq_true] at hbq
      refine ⟨q,hq,hbq.1,fun hZq u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu_ws
      · have h2 := hbq.2
        by_cases hwp : u.testBit p = true
        · simp only [hwp,↓reduceIte] at h2;rw [h2,hwp]
        · have hwpf : u.testBit p = false := Bool.eq_false_iff.mpr hwp
          simp only [hwpf,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,hZq] at h2
          rw [hwpf]
          cases hq_b : u.testBit q <;> simp_all
      · exact hrest hZq u hu_ws
lemma vd {Z mask : Nat} {S : List Nat} (hm : mask ≤ full64) :
    ∀ pts : List Nat,jx Z mask S pts = false →
      ∃ p ∈ pts,∃ q < 64,mask.testBit q = true ∧ (Z.testBit q = true → ∀ w ∈ S,w.testBit q = w.testBit p) := by
  intro pts hf
  induction pts with
  | nil => simp [jx] at hf
  | cons p ps ih =>
    unfold jx at hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · obtain ⟨q,hq,hmq,hw⟩ := y9 S mask hm h1
      exact ⟨p,List.mem_cons_self,q,hq,hmq,hw⟩
    · obtain ⟨p',hp',q,hq,hmq,hw⟩ := ih h2
      exact ⟨p',List.mem_cons_of_mem _ hp',q,hq,hmq,hw⟩
lemma y2 {p ju : Nat} (hz : ju ≤ full64) :
    ∀ (ws : List Nat) (acc : Nat),uw p ju acc ws = false →
      ∃ q < 64,acc.testBit q = true ∧ ju.testBit q = true ∧
        ∀ w ∈ ws,w.testBit p = true → w.testBit q = true := by
  intro ws
  induction ws with
  | nil =>
    intro acc hf
    simp only [uw,beq_eq_false_iff_ne] at hf
    have hle : acc &&& ju ≤ full64 := Nat.le_trans Nat.and_le_right hz
    obtain ⟨q,hq,hbq⟩ := y8 hf hle
    rw [Nat.testBit_and] at hbq
    simp only [Bool.and_eq_true] at hbq
    exact ⟨q,hq,hbq.1,hbq.2,fun _ hw _ => by simp at hw⟩
  | cons w ws ih =>
    intro acc hf
    unfold uw at hf;dsimp only at hf
    let acc1 := if w.testBit p then acc &&& w else acc
    by_cases h0 : (acc1 &&& ju == 0) = true
    · simp [acc1,h0] at hf
    · simp only [acc1,h0,↓reduceIte] at hf
      obtain ⟨q,hq,hacc1,hzq,hrest⟩ := ih acc1 hf
      dsimp only [acc1] at hacc1
      refine ⟨q,hq,?_,hzq,fun u hu hup => ?_⟩
      · by_cases hwp : w.testBit p = true
        · simp only [hwp,↓reduceIte,Nat.testBit_and,Bool.and_eq_true] at hacc1;exact hacc1.1
        · simp only [hwp,Bool.false_eq_true,↓reduceIte] at hacc1;exact hacc1
      · rcases List.mem_cons.mp hu with rfl | hu_ws
        · simp only [hup,↓reduceIte,Nat.testBit_and,Bool.and_eq_true] at hacc1;exact hacc1.2
        · exact hrest u hu_ws hup
lemma vh {Z ju : Nat} {S : List Nat} (hz : ju ≤ full64) :
    ∀ pts : List Nat,jr Z ju S pts = false →
      ∃ p ∈ pts,∃ q < 64,Z.testBit q = true ∧ ju.testBit q = true ∧
        ∀ w ∈ S,w.testBit p = true → w.testBit q = true := by
  intro pts hf
  induction pts with
  | nil => simp [jr] at hf
  | cons p ps ih =>
    unfold jr at hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · obtain ⟨q,hq,hZq,hzq,hw⟩ := y2 hz S Z h1
      exact ⟨p,List.mem_cons_self,q,hq,hZq,hzq,hw⟩
    · obtain ⟨p',hp',q,hq,hZq,hzq,hw⟩ := ih h2
      exact ⟨p',List.mem_cons_of_mem _ hp',q,hq,hZq,hzq,hw⟩
lemma zo {u flip : Bool} {Z tab mask : Nat} {pts S S_sup : List Nat}
    {lkOut lkA lkB lkOp : Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hPM : qm u flip Z tab mask pts = true)
    (hsub : ∀ w ∈ S,w ∈ S_sup)
    (hv : k0 u Z mask S_sup pts = false) :
    ¬ kc u Z (jt u Z tab) lkOut lkA lkB lkOp S steps := by
  intro hpor
  unfold qm at hPM
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hPM
  rcases hPM with ⟨hm64,hspec⟩
  unfold k0 at hv
  cases u with
  | true =>
    simp only [Bool.true_and,↓reduceIte] at hspec hv
    obtain ⟨p,hp,q,hq,hmq,hws⟩ := vd hm64 pts hv
    cases flip with
    | false =>
      simp only [Bool.false_eq_true,true_and,false_and,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hspec
      have hpa := (List.all_eq_true.mp hspec.2) p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hpa
      rw [hspec.1] at hmq
      simp only [Nat.testBit_and,Bool.and_eq_true,yl hq,Bool.not_eq_true'] at hmq
      have hpf : ko true S p q = true := by
        unfold ko;simp only [↓reduceIte,List.all_eq_true,beq_iff_eq]
        intro w hw;exact (hws hmq.2 w (hsub w hw)).symm
      exact yd hZ rfl hpa.1.2 hmq.2 hpa.2 hmq.1 hpf hpor
    | true =>
      simp only [true_and,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hspec
      have hpa := (List.all_eq_true.mp hspec.2) p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hpa
      rw [hspec.1] at hmq
      simp only [Nat.testBit_and,Bool.and_eq_true] at hmq
      have hpf : ko true S q p = true := by
        unfold ko;simp only [↓reduceIte,List.all_eq_true,beq_iff_eq]
        intro w hw;exact hws hmq.2 w (hsub w hw)
      exact yd hZ rfl hmq.2 hpa.1.2 hmq.1 hpa.2 hpf hpor
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at hv
    simp only [Bool.false_and,Bool.false_eq_true,false_and,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hspec
    obtain ⟨p,hp,q,hq,hZq,hzq,hws⟩ := vh hm64 pts hv
    have hpa := (List.all_eq_true.mp hspec.2) p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hpa
    rw [hspec.1] at hzq
    simp only [Nat.testBit_and,Bool.and_eq_true,yl hq,Bool.not_eq_true'] at hzq
    have hpf : ko false S p q = true := by
      unfold ko;simp only [Bool.false_eq_true,↓reduceIte,List.all_eq_true,Bool.or_eq_true,
        Bool.not_eq_true']
      intro w hw
      by_cases hwp : w.testBit p = true
      · exact Or.inr (hws w (hsub w hw) hwp)
      · exact Or.inl (Bool.eq_false_iff.mpr hwp)
    exact yd hZ rfl hpa.1.2 hZq hpa.2 hzq.1 hpf hpor
def j0 (u : Bool) (S : List Nat) (a b c : Nat) : List Nat → List Nat → List Nat
  | [],_ => []
  | Zr :: Zs,nz =>
    let triv := uc u Zr S a b c
    (nz.headD 0 + if triv then 0 else 1) :: j0 u S a b c Zs nz.tail
lemma v6 (u : Bool) (S : List Nat) (a b c : Nat) :
    ∀ (rfZ nz : List Nat) (r : Nat),r < rfZ.length →
      (j0 u S a b c rfZ nz).getD r 0 =
        nz.getD r 0 + (if uc u (rfZ.getD r 0) S a b c then 0 else 1) := by
  intro rfZ
  induction rfZ with
  | nil => intro nz r hr;simp at hr
  | cons Zr Zs ih =>
    intro nz r hr
    cases r with
    | zero => cases nz <;> simp [j0,List.getD,List.headD]
    | succ r' =>
      simp only [List.length_cons] at hr
      have ih' := ih nz.tail r' (by omega)
      cases nz with
      | nil => simp only [j0,List.getD,List.getElem?_cons_succ];exact ih'
      | cons n0 nzs => simp only [j0,List.getD,List.getElem?_cons_succ];exact ih'
def kg (u : Bool) (Z target a b : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => k2 u Z d a b != target && kg u Z target a b d
def kd (u : Bool) (Z target a b w : Nat) : Nat → Bool
  | 0 => true
  | d1 + 1 =>
    let c := k2 u Z d1 a b
    c != target && kg u Z target c w (km u) && kd u Z target a b w d1
def q4 (u : Bool) (Z target x y z : Nat) : Bool :=
  kd u Z target x y z (km u) &&
  kd u Z target x z y (km u) &&
  kd u Z target y z x (km u)
def jf : List (Bool × Bool) := [(false,false),(true,false),(false,true),(true,true)]
def j4 (u : Bool) (Z : Nat) (rfZ rfL : List Nat)
    (S nz zc : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) : Prop :=
  ∀ r < rfZ.length,
    let Zr := rfZ.getD r 0
    let Lr := rfL.getD r 0
    zc.getD r 0 = jo S Zr ∧
    Lr ≤ nz.getD r 0 + wo u Z Zr S steps
def k6 (u : Bool) (Z tab : Nat) : List Nat → List Nat → Prop
  | [],[] => True
  | Zr :: Zs,Lr :: Ls =>
    (Zr ≤ full64 ∧ Zr &&& Z = Zr ∧ !jv u Zr tab = true ∧ LowU u Zr tab Lr) ∧
      k6 u Z tab Zs Ls
  | _,_ => False
lemma w1 {u : Bool} {Z tab : Nat} {rfZ rfL : List Nat} (hRF : k6 u Z tab rfZ rfL) :
    rfZ.length = rfL.length ∧
    ∀ r < rfZ.length,
      let Zr := rfZ.getD r 0
      let Lr := rfL.getD r 0
      Zr ≤ full64 ∧ Zr &&& Z = Zr ∧ !jv u Zr tab = true ∧ LowU u Zr tab Lr := by
  induction rfZ generalizing rfL with
  | nil => cases rfL with | nil => exact ⟨rfl,fun r hr => by simp at hr⟩ | cons => simp [k6] at hRF
  | cons Zr Zs ih =>
    cases rfL with
    | nil => simp [k6] at hRF
    | cons Lr Ls =>
      rcases hRF with ⟨h0,hr_rest⟩
      obtain ⟨hlen,hget⟩ := ih hr_rest
      refine ⟨by simp [hlen],fun r hr => ?_⟩
      cases r with
      | zero => exact h0
      | succ r' => exact hget r' (by simp at hr;omega)
def ut (u : Bool) (Z tab : Nat) (rfZ rfL : List Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp rem_k : Nat) : Prop :=
  ∀ steps,steps.length ≤ rem_k →
    kc u Z (jt u Z tab) lkOut lkA lkB lkOp S steps →
    j4 u Z rfZ rfL S nz zc steps → False
lemma xj {u : Bool} {Z T a b : Nat} (h : kg u Z T a b (km u) = true)
    {d : Nat} (hd : d < km u) : k2 u Z d a b ≠ T := by
  suffices ∀ n,kg u Z T a b n = true → ∀ d < n,k2 u Z d a b ≠ T from this (km u) h d hd
  intro n;induction n with
  | zero => intro _ _ hd0;omega
  | succ m ih =>
    intro hm d hdm
    simp only [kg,Bool.and_eq_true,bne_iff_ne,ne_eq] at hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdm) with hlt | rfl
    · exact ih hm.2 d hlt
    · exact hm.1
lemma xd {u : Bool} {Z T a b w : Nat} (hZ : Z ≤ full64)
    (h : kd u Z T a b w (km u) = true)
    {d1 d2 : Nat} (hd1 : d1 < km u) (hd2 : d2 < km u) :
    k2 u Z d1 a b ≠ T ∧ k2 u Z d2 (k2 u Z d1 a b) w ≠ T ∧
      k2 u Z d2 w (k2 u Z d1 a b) ≠ T := by
  suffices ∀ (d2' : Nat),d2' < km u → ∀ n,kd u Z T a b w n = true → ∀ d1 < n,
      k2 u Z d1 a b ≠ T ∧ k2 u Z d2' (k2 u Z d1 a b) w ≠ T by
    have h1 := this d2 hd2 (km u) h d1 hd1
    have h2 := this (jk u d2) (u5 u hd2) (km u) h d1 hd1
    refine ⟨h1.1,h1.2,?_⟩
    rw [wk hZ hd2]
    exact h2.2
  intro d2' hd2' n
  induction n with
  | zero => intro _ _ h0;omega
  | succ m ih =>
    intro hm d1 hdm
    simp only [kd,Bool.and_eq_true,bne_iff_ne,ne_eq] at hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hdm) with hlt | rfl
    · exact ih hm.2 d1 hlt
    · exact ⟨hm.1.1,xj hm.1.2 hd2'⟩
lemma zh {x y z a b c : Nat}
    (hpw : ([x,y,z] : List Nat).Pairwise (· < ·))
    (ha : a ∈ ([x,y,z] : List Nat)) (hb : b ∈ ([x,y,z] : List Nat)) (hab : a < b)
    (hc : c ∉ ([x,y,z] : List Nat)) (ka kb : Bool)
    (hlen : (u6 [x,y,z] a b c ka kb).length ≤ 2) :
    ∃ w,((a = x ∧ b = y ∧ w = z) ∨ (a = x ∧ b = z ∧ w = y) ∨ (a = y ∧ b = z ∧ w = x)) ∧
      (∀ u,u ∈ u6 [x,y,z] a b c ka kb ↔ (u = c ∨ u = w)) := by
  have hnd : ([x,y,z] : List Nat).Nodup := yh hpw
  have hcf : c ∉ [x,y,z].filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have hln := zv hcf
  unfold u6 at hlen
  rw [hln] at hlen
  have hlf := (zt hnd (Nat.ne_of_lt hab) ha hb ka kb).1
  simp only [List.length_cons,List.length_nil] at hlf hlen
  have ⟨hka,hkb⟩ : ka = false ∧ kb = false := by
    cases ka <;> cases kb
    · exact ⟨rfl,rfl⟩
    · simp at hlf hlen;omega
    · simp at hlf hlen;omega
    · simp at hlf hlen
  subst hka hkb
  have hxy : x < y := List.rel_of_pairwise_cons hpw (by simp)
  have hxz : x < z := List.rel_of_pairwise_cons hpw (by simp)
  have hyz : y < z := List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (by simp)
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try omega
  · refine ⟨z,Or.inl ⟨rfl,rfl,rfl⟩,fun u => ?_⟩
    rw [x5]
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm,h1,h2⟩)
      · left;rfl
      · right;rcases hm with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
    · rintro (rfl | rfl)
      · left;rfl
      · right;exact ⟨Or.inr (Or.inr rfl),(Nat.ne_of_lt hxz).symm,(Nat.ne_of_lt hyz).symm⟩
  · refine ⟨y,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),fun u => ?_⟩
    rw [x5]
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm,h1,h2⟩)
      · left;rfl
      · right;rcases hm with rfl | rfl | rfl
        · exact absurd rfl h1
        · rfl
        · exact absurd rfl h2
    · rintro (rfl | rfl)
      · left;rfl
      · right;exact ⟨Or.inr (Or.inl rfl),(Nat.ne_of_lt hxy).symm,Nat.ne_of_lt hyz⟩
  · refine ⟨x,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),fun u => ?_⟩
    rw [x5]
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Bool.false_eq_true]
    constructor
    · rintro (rfl | ⟨hm,h1,h2⟩)
      · left;rfl
      · right;rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · rintro (rfl | rfl)
      · left;rfl
      · right;exact ⟨Or.inl rfl,Nat.ne_of_lt hxy,Nat.ne_of_lt hxz⟩
def q1 (rfZ rfL cur : List Nat) (k : Nat) : Bool :=
  (List.zip rfZ rfL).any (fun r => k < r.2 + jo cur r.1)
lemma qt {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {rfZ rfL : List Nat} (hRF : k6 u Z tab rfZ rfL)
    {S₀ : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hS0_pw : S₀.Pairwise (· < ·)) (hS0_sub : ∀ w ∈ S₀,w ∈ ur u Z)
    (hpor : kc u Z (jt u Z tab) 0 0 0 0 S₀ steps) :
    j4 u Z rfZ rfL S₀ (List.replicate rfZ.length 0) (rfZ.map (jo S₀)) steps := by
  have ⟨hlen,hsub⟩ := w1 hRF
  intro r hr
  obtain ⟨hZr,hZb,hnt,hlow⟩ := hsub r hr
  have hrep : (List.replicate rfZ.length 0).getD r 0 = 0 := by
    rcases Nat.lt_or_ge r rfZ.length with h | h <;> simp [List.getD,List.getElem?_replicate,h]
  have hmap : (rfZ.map (jo S₀)).getD r 0 = jo S₀ (rfZ.getD r 0) := by
    simp [List.getD,List.getElem?_map,List.getElem?_eq_getElem hr]
  refine ⟨hmap,?_⟩
  rw [hrep,Nat.zero_add]
  have hsub_pool : ∀ w ∈ S₀,!jv u (rfZ.getD r 0) w = true → jt u (rfZ.getD r 0) w ∈ jg u (rfZ.getD r 0) := by
    intro w hw hwnt
    have hwv := x2.mp (hS0_sub w hw)
    unfold jg at hwv
    rw [List.mem_filter,List.mem_map] at hwv
    rcases hwv with ⟨⟨x,hx,rfl⟩,_⟩
    rw [ul u hZr hZb]
    exact z3 hZr hx (by
      rw [← vu u hZr,ul u hZr hZb,vu u hZr] at hwnt;exact hwnt)
  obtain ⟨P',hPlen,hP⟩ := zf hZr hZ hZb hsub_pool hpor (by
    rw [← vu u hZr,ul u hZr hZb,vu u hZr];exact hnt)
  have hlow_P := hlow P' (by rwa [ul u hZr hZb] at hP)
  omega
lemma z2 {u : Bool} {Z tab k : Nat} (hZ : Z ≤ full64)
    {rfZ rfL : List Nat} (hRF : k6 u Z tab rfZ rfL)
    {S₀ : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hS0_pw : S₀.Pairwise (· < ·)) (hS0_sub : ∀ w ∈ S₀,w ∈ ur u Z)
    (hlen : steps.length ≤ k)
    (hpor : kc u Z (jt u Z tab) 0 0 0 0 S₀ steps)
    (hrf : q1 rfZ rfL S₀ k = true) : False := by
  have hr_init := qt hZ hRF hS0_pw hS0_sub hpor
  have ⟨hzip,_⟩ := w1 hRF
  unfold q1 at hrf
  rw [List.any_eq_true] at hrf
  rcases hrf with ⟨⟨Zr,Lr⟩,hm_zip,hlt⟩
  simp only [decide_eq_true_eq] at hlt
  obtain ⟨r,hr,hget⟩ := List.mem_iff_getElem.mp hm_zip
  have hrl : r < rfZ.length := by simp at hr;omega
  have hZeq : rfZ.getD r 0 = Zr := by
    have := congrArg Prod.fst hget
    simp [List.getElem_zip] at this
    simpa [List.getD,List.getElem?_eq_getElem hrl] using this
  have hLeq : rfL.getD r 0 = Lr := by
    have := congrArg Prod.snd hget
    simp [List.getElem_zip] at this
    simpa [List.getD,List.getElem?_eq_getElem (by omega : r < rfL.length)] using this
  obtain ⟨hzc_eq,hnz_le⟩ := hr_init r hrl
  have ⟨_,hsub⟩ := w1 hRF
  obtain ⟨hZr,hZb,hnt,_⟩ := hsub r hrl
  rw [hZeq] at hnt hZb hZr
  have htriv := zz (u := u) (Zr := Zr) hZr hZb (by
    rw [← vu u hZr,ul u hZr hZb,vu u hZr];exact hnt) hpor
  have hsp := yf u Z Zr S₀ steps
  have hnz0 : (List.replicate rfZ.length 0).getD r 0 = 0 := by simp [List.getD,List.getElem?_replicate,hrl]
  rw [hnz0,Nat.zero_add,hZeq,hLeq] at hnz_le
  omega
def jj (u flip : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) : Bool :=
  !(full64 < Z) &&
  !jv u Z tab &&
  !(ur u Z).any (· == jt u Z tab) &&
  (rfZ.length == rfL.length) &&
  rfZ.all (fun Zr => !(full64 < Zr) && (Zr &&& Z == Zr) && !jv u Zr tab) &&
  qm u flip Z tab mask pts
lemma uh {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true,Nat.beq_eq]
lemma ui {a b : Nat} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true,Nat.blt_eq]
def j2 (c : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => Nat.beq w c || j2 c ws
def je (u : Bool) (Zr cz czi : Nat) : List Nat → Bool
  | [] => false
  | w :: ws =>
    let wz := w &&& Zr
    Nat.beq wz cz || (u && Nat.beq wz czi) || je u Zr cz czi ws
lemma vj (u : Bool) (Zr c w : Nat) :
    eqZ u Zr c w = (Nat.beq (w &&& Zr) (c &&& Zr) || (u && Nat.beq (w &&& Zr) ((c &&& Zr) ^^^ Zr))) := by
  unfold eqZ;dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.beq_eq]
  have hxor : (c &&& Zr) = (w &&& Zr) ^^^ Zr ↔ (w &&& Zr) = (c &&& Zr) ^^^ Zr := by
    constructor <;> intro h <;> rw [h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  rw [eq_comm (a := c &&& Zr) (b := w &&& Zr),hxor]
lemma xw (u : Bool) (Zr c : Nat) :
    ∀ S : List Nat,
      je u Zr (c &&& Zr) (if u then (c &&& Zr) ^^^ Zr else 0) S = S.any (fun w => eqZ u Zr c w)
  | [] => rfl
  | w :: ws => by
    unfold je
    simp only [List.any_cons,xw u Zr c ws]
    congr 1
    cases u with
    | false => simp [vj]
    | true => simp [vj]
def vz (u : Bool) (Zr : Nat) (S : List Nat) (a b c : Nat) : Bool :=
  let az := a &&& Zr
  if Nat.beq az 0 || Nat.beq az Zr then true
  else
    let bz := b &&& Zr
    if Nat.beq bz 0 || Nat.beq bz Zr then true
    else
      let cz := c &&& Zr
      if Nat.beq cz 0 || Nat.beq cz Zr then true
      else je u Zr cz (if u then cz ^^^ Zr else 0) S
lemma wc {u : Bool} {Zr a b c : Nat} {S : List Nat} (ha : a ∈ S) (hb : b ∈ S) :
    vz u Zr S a b c = uc u Zr S a b c := by
  unfold vz uc
  dsimp only
  have hta : (Nat.beq (a &&& Zr) 0 || Nat.beq (a &&& Zr) Zr) = jv u Zr a := rfl
  have htb : (Nat.beq (b &&& Zr) 0 || Nat.beq (b &&& Zr) Zr) = jv u Zr b := rfl
  have htc : (Nat.beq (c &&& Zr) 0 || Nat.beq (c &&& Zr) Zr) = jv u Zr c := rfl
  rw [hta,htb,htc,xw]
  cases jv u Zr a <;> cases jv u Zr b <;> cases jv u Zr c <;>
    simp only [↓reduceIte,Bool.true_or,Bool.false_or,Bool.false_eq_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,List.any_eq_true]
  constructor
  · intro h;exact Or.inr h
  · rintro ((h | h) | h)
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb,h⟩
    · exact h
lemma zx (w p : Nat) :
    w.testBit p = !(Nat.beq (w &&& 2 ^ p) 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',uh]
  constructor
  · intro h h0
    have := congrArg (fun x => x.testBit p) h0
    simp [Nat.testBit_and,Nat.testBit_two_pow_self,h] at this
  · intro hne
    by_contra hf
    have hwf : w.testBit p = false := Bool.eq_false_iff.mpr hf
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases hip : p = i
    · subst hip;simp [hwf]
    · simp [hip]
def uj (Z mp acc : Nat) : List Nat → Bool
  | [] => Nat.beq acc 0
  | w :: ws =>
    let acc1 := acc &&& (if Nat.beq (w &&& mp) 0 then w ^^^ Z else w)
    if Nat.beq acc1 0 then true else uj Z mp acc1 ws
lemma x1 (Z p : Nat) :
    ∀ (ws : List Nat) (acc : Nat),uj Z (2 ^ p) acc ws = qx Z p acc ws
  | [],acc => rfl
  | w :: ws,acc => by
    unfold uj qx
    dsimp only
    have htb := zx w p
    have hite : (if Nat.beq (w &&& 2 ^ p) 0 = true then w ^^^ Z else w) = (if w.testBit p = true then w else w ^^^ Z) := by
      rw [htb]
      cases Nat.beq (w &&& 2 ^ p) 0 <;> simp
    rw [hite]
    change (if ((acc &&& if w.testBit p = true then w else w ^^^ Z) == 0) = true then true
      else uj Z (2 ^ p) (acc &&& if w.testBit p = true then w else w ^^^ Z) ws) = _
    by_cases h0 : ((acc &&& if w.testBit p = true then w else w ^^^ Z) == 0) = true
    · simp only [h0,↓reduceIte]
    · simp only [h0,Bool.false_eq_true,↓reduceIte]
      exact x1 Z p ws _
def ue (mp ju acc : Nat) : List Nat → Bool
  | [] => Nat.beq (acc &&& ju) 0
  | w :: ws =>
    let acc1 := if Nat.beq (w &&& mp) 0 then acc else acc &&& w
    if Nat.beq (acc1 &&& ju) 0 then true else ue mp ju acc1 ws
lemma x9 (p ju : Nat) :
    ∀ (ws : List Nat) (acc : Nat),ue (2 ^ p) ju acc ws = uw p ju acc ws
  | [],acc => rfl
  | w :: ws,acc => by
    unfold ue uw
    dsimp only
    have htb := zx w p
    have hite : (if Nat.beq (w &&& 2 ^ p) 0 = true then acc else acc &&& w) = (if w.testBit p = true then acc &&& w else acc) := by
      rw [htb]
      cases Nat.beq (w &&& 2 ^ p) 0 <;> simp
    rw [hite]
    change (if (((if w.testBit p = true then acc &&& w else acc) &&& ju) == 0) = true then true
      else ue (2 ^ p) ju (if w.testBit p = true then acc &&& w else acc) ws) = _
    by_cases h0 : (((if w.testBit p = true then acc &&& w else acc) &&& ju) == 0) = true
    · simp only [h0,↓reduceIte]
    · simp only [h0,Bool.false_eq_true,↓reduceIte]
      exact x9 p ju ws _
def vr (u : Bool) (Z mask : Nat) (S mpts : List Nat) (idx : Nat) : Bool :=
  match mpts[idx]? with
  | none => false
  | some mp => if u then !(uj Z mp mask S) else !(ue mp mask Z S)
lemma z5 {u flip : Bool} {Z tab mask idx : Nat} {pts mpts S : List Nat}
    {lkOut lkA lkB lkOp : Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hPM : qm u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hf : vr u Z mask S mpts idx = true) :
    ¬ kc u Z (jt u Z tab) lkOut lkA lkB lkOp S steps := by
  unfold vr at hf
  rw [hmpts,List.getElem?_map] at hf
  cases hp_opt : pts[idx]? with
  | none => rw [hp_opt] at hf;simp at hf
  | some p =>
    rw [hp_opt] at hf
    simp only [Option.map_some] at hf
    have hp : p ∈ pts := List.mem_of_getElem? hp_opt
    have hvalid : k0 u Z mask S pts = false := by
      unfold k0
      cases u with
      | true =>
        simp only [↓reduceIte,Bool.not_eq_true'] at hf ⊢
        rw [x1] at hf
        suffices ∀ ps : List Nat,p ∈ ps → jx Z mask S ps = false from this pts hp
        intro ps;induction ps with
        | nil => intro h;simp at h
        | cons x xs ih =>
          intro hm;unfold jx
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp [hf]
          · simp [ih hm']
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,Bool.not_eq_true'] at hf ⊢
        rw [x9] at hf
        suffices ∀ ps : List Nat,p ∈ ps → jr Z mask S ps = false from this pts hp
        intro ps;induction ps with
        | nil => intro h;simp at h
        | cons x xs ih =>
          intro hm;unfold jr
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp [hf]
          · simp [ih hm']
    exact zo hZ hPM (fun _ h => h) hvalid
def jy (u : Bool) (rk a b c : Nat) (ka kb : Bool) (S : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Nat → Bool
  | Zr :: _,Lr :: _,n0 :: _,z0 :: _,0 =>
    let ta := jv true Zr a
    let tb := jv true Zr b
    let tc := jv true Zr c
    let zcn := z0 - (if !ka && ta then 1 else 0) - (if !kb && tb then 1 else 0) + (if tc then 1 else 0)
    if Nat.blt rk ((Lr - (n0 + 1)) + zcn) then true
    else if Nat.blt rk ((Lr - n0) + zcn) then vz u Zr S a b c
    else false
  | _ :: Zs,_ :: Ls,_ :: ns,_ :: zs,r + 1 => jy u rk a b c ka kb S Zs Ls ns zs r
  | _,_,_,_,_ => false
lemma v2 (u : Bool) (rk a b c : Nat) (ka kb : Bool) (S : List Nat) :
    ∀ (Zs Ls ns zs : List Nat) (r : Nat),
      jy u rk a b c ka kb S Zs Ls ns zs r = true →
      r < Zs.length ∧
      let Zr := Zs.getD r 0
      let Lr := Ls.getD r 0
      let n0 := ns.getD r 0
      let z0 := zs.getD r 0
      let zcn := z0 - (if !ka && jv true Zr a then 1 else 0) -
        (if !kb && jv true Zr b then 1 else 0) + (if jv true Zr c then 1 else 0)
      rk < (Lr - (n0 + 1)) + zcn ∨ (rk < (Lr - n0) + zcn ∧ vz u Zr S a b c = true)
  | [],_,_,_,_,h => by simp [jy] at h
  | _ :: _,[],_,_,_,h => by simp [jy] at h
  | _ :: _,_ :: _,[],_,_,h => by simp [jy] at h
  | _ :: _,_ :: _,_ :: _,[],_,h => by simp [jy] at h
  | Zr :: Zs,Lr :: Ls,n0 :: ns,z0 :: zs,0,h => by
    unfold jy at h
    simp only [List.length_cons,Nat.zero_lt_succ,true_and,List.getD,List.getElem?_cons_zero,Option.getD_some]
    dsimp only at h
    by_cases h1 : Nat.blt rk ((Lr - (n0 + 1)) + (z0 - (if !ka && jv true Zr a then 1 else 0) -
        (if !kb && jv true Zr b then 1 else 0) + (if jv true Zr c then 1 else 0))) = true
    · left;exact Nat.blt_eq.mp h1
    · simp only [h1,Bool.false_eq_true,↓reduceIte] at h
      by_cases h2 : Nat.blt rk ((Lr - n0) + (z0 - (if !ka && jv true Zr a then 1 else 0) -
          (if !kb && jv true Zr b then 1 else 0) + (if jv true Zr c then 1 else 0))) = true
      · simp only [h2,↓reduceIte] at h
        right;exact ⟨Nat.blt_eq.mp h2,h⟩
      · simp only [h2,Bool.false_eq_true,↓reduceIte] at h
  | _ :: Zs,_ :: Ls,_ :: ns,_ :: zs,r + 1,h => by
    unfold jy at h
    obtain ⟨hlt,hrest⟩ := v2 u rk a b c ka kb S Zs Ls ns zs r h
    refine ⟨Nat.succ_lt_succ hlt,?_⟩
    simp only [List.getD,List.getElem?_cons_succ]
    exact hrest
lemma wf {u : Bool} {Z tab : Nat}
    {rfZ rfL : List Nat} (hRF : k6 u Z tab rfZ rfL)
    {S nz zc : List Nat} {a b d rk r : Nat} {ka kb ka' kb' : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : k2 u Z d a b ∉ S)
    (hka : ka = true → ka' = true) (hkb : kb = true → kb' = true)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hrest_len : rest.length ≤ rk)
    (hpor : kc u Z (jt u Z tab) (k2 u Z d a b) a b d (u6 S a b (k2 u Z d a b) ka' kb') rest)
    (hr : j4 u Z rfZ rfL S nz zc ((a,b,d,ka',kb') :: rest))
    (h1r : jy u rk a b (k2 u Z d a b) ka kb S rfZ rfL nz zc r = true) :
    False := by
  let c := k2 u Z d a b
  obtain ⟨hr_lt,hcond⟩ := v2 u rk a b c ka kb S rfZ rfL nz zc r h1r
  obtain ⟨_,hsub⟩ := w1 hRF
  obtain ⟨hZr,hZb,hnt,_⟩ := hsub r hr_lt
  obtain ⟨hzc_eq,hnz_le⟩ := hr r hr_lt
  simp only [wo] at hnz_le
  have hzc_nxt := yp hs (Z := rfZ.getD r 0) hab ha hb hc ka' kb'
  have htriv_le := zz (u := u) (Zr := rfZ.getD r 0) hZr hZb (by
    rw [← vu u hZr,ul u hZr hZb,vu u hZr];exact hnt) hpor
  have hsplit := yf u Z (rfZ.getD r 0) (u6 S a b c ka' kb') rest
  have hz_mono :
      zc.getD r 0 - (if !ka && jv true (rfZ.getD r 0) a then 1 else 0) -
        (if !kb && jv true (rfZ.getD r 0) b then 1 else 0) + (if jv true (rfZ.getD r 0) c then 1 else 0) ≤
      zc.getD r 0 - (if !ka' && jv true (rfZ.getD r 0) a then 1 else 0) -
        (if !kb' && jv true (rfZ.getD r 0) b then 1 else 0) + (if jv true (rfZ.getD r 0) c then 1 else 0) := by
    have h1 : (if !ka' && jv true (rfZ.getD r 0) a then 1 else 0) ≤
        (if !ka && jv true (rfZ.getD r 0) a then 1 else 0) := by
      cases ka <;> cases ka' <;> simp_all
    have h2 : (if !kb' && jv true (rfZ.getD r 0) b then 1 else 0) ≤
        (if !kb && jv true (rfZ.getD r 0) b then 1 else 0) := by
      cases kb <;> cases kb' <;> simp_all
    omega
  rcases hcond with hopt | ⟨htriv_lt,htf⟩
  · dsimp only [c] at *
    have hinc : (if uc u (rfZ.getD r 0) S a b (k2 u Z d a b) = true then 0 else 1) ≤ 1 := by
      split_ifs <;> omega
    omega
  · rw [wc ha hb] at htf
    dsimp only [c] at *
    rw [htf] at hnz_le
    simp only [↓reduceIte,Nat.add_zero] at hnz_le
    omega
def qo (u : Bool) (S : List Nat) (a b c : Nat) : List Nat → List Nat → List Nat
  | [],_ => []
  | Zr :: Zs,nz =>
    (nz.headD 0 + if vz u Zr S a b c then 0 else 1) :: qo u S a b c Zs nz.tail
lemma wr {u : Bool} {S : List Nat} {a b c : Nat} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ (Zs nz : List Nat),qo u S a b c Zs nz = j0 u S a b c Zs nz
  | [],_ => rfl
  | Zr :: Zs,nz => by
    unfold qo j0
    rw [wc ha hb,wr ha hb Zs nz.tail]
def ql (a b c : Nat) (ka kb : Bool) : List Nat → List Nat → List Nat
  | [],_ => []
  | Zr :: Zs,zc =>
    let ta := jv true Zr a
    let tb := jv true Zr b
    let tc := jv true Zr c
    (zc.headD 0 - (if !ka && ta then 1 else 0) - (if !kb && tb then 1 else 0) + (if tc then 1 else 0)) ::
      ql a b c ka kb Zs zc.tail
lemma xg (a b c : Nat) (ka kb : Bool) :
    ∀ (Zs zc : List Nat) (r : Nat),r < Zs.length →
      (ql a b c ka kb Zs zc).getD r 0 =
        zc.getD r 0 - (if !ka && jv true (Zs.getD r 0) a then 1 else 0) -
          (if !kb && jv true (Zs.getD r 0) b then 1 else 0) +
          (if jv true (Zs.getD r 0) c then 1 else 0)
  | [],_,_,hr => by simp at hr
  | Zr :: Zs,zc,0,_ => by
    unfold ql
    cases zc <;> simp [List.getD,List.headD]
  | Zr :: Zs,zc,r + 1,hr => by
    unfold ql
    simp only [List.length_cons] at hr
    have ih := xg a b c ka kb Zs zc.tail r (by omega)
    have hzt : zc.tail.getD r 0 = zc.getD (r + 1) 0 := by cases zc <;> simp [List.getD]
    rw [hzt] at ih
    simp only [List.getD,List.getElem?_cons_succ]
    exact ih
lemma xe {u : Bool} {Z : Nat}
    {rfZ rfL S nz zc : List Nat} {a b d : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : k2 u Z d a b ∉ S)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hr : j4 u Z rfZ rfL S nz zc ((a,b,d,ka,kb) :: rest)) :
    j4 u Z rfZ rfL (u6 S a b (k2 u Z d a b) ka kb)
      (qo u S a b (k2 u Z d a b) rfZ nz)
      (ql a b (k2 u Z d a b) ka kb rfZ zc) rest := by
  let c := k2 u Z d a b
  rw [wr ha hb]
  intro r hr_lt
  obtain ⟨hzc_eq,hnz_le⟩ := hr r hr_lt
  have hnz := v6 u S a b c rfZ nz r hr_lt
  have hzc_nxt := yp hs (Z := rfZ.getD r 0) hab ha hb hc ka kb
  have hzc_f := xg a b c ka kb rfZ zc r hr_lt
  simp only [wo] at hnz_le
  refine ⟨?_,?_⟩
  · rw [hzc_f,hzc_eq,hzc_nxt]
  · rw [hnz];dsimp only [c] at *;omega
def jc (u : Bool) (Z mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S : List Nat) (a b c : Nat) (nz zc : List Nat) (op : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (ka kb : Bool) (cost : Nat) (tr : List Nat) : Option (List Nat) :=
  if Nat.blt slack cost then some tr
  else match tr with
    | [] => none
    | tag :: tr1 =>
      if Nat.beq tag 0 then
        let nxt := u6 S a b c ka kb
        let nzN := qo u S a b c rfZ nz
        let zcN := ql a b c ka kb rfZ zc
        rec nxt nzN zcN c a b op tr1
      else if Nat.blt tag 32 then
        if jy u rk a b c ka kb S rfZ rfL nz zc (tag - 1) then some tr1 else none
      else
        if !(ka && kb) && vr u Z mask (u6 S a b c ka kb) mpts (tag - 32) then some tr1 else none
def kw (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a b : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (op : Nat) : Nat → List Nat → Option (List Nat)
  | 0,tr => some tr
  | k + 1,tr =>
    let disj := !(Nat.beq lkOut 0) && !(Nat.beq a lkOut) && !(Nat.beq b lkOut)
    let skipPor := disj && !(Nat.blt lkA a || (Nat.beq lkA a && (Nat.blt lkB b || (Nat.beq lkB b && Nat.blt lkOp op))))
    let res :=
      if skipPor then some tr
      else
        let c := k2 u Z op a b
        if Nat.beq c target then none
        else if jv u Z c || j2 c S then some tr
        else match tr with
          | [] => none
          | tag :: tr1 =>
            if !(Nat.beq tag 0) then
              if jy u rk a b c false false S rfZ rfL nz zc (tag - 1) then some tr1 else none
            else
              match jc u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec false false 0 tr1 with
              | none => none
              | some tr2 =>
                match jc u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec true false 1 tr2 with
                | none => none
                | some tr3 =>
                  match jc u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec false true 1 tr3 with
                  | none => none
                  | some tr4 => jc u Z mask mpts rfZ rfL rk slack S a b c nz zc op rec true true 2 tr4
    match res with
    | none => none
    | some tr' => kw u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a b rec (op + 1) k tr'
def x8 (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [],tr => some tr
  | b :: rest,tr =>
    match kw u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a b rec 0 (km u) tr with
    | none => none
    | some tr1 => x8 u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a rec rest tr1
def we (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rk slack : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [],tr => some tr
  | a :: bs,tr =>
    match x8 u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp a rec bs tr with
    | none => none
    | some tr1 => we u Z target mask mpts rfZ rfL rk slack S nz zc lkOut lkA lkB lkOp rec bs tr1
def q8 (u : Bool) (Z target mask : Nat) (mpts rfZ rfL : List Nat) (rem_k : Nat) :
    List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat) :=
  Nat.rec
    (fun S _ _ _ _ _ _ tr =>
      let m := S.length
      if Nat.beq m 0 then some tr
      else if Nat.beq m 1 then (if !(Nat.beq (S.headD 0) target) then some tr else none)
      else some tr)
    (fun rk rec S nz zc lkOut lkA lkB lkOp tr =>
      let m := S.length
      if Nat.beq m 0 then some tr
      else if Nat.beq m 1 then (if !(Nat.beq (S.headD 0) target) then some tr else none)
      else if Nat.blt (rk + 1) (m - 1) then some tr
      else if Nat.beq rk 0 && Nat.beq m 2 then
        (if kg u Z target (S.getD 0 0) (S.getD 1 0) (km u) then some tr else none)
      else if Nat.beq rk 1 && Nat.beq m 3 then
        (if q4 u Z target (S.getD 0 0) (S.getD 1 0) (S.getD 2 0) then some tr else none)
      else
        we u Z target mask mpts rfZ rfL rk (rk + 1 - (m - 1)) S nz zc lkOut lkA lkB lkOp rec S tr)
    rem_k
lemma xo {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
    (hZ : Z ≤ full64) (hPM : qm u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hRF : k6 u Z tab rfZ rfL) :
    ∀ rem_k S nz zc lkOut lkA lkB lkOp tr,
      (q8 u Z (jt u Z tab) mask mpts rfZ rfL rem_k S nz zc lkOut lkA lkB lkOp tr).isSome = true →
      ut u Z tab rfZ rfL S nz zc lkOut lkA lkB lkOp rem_k := by
  intro rem_k
  induction rem_k with
  | zero =>
    intro S nz zc lkOut lkA lkB lkOp tr hchk steps hlen hpor _
    have hnil : steps = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    simp only [kc] at hpor
    subst hpor
    simp [q8,Nat.beq_eq] at hchk
  | succ rk ih =>
    intro S nz zc lkOut lkA lkB lkOp tr hchk steps hlen hpor hr
    have hbd := z4 hpor
    cases steps with
    | nil =>
      simp only [kc] at hpor
      subst hpor
      simp [q8,Nat.beq_eq] at hchk
    | cons st rest =>
      rcases st with ⟨a,b,d,ka,kb⟩
      rcases hpor with ⟨hs,ha,hb,hab,hd,hntc,hcn,hpor_cond,hrest⟩
      have hm2 : 2 ≤ S.length := by
        cases S with
        | nil => simp at ha
        | cons x xs => cases xs with | nil => simp at ha hb;omega | cons _ _ => simp
      dsimp only [q8] at hchk
      have hm0 : Nat.beq S.length 0 = false := uh.mpr (by omega)
      have hm1 : Nat.beq S.length 1 = false := uh.mpr (by omega)
      have hmle : Nat.blt (rk + 1) (S.length - 1) = false := ui.mpr (by omega)
      simp only [hm0,hm1,hmle,Bool.false_eq_true,↓reduceIte] at hchk
      by_cases hrk2 : (Nat.beq rk 0 && Nat.beq S.length 2) = true
      · simp only [hrk2,↓reduceIte] at hchk
        simp only [Bool.and_eq_true,Nat.beq_eq] at hrk2
        obtain ⟨rfl,hlen2⟩ := hrk2
        cases S with
        | nil => simp at hlen2
        | cons x xs => cases xs with
          | nil => simp at hlen2
          | cons y ys => cases ys with
            | cons _ _ => simp at hlen2
            | nil =>
              have hch2 : kg u Z (jt u Z tab) x y (km u) = true := by
                cases hcb : kg u Z (jt u Z tab) x y (km u)
                · simp [hcb] at hchk
                · rfl
              have hxy : x < y := List.rel_of_pairwise_cons hs (by simp)
              have hax : a = x ∧ b = y := by
                simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
              rcases hax with ⟨rfl,rfl⟩
              simp at hlen
              subst hlen
              simp only [kc] at hrest
              have hmem_t : jt u Z tab ∈ u6 [a,b] a b (k2 u Z d a b) ka kb := by
                rw [hrest];exact List.mem_cons_self
              rw [x5] at hmem_t
              rcases hmem_t with hT | ⟨hm_ab,h1,h2⟩
              · exact xj hch2 hd hT.symm
              · exfalso
                have hln : (u6 [a,b] a b (k2 u Z d a b) ka kb).length = 1 := by rw [hrest];simp
                have hcf : k2 u Z d a b ∉ [a,b].filter (fun w => (w != a || ka) && (w != b || kb)) :=
                  fun h => hcn (List.mem_filter.mp h).1
                change (k3 (k2 u Z d a b) ([a,b].filter (fun w => (w != a || ka) && (w != b || kb)))).length = 1 at hln
                rw [zv hcf] at hln
                have hfl0 : [a,b].filter (fun w => (w != a || ka) && (w != b || kb)) = [] :=
                  List.length_eq_zero_iff.mp (by omega)
                have hin_f : jt u Z tab ∈ [a,b].filter (fun w => (w != a || ka) && (w != b || kb)) := by
                  rw [List.mem_filter];refine ⟨hm_ab,?_⟩
                  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq]
                  exact ⟨h1,h2⟩
                rw [hfl0] at hin_f;simp at hin_f
      · simp only [hrk2,Bool.false_eq_true,↓reduceIte] at hchk
        by_cases hrk3 : (Nat.beq rk 1 && Nat.beq S.length 3) = true
        · simp only [hrk3,↓reduceIte] at hchk
          simp only [Bool.and_eq_true,Nat.beq_eq] at hrk3
          obtain ⟨rfl,hlen3⟩ := hrk3
          cases S with
          | nil => simp at hlen3
          | cons x xs => cases xs with
            | nil => simp at hlen3
            | cons y ys => cases ys with
              | nil => simp at hlen3
              | cons z zs => cases zs with
                | cons _ _ => simp at hlen3
                | nil =>
                  have hch3 : q4 u Z (jt u Z tab) x y z = true := by
                    cases hcb : q4 u Z (jt u Z tab) x y z
                    · simp [hcb] at hchk
                    · rfl
                  have hlen1 : rest.length ≤ 1 := by simp at hlen;omega
                  have hn_len : (u6 [x,y,z] a b (k2 u Z d a b) ka kb).length ≤ 2 := by
                    have := z4 hrest;omega
                  obtain ⟨w,hw_case,hmem2⟩ := zh hs ha hb hab hcn ka kb hn_len
                  have hlen_nxt : (u6 [x,y,z] a b (k2 u Z d a b) ka kb).length = 2 := by
                    cases rest with
                    | nil =>
                      simp [kc] at hrest
                      have hmw : w ∈ [jt u Z tab] := hrest ▸ (hmem2 w).mpr (Or.inr rfl)
                      have hmc : k2 u Z d a b ∈ [jt u Z tab] := hrest ▸ (hmem2 _).mpr (Or.inl rfl)
                      simp at hmw hmc
                      rcases hw_case with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
                        exact absurd (hmc.trans hmw.symm) (by intro h;rw [h] at hcn;exact hcn (by simp))
                    | cons g2 r2 =>
                      simp at hlen1;subst hlen1
                      rcases hrest with ⟨_,ha2,hb2,hab2,_⟩
                      cases hs' : u6 [x,y,z] a b (k2 u Z d a b) ka kb with
                      | nil => simp [hs'] at ha2
                      | cons _ xs => cases xs with
                        | nil => simp [hs'] at ha2 hb2;omega
                        | cons _ _ => rw [hs'] at hn_len;simp at hn_len ⊢;omega
                  have hr_cons : ∃ a2 b2 d2 ka2 kb2,rest = [(a2,b2,d2,ka2,kb2)] := by
                    cases rest with
                    | nil => simp [kc] at hrest;rw [hrest] at hlen_nxt;simp at hlen_nxt
                    | cons g2 r2 =>
                      cases r2 with
                      | nil => rcases g2 with ⟨a2,b2,d2,ka2,kb2⟩;exact ⟨a2,b2,d2,ka2,kb2,rfl⟩
                      | cons _ _ => simp at hlen1
                  rcases hr_cons with ⟨a2,b2,d2,ka2,kb2,rfl⟩
                  rcases hrest with ⟨_,ha2,hb2,hab2,hd2,_,hc2,_,hrest2⟩
                  simp only [kc] at hrest2
                  have hpair2 : (a2 = k2 u Z d a b ∧ b2 = w) ∨ (a2 = w ∧ b2 = k2 u Z d a b) := by
                    rw [hmem2 a2] at ha2;rw [hmem2 b2] at hb2
                    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> omega
                  have hT2 : k2 u Z d2 a2 b2 = jt u Z tab := by
                    have hmem_t : jt u Z tab ∈ u6 (u6 [x,y,z] a b (k2 u Z d a b) ka kb)
                        a2 b2 (k2 u Z d2 a2 b2) ka2 kb2 := by rw [hrest2];exact List.mem_cons_self
                    rw [x5] at hmem_t
                    rcases hmem_t with hT | ⟨hm,h1,h2⟩
                    · exact hT.symm
                    · exfalso
                      have hln2 : (u6 (u6 [x,y,z] a b (k2 u Z d a b) ka kb) a2 b2
                          (k2 u Z d2 a2 b2) ka2 kb2).length = 1 := by rw [hrest2];simp
                      have hcf2 : k2 u Z d2 a2 b2 ∉ (u6 [x,y,z] a b (k2 u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) :=
                        fun h => hc2 (List.mem_filter.mp h).1
                      change (k3 (k2 u Z d2 a2 b2) ((u6 [x,y,z] a b (k2 u Z d a b) ka kb).filter
                        (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)))).length = 1 at hln2
                      rw [zv hcf2] at hln2
                      have hfl0 : (u6 [x,y,z] a b (k2 u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) = [] :=
                        List.length_eq_zero_iff.mp (by omega)
                      have hin_f : jt u Z tab ∈ (u6 [x,y,z] a b (k2 u Z d a b) ka kb).filter
                          (fun u0 => (u0 != a2 || ka2) && (u0 != b2 || kb2)) := by
                        rw [List.mem_filter];refine ⟨hm,?_⟩
                        simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq]
                        exact ⟨h1,h2⟩
                      rw [hfl0] at hin_f;simp at hin_f
                  unfold q4 at hch3
                  simp only [Bool.and_eq_true] at hch3
                  rcases hw_case with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
                  · have hs3 := xd hZ hch3.1.1 hd hd2
                    rcases hpair2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
                  · have hs3 := xd hZ hch3.1.2 hd hd2
                    rcases hpair2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
                  · have hs3 := xd hZ hch3.2 hd hd2
                    rcases hpair2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact absurd hT2 hs3.2.1
                    · exact absurd hT2 hs3.2.2
        · simp only [hrk3,Bool.false_eq_true,↓reduceIte] at hchk
          have hkp_sound : ∀ (kpa kpb : Bool) (cost : Nat) (tr0 : List Nat),
              kpa = ka → kpb = kb → cost = (if ka then 1 else 0) + (if kb then 1 else 0) →
              (jc u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (k2 u Z d a b) nz zc d
                (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) kpa kpb cost tr0).isSome = true →
              False := by
            intro kpa kpb cost tr0 hka_eq hkb_eq hcost_eq hkp
            subst kpa kpb cost
            unfold jc at hkp
            have hbr := z4 hrest
            have hc_ins : k2 u Z d a b ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
              fun h => hcn (List.mem_filter.mp h).1
            have hln_nxt : (u6 S a b (k2 u Z d a b) ka kb).length =
                (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
              zv hc_ins
            have hlf := (zt (yh hs) (Nat.ne_of_lt hab) ha hb ka kb).1
            have hsl : Nat.blt (rk + 1 - (S.length - 1)) ((if ka then 1 else 0) + (if kb then 1 else 0)) = false := by
              rw [Bool.eq_false_iff];intro hlt
              have hlt' := Nat.blt_eq.mp hlt
              have hrle : rest.length ≤ rk := by simp only [List.length_cons] at hlen;omega
              rw [hln_nxt,hlf] at hbr
              cases ka <;> cases kb <;> simp at hbr hlt' ⊢ <;> omega
            simp only [hsl,Bool.false_eq_true,↓reduceIte] at hkp
            cases tr0 with
            | nil => simp at hkp
            | cons tag tr1 =>
              dsimp only at hkp
              by_cases ht0 : Nat.beq tag 0 = true
              · simp only [ht0,↓reduceIte] at hkp
                exact ih (u6 S a b (k2 u Z d a b) ka kb)
                  (qo u S a b (k2 u Z d a b) rfZ nz)
                  (ql a b (k2 u Z d a b) ka kb rfZ zc)
                  (k2 u Z d a b) a b d tr1 hkp rest (by simp at hlen;omega) hrest
                  (xe hs ha hb hab hcn rest hr)
              · simp only [ht0,Bool.false_eq_true,↓reduceIte] at hkp
                by_cases ht32 : Nat.blt tag 32 = true
                · simp only [ht32,↓reduceIte] at hkp
                  cases h1r : jy u rk a b (k2 u Z d a b) ka kb S rfZ rfL nz zc (tag - 1)
                  · simp [h1r] at hkp
                  · exact wf hRF hs ha hb hab hcn (fun h => h) (fun h => h) rest
                      (by simp at hlen;omega) hrest hr h1r
                · simp only [ht32,Bool.false_eq_true,↓reduceIte] at hkp
                  by_cases hv : (!(ka && kb) && vr u Z mask (u6 S a b (k2 u Z d a b) ka kb) mpts (tag - 32)) = true
                  · rw [Bool.and_eq_true] at hv
                    exact z5 hZ hPM hmpts hv.2 hrest
                  · simp only [hv,Bool.false_eq_true,↓reduceIte] at hkp
                    simp at hkp
          have hstep_ops : ∀ a0 b0 tr0,a0 = a → b0 = b →
              (kw u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a0 b0
                (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) 0 (km u) tr0).isSome = true → False := by
            intro a0 b0 tr0 ha0 hb0 hops;rw [ha0,hb0] at hops
            suffices ∀ op cur trc,d ≥ op → d < op + cur →
                (kw u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a b
                  (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) op cur trc).isSome = true → False from
              this 0 (km u) tr0 (Nat.zero_le _) (by omega) hops
            intro op cur
            induction cur generalizing op with
            | zero => intro _ _ _ _;omega
            | succ k ih_op =>
              intro trc hge hlt hops_c
              unfold kw at hops_c
              dsimp only at hops_c
              split at hops_c
              · exact Bool.noConfusion hops_c
              · rename_i tr' hres
                rcases Nat.eq_or_lt_of_le hge with hop | hgt
                · subst hop
                  have hsk : ((!(Nat.beq lkOut 0) && !(Nat.beq a lkOut) && !(Nat.beq b lkOut)) &&
                      !(Nat.blt lkA a || (Nat.beq lkA a && (Nat.blt lkB b || (Nat.beq lkB b && Nat.blt lkOp op))))) = false := by
                    rw [Bool.eq_false_iff]
                    intro hbad0
                    simp only [Bool.and_eq_true,Bool.not_eq_true',uh,
                      Bool.or_eq_false_iff,Bool.and_eq_false_iff,ui,not_lt] at hbad0
                    rcases hbad0 with ⟨⟨⟨hlo,hna⟩,hnb⟩,hlt_a,hrest_a⟩
                    rcases hpor_cond with h | h | h | hlt' | ⟨rfl,hrc⟩
                    · exact hlo h
                    · exact hna h
                    · exact hnb h
                    · omega
                    · rcases hrest_a with hne1 | ⟨hlt_b,hrest_b⟩
                      · exact hne1 rfl
                      · rcases hrc with h1 | ⟨rfl,h2⟩
                        · omega
                        · rcases hrest_b with hne2 | hlt_op
                          · exact hne2 rfl
                          · omega
                  simp only [hsk,Bool.false_eq_true,↓reduceIte] at hres
                  have hc_nt : jv u Z (k2 u Z op a b) = false := by
                    cases ht : jv u Z (k2 u Z op a b)
                    · rfl
                    · simp [ht] at hntc
                  have hc_ne : j2 (k2 u Z op a b) S = false := by
                    cases hae : j2 (k2 u Z op a b) S
                    · rfl
                    · exfalso
                      suffices ∀ xs,j2 (k2 u Z op a b) xs = true → k2 u Z op a b ∈ xs from
                        hcn (this S hae)
                      intro xs;induction xs with
                      | nil => intro h;simp [j2] at h
                      | cons x xs ihx =>
                        intro h;unfold j2 at h;rw [Bool.or_eq_true,Nat.beq_eq] at h
                        rcases h with rfl | h'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (ihx h')
                  by_cases hcT : Nat.beq (k2 u Z op a b) (jt u Z tab) = true
                  · simp only [hcT,↓reduceIte] at hres;simp at hres
                  · simp only [hcT,Bool.false_eq_true,↓reduceIte,hc_nt,hc_ne,Bool.or_self] at hres
                    cases trc with
                    | nil => simp at hres
                    | cons tag tr1 =>
                      dsimp only at hres
                      by_cases ht0 : Nat.beq tag 0 = true
                      · simp only [ht0,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hres
                        cases hk00 : jc u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (k2 u Z op a b) nz zc op
                            (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) false false 0 tr1 with
                        | none => rw [hk00] at hres;simp at hres
                        | some tr2 =>
                          rw [hk00] at hres;dsimp only at hres
                          cases hk10 : jc u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (k2 u Z op a b) nz zc op
                              (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) true false 1 tr2 with
                          | none => rw [hk10] at hres;simp at hres
                          | some tr3 =>
                            rw [hk10] at hres;dsimp only at hres
                            cases hk01 : jc u Z mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S a b (k2 u Z op a b) nz zc op
                                (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) false true 1 tr3 with
                            | none => rw [hk01] at hres;simp at hres
                            | some tr4 =>
                              rw [hk01] at hres;dsimp only at hres
                              cases ka <;> cases kb
                              · exact hkp_sound false false 0 tr1 rfl rfl rfl (by simp [hk00])
                              · exact hkp_sound false true 1 tr3 rfl rfl rfl (by simp [hk01])
                              · exact hkp_sound true false 1 tr2 rfl rfl rfl (by simp [hk10])
                              · exact hkp_sound true true 2 tr4 rfl rfl rfl (by simp [hres])
                      · have htf : Nat.beq tag 0 = false := Bool.eq_false_iff.mpr ht0
                        simp only [htf,Bool.not_false,↓reduceIte] at hres
                        cases h1r : jy u rk a b (k2 u Z op a b) false false S rfZ rfL nz zc (tag - 1)
                        · rw [h1r] at hres;simp at hres
                        · exact wf hRF hs ha hb hab hcn (fun h => by cases h) (fun h => by cases h) rest
                            (by simp at hlen;omega) hrest hr h1r
                · exact ih_op (op + 1) tr' (by omega) (by omega) hops_c
          have hwalk_all : ∀ xs : List Nat,xs.Pairwise (· < ·) → a ∈ xs → b ∈ xs → ∀ tr0,
              (we u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp
                (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) xs tr0).isSome = true → False := by
            intro xs
            induction xs with
            | nil => intro _ hax _ _ _;simp at hax
            | cons x0 bs ih_xs =>
              intro hpw hax hbx tr0 hall
              unfold we at hall
              have hx0_lt : ∀ y ∈ bs,x0 < y := fun y hy => List.rel_of_pairwise_cons hpw hy
              have hpw_bs := (List.pairwise_cons.mp hpw).2
              cases hpw1 : x8 u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp x0
                  (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) bs tr0 with
              | none => rw [hpw1] at hall;simp at hall
              | some tr1 =>
                rw [hpw1] at hall
                simp only [List.mem_cons] at hax hbx
                rcases hax with rfl | ha_bs
                · rcases hbx with rfl | hb_bs
                  · omega
                  · suffices ∀ ys : List Nat,b ∈ ys → ∀ try0,
                        (x8 u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a
                          (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) ys try0).isSome = true → False from
                      this bs hb_bs tr0 (by simp [hpw1])
                    intro ys;induction ys with
                    | nil => intro hby _ _;simp at hby
                    | cons y0 ys' ih_ys =>
                      intro hby try0 hp_w
                      unfold x8 at hp_w
                      cases hop1 : kw u Z (jt u Z tab) mask mpts rfZ rfL rk (rk + 1 - (S.length - 1)) S nz zc lkOut lkA lkB lkOp a y0
                          (q8 u Z (jt u Z tab) mask mpts rfZ rfL rk) 0 (km u) try0 with
                      | none => rw [hop1] at hp_w;simp at hp_w
                      | some try1 =>
                        rw [hop1] at hp_w
                        rcases List.mem_cons.mp hby with rfl | hy_ys
                        · exact hstep_ops a b try0 rfl rfl (by simp [hop1])
                        · exact ih_ys hy_ys try1 hp_w
                · rcases hbx with rfl | hb_bs
                  · exact absurd (hx0_lt a ha_bs) (by omega)
                  · exact ih_xs hpw_bs ha_bs hb_bs tr1 hall
          exact hwalk_all S hs ha hb tr hchk
def chkSubsT (u : Bool) (Z target mask : Nat) (pts mpts rfZ rfL : List Nat) (k : Nat) :
    List Nat → List Nat → List Nat → Option (List Nat)
  | rem,cur,tr =>
    if !k0 u Z mask (cur ++ rem) pts then some tr
    else match rem with
      | [] =>
        if cur.isEmpty || Nat.blt k (cur.length - 1) || q1 rfZ rfL cur k then some tr
        else q8 u Z target mask mpts rfZ rfL k cur
          (List.replicate rfZ.length 0) (rfZ.map (jo cur)) 0 0 0 0 tr
      | v :: vs =>
        match chkSubsT u Z target mask pts mpts rfZ rfL k vs cur tr with
        | none => none
        | some tr1 => chkSubsT u Z target mask pts mpts rfZ rfL k vs (cur ++ [v]) tr1
lemma xk {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
    (hZ : Z ≤ full64) (hPM : qm u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hRF : k6 u Z tab rfZ rfL) (k : Nat) :
    ∀ (rem cur tr : List Nat),
      (cur ++ rem).Pairwise (· < ·) →
      (chkSubsT u Z (jt u Z tab) mask pts mpts rfZ rfL k rem cur tr).isSome = true →
      ∀ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀.Pairwise (· < ·) → (∀ w ∈ S₀,w ∈ ur u Z) →
        (∀ w ∈ cur,w ∈ S₀) → (∀ w ∈ S₀,w ∈ cur ++ rem) →
        steps.length ≤ k →
        kc u Z (jt u Z tab) 0 0 0 0 S₀ steps → False := by
  intro rem
  induction rem with
  | nil =>
    intro cur tr hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    have hEq : S₀ = cur := zg hS0pw (by simpa using hcpw) (fun w => ⟨by simpa using hS0c w,hcurS w⟩)
    subst hEq
    unfold chkSubsT at hchk
    simp only [List.append_nil] at hchk
    by_cases hv : (!k0 u Z mask S₀ pts) = true
    · simp only [Bool.not_eq_true'] at hv
      exact zo hZ hPM (fun _ h => h) hv hpor
    · simp only [hv,Bool.false_eq_true,↓reduceIte] at hchk
      by_cases hskip : (S₀.isEmpty || Nat.blt k (S₀.length - 1) || q1 rfZ rfL S₀ k) = true
      · simp only [Bool.or_eq_true,List.isEmpty_iff,Nat.blt_eq] at hskip
        rcases hskip with (h_em | h_gt) | h_rf
        · subst h_em
          cases steps with
          | nil => simp [kc] at hpor
          | cons st _ => rcases st with ⟨a,_,_,_,_⟩;exact absurd hpor.2.1 (by simp)
        · have := z4 hpor;omega
        · exact z2 hZ hRF hS0pw hS0v hlen hpor h_rf
      · simp only [hskip,Bool.false_eq_true,↓reduceIte] at hchk
        exact xo hZ hPM hmpts hRF k S₀ (List.replicate rfZ.length 0) (rfZ.map (jo S₀)) 0 0 0 0 tr hchk
          steps hlen hpor (qt hZ hRF hS0pw hS0v hpor)
  | cons v vs ih =>
    intro cur tr hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    unfold chkSubsT at hchk
    by_cases hv : (!k0 u Z mask (cur ++ v :: vs) pts) = true
    · simp only [Bool.not_eq_true'] at hv
      exact zo hZ hPM hS0c hv hpor
    · simp only [hv,Bool.false_eq_true,↓reduceIte] at hchk
      cases hc1 : chkSubsT u Z (jt u Z tab) mask pts mpts rfZ rfL k vs cur tr with
      | none => rw [hc1] at hchk;simp at hchk
      | some tr1 =>
        rw [hc1] at hchk
        have hpw_skip : (cur ++ vs).Pairwise (· < ·) := by
          refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hcpw).1,
            (List.pairwise_cons.mp (List.pairwise_append.mp hcpw).2.1).2,fun a ha b hb => ?_⟩
          exact (List.pairwise_append.mp hcpw).2.2 a ha b (List.mem_cons_of_mem _ hb)
        have hpw_keep : ((cur ++ [v]) ++ vs).Pairwise (· < ·) := by
          have heq : (cur ++ [v]) ++ vs = cur ++ v :: vs := by simp [List.append_assoc]
          rw [heq];exact hcpw
        by_cases hvS : v ∈ S₀
        · exact ih (cur ++ [v]) tr1 hpw_keep hchk S₀ steps hS0pw hS0v
            (fun w hw => by simp at hw;rcases hw with hw | rfl;exact hcurS w hw;exact hvS)
            (fun w hw => by have hw1 := hS0c w hw;simp at hw1 ⊢;tauto) hlen hpor
        · exact ih cur tr hpw_skip (by simp [hc1]) S₀ steps hS0pw hS0v hcurS
            (fun w hw => by
              have hw1 := hS0c w hw;simp at hw1 ⊢
              rcases hw1 with hw_c | rfl | hw_vs
              · left;exact hw_c
              · exact absurd hw hvS
              · right;exact hw_vs) hlen hpor
end SynthesisBounds
namespace TableRestriction
open SynthesisBounds
abbrev q5 := List (Nat × Nat × Nat)
def uf (Z : Nat) (pool : List Nat) : q5 → List Nat
  | [] => pool
  | (a,b,d)::ds => uf Z (k2 true Z d a b :: pool) ds
def kk (Z : Nat) (pool : List Nat) : q5 → Bool
  | [] => true
  | (a,b,d)::ds => pool.contains a && pool.contains b && decide (d < 4) &&
      kk Z (k2 true Z d a b :: pool) ds
lemma qi (Z : Nat) (head : q5) (pool : List Nat) (tail : q5) (target : Nat)
    (h : kk Z pool head = true)
    (hv : qf true Z (uf Z pool head) tail target) :
    qf true Z pool (head ++ tail) target := by
  induction head generalizing pool with
  | nil => exact hv
  | cons g gs ih =>
    rcases g with ⟨a,b,d⟩
    simp only [kk,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ h.2 hv⟩
def vv (Z : Nat) : List Nat → List Nat → q5
  | _,[] => []
  | pool,code::codes =>
    let a := pool.getD (code % 32) 0
    let b := pool.getD (code / 32 % 32) 0
    let d := code / 1024
    (a,b,d)::vv Z (k2 true Z d a b :: pool) codes
def j1 (stride : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^stride * j1 stride n + 1
lemma xl (stride x : Nat) (hx : x < 2^stride) (n i j : Nat) (hj : j < stride) :
    (x * j1 stride n).testBit (stride*i+j) = if i < n then x.testBit j else false := by
  induction n generalizing i with
  | zero => simp [j1]
  | succ n ih =>
    have he : x * j1 stride (n+1) = 2^stride * (x * j1 stride n) + x := by
      rw [j1,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
    rw [he,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hi : ¬ stride*(i+1)+j < stride := by rw [Nat.mul_succ];omega
      have ht : stride*(i+1)+j-stride = stride*i+j := by rw [Nat.mul_succ];omega
      simpa only [hi,ite_false,ht,Nat.succ_lt_succ_iff] using ih i
def kr : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def kh : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
lemma vx : kr = j1 64 65 := by decide +kernel
lemma vl : kh = j1 65 64 := by decide +kernel
def q3 (w : Nat) : Nat := (w % 2^64) * kr
def u4 (w : Nat) : Nat := (w % 2^65) * kh
lemma jd (s n x i : Nat) (hs : 0 < s) :
    ((x % 2^s) * j1 s n).testBit i =
        if i/s < n then x.testBit (i % s) else false := by
  have e := xl s (x % 2^s) (Nat.mod_lt _ (Nat.two_pow_pos _))
    n (i/s) (i % s) (Nat.mod_lt _ hs)
  rwa [Nat.div_add_mod,Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt _ hs),
    Bool.true_and] at e
lemma jb (w i : Nat) : (q3 w).testBit i =
    if i/64 < 65 then w.testBit (i % 64) else false := by
  rw [q3,vx,jd _ _ _ _ (by decide)]
lemma k5 (w i : Nat) : (u4 w).testBit i =
    if i/65 < 64 then w.testBit (i % 65) else false := by
  rw [u4,vl,jd _ _ _ _ (by decide)]
def opposing (Z tab : Nat) : Nat :=
  q3 (Z &&& tab) &&& u4 (Z ^^^ (Z &&& tab))
def xz (w : Nat) : Nat := q3 w ^^^ u4 w
def w3 : List Nat → Nat
  | [] => 0
  | w :: ws => xz w ||| w3 ws
lemma vo {w i : Nat} {ws : List Nat} (hw : w ∈ ws)
    (hd : (xz w).testBit i = true) : (w3 ws).testBit i = true := by
  induction ws with
  | nil => simp at hw
  | cons a tl ih =>
    rw [w3,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hm
    · exact Or.inl hd
    · exact Or.inr (ih hm)
abbrev Ticket := Nat × Nat × Nat × List Nat
abbrev uo := Nat × Nat × List Nat
def jn (v : uo) : Ticket :=
  let base := jg true v.1
  let setup := vv v.1 base v.2.2
  (v.1,v.2.1,setup.length,uf v.1 base setup)
def vg (Z tab : Nat) (v : uo) : Bool :=
  let base := jg true v.1
  let setup := vv v.1 base v.2.2
  decide (v.1 ≤ full64) && (v.1 &&& Z == v.1) && !jv true v.1 tab && kk v.1 base setup
def ValidTicket (Z tab : Nat) (v : Ticket) : Prop :=
  v.1 ≤ full64 ∧ v.1 &&& Z = v.1 ∧ !jv true v.1 tab = true ∧ LowU true v.1 tab v.2.1 ∧
  ∃ setup,kk v.1 (jg true v.1) setup = true ∧ setup.length = v.2.2.1 ∧
    uf v.1 (jg true v.1) setup = v.2.2.2
lemma wv {Z tab : Nat} {v : uo}
    (basic : vg Z tab v = true) (floor : LowU true v.1 tab v.2.1) :
    ValidTicket Z tab (jn v) := by
  simp only [vg,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at basic
  exact ⟨basic.1.1.1,basic.1.1.2,basic.1.2,floor,_,basic.2,rfl,rfl⟩
def jw (small : Nat) (pool : List Nat) (jh lower : Nat) : List Nat → Nat → Bool
  | [],lost => Nat.blt jh (lower + lost)
  | w :: ws,lost =>
    if jv true small w then jw small pool jh lower ws (lost+1)
    else pool.contains (jt true small w) && jw small pool jh lower ws lost
lemma vm {small : Nat} {pool : List Nat} {jh lower : Nat} {ws : List Nat} {lost : Nat}
    (ok : jw small pool jh lower ws lost = true) :
    ws.all (fun w => jv true small w || pool.contains (jt true small w)) = true ∧
    jh < lower + lost + jo ws small := by
  induction ws generalizing lost with
  | nil => simpa [jw,jo,Nat.blt_eq] using ok
  | cons w ws ih =>
    cases hc : jv true small w <;> simp only [jw,hc,Bool.false_eq_true,↓reduceIte,
      Bool.and_eq_true] at ok
    · obtain ⟨holds,size⟩ := ih ok.2
      exact ⟨by simpa [List.all_cons,hc] using And.intro ok.1 holds,
        by simpa [jo,List.filter_cons,hc] using size⟩
    · obtain ⟨holds,size⟩ := ih ok
      exact ⟨by simpa [List.all_cons,hc] using holds,
        by simpa [jo,List.filter_cons,hc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using size⟩
def lookupBlock {α : Type} (blocks : List (List α)) (i : Nat) : Option α := do
  let b ← blocks[i/16]?
  b[i % 16]?
lemma fromBlock {α : Type} {blocks : List (List α)} {i : Nat} {a : α}
    (h : lookupBlock blocks i = some a) : ∃ b ∈ blocks,a ∈ b := by
  unfold lookupBlock at h
  cases hb : blocks[i/16]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    exact ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? h⟩
def jm (bits : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x % 2^bits) :: jm bits n (x >>> bits)
def xr (first : Nat) (rules : List (List (Nat × Nat))) : Nat → Nat → List Nat → List Nat
  | 0,sym,tail => sym :: tail
  | d+1,sym,tail =>
    if sym < first then sym :: tail else
      match lookupBlock rules (sym-first) with
      | some (a,b) => xr first rules d a (xr first rules d b tail)
      | none => sym :: tail
def k7 (first depth : Nat) (rules : List (List (Nat × Nat))) (words : List Nat) : List Nat :=
  words.foldr (xr first rules depth) []
abbrev Codebook := Nat × Nat × Nat × List (List (Nat × Nat))
def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => if v ≤ 1 then [] else (v % 2^bits) :: unpack bits n (v >>> bits)
def SectionOK (f : Nat → Bool) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => f i = true ∧ SectionOK f (i+1) k
lemma sectionResult {f : Nat → Bool} {k i : Nat} (h : SectionOK f i k) :
    ∀ j,i ≤ j → j < i+k → f j = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro j lo hi
    by_cases eq : j = i
    · subst j
      exact h.1
    · exact ih h.2 j (by omega) (by omega)
lemma sectionAppend {f : Nat → Bool} {i a b : Nat} (h : SectionOK f i a)
    (rest : SectionOK f (i+a) b) : SectionOK f i (a+b) := by
  induction a generalizing i with
  | zero => simpa using rest
  | succ a ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,ih h.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest)⟩
def y3 (prices : List (Nat × Nat)) (code : Nat) : uo :=
  let p := prices.getD (code % 1024) (0,0)
  (p.1,p.2,unpack 12 12 ((code >>> 10)+1))
def ruleBlock (bits n word : Nat) : List (Nat × Nat) :=
  (jm (bits+bits) n word).map fun v => (v % 2^bits,v >>> bits)
def verifiedPrices (tab : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p::ps => LowU true p.1 tab p.2 ∧ verifiedPrices tab ps
lemma wp {tab : Nat} {ps : List (Nat × Nat)} (h : verifiedPrices tab ps) :
    ∀ p ∈ ps,LowU true p.1 tab p.2 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h.1
    · exact ih h.2 p hm
def ya (Z tab : Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all (fun p => decide (p.1 ≤ full64) && (p.1 &&& Z == p.1) && !jv true p.1 tab)
lemma yw {Z tab : Nat} {ps : List (Nat × Nat)} (base : verifiedPrices tab ps)
    (ok : ya Z tab ps = true) : k6 true Z tab (ps.map Prod.fst) (ps.map Prod.snd) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [ya,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact ⟨⟨ok.1.1.1,ok.1.1.2,ok.1.2,base.1⟩,ih base.2 ok.2⟩
end TableRestriction
namespace PaidCircuit
open SynthesisBounds PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev j8 (v : Nat) := jt false full64 v
abbrev inv (v : Nat) := v ^^^ full64
abbrev j7 (d a b : Nat) := k2 false full64 d a b
inductive j6 (t : Nat) : Finset Nat → Nat → Nat → Prop where
  | done : j6 t {t} 0 0
  | binary {D : Finset Nat} {k n : Nat} (a b d : Nat) (op : d < 2) (diff : a ≠ b)
      (used : j7 d a b ∈ D) (freshA : j7 d a b ≠ a) (freshB : j7 d a b ≠ b)
      (proper : jv false full64 (j7 d a b) = false) (rest : j6 t D k n) :
      j6 t (insert a (insert b (D.erase (j7 d a b)))) (k+1) n
  | invert {D : Finset Nat} {k n : Nat} (a : Nat) (used : inv a ∈ D)
      (fresh : inv a ≠ a) (proper : jv false full64 (inv a) = false)
      (rest : j6 t D k n) : j6 t (insert a (D.erase (inv a))) k (n+1)
def Can (t : Nat) (pool : List Nat) (bins negs : Nat) : Prop :=
  ∃ (S : Finset Nat) (k n : Nat),S ⊆ pool.toFinset ∧ k ≤ bins ∧ n ≤ negs ∧ j6 t S k n
lemma kq {t k n B N pool} (h : Can t pool k n) (hk : k ≤ B) (hn : n ≤ N) :
    Can t pool B N := by
  obtain ⟨S,x,y,hs,hx,hy,r⟩ := h
  exact ⟨S,x,y,hs,hx.trans hk,hy.trans hn,r⟩
lemma x7 {D : Finset Nat} {c : Nat} {pool : List Nat} (h : D ⊆ (c::pool).toFinset) :
    D.erase c ⊆ pool.toFinset := by
  intro x hx
  have m := h (Finset.mem_of_mem_erase hx)
  simp only [List.toFinset_cons,Finset.mem_insert] at m
  exact m.resolve_left (Finset.ne_of_mem_erase hx)
lemma qc {t k n pool c} (h : Can t (c :: pool) k n) (hc : c ∈ pool) : Can t pool k n := by
  simpa only [Can,List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr hc)] using h
lemma ud {d a : Nat} (hd : d < 2) (fixed : j8 a = a) : j7 d a a = a := by
  rcases Nat.lt_succ_iff.mp hd |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h | h
  · simpa [h,k2,opU] using fixed
  · simpa [h,k2,opU] using fixed
lemma v0 {t k n pool a b d} (ha : a ∈ pool) (hb : b ∈ pool) (hd : d < 2)
    (fixed : j8 a = a) (fresh : j7 d a b ∉ pool) (proper : jv false full64 (j7 d a b) = false)
    (h : Can t (j7 d a b :: pool) k n) : Can t pool (k+1) n := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : j7 d a b ∈ S
  · have da : j7 d a b ≠ a := fun h => fresh (h.symm ▸ ha)
    have db : j7 d a b ≠ b := fun h => fresh (h.symm ▸ hb)
    have ab : a ≠ b := by
      rintro rfl
      exact da (ud hd fixed)
    exact ⟨_,x+1,y,Finset.insert_subset (List.mem_toFinset.mpr ha)
      (Finset.insert_subset (List.mem_toFinset.mpr hb) (x7 hs)),
      by omega,hy,.binary _ _ _ hd ab used da db proper run⟩
  · have he := x7 hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,by omega,hy,run⟩
lemma uq {t k n pool a} (ha : a ∈ pool) (fresh : inv a ∉ pool)
    (proper : jv false full64 (inv a) = false) (h : Can t (inv a :: pool) k n) :
    Can t pool k (n+1) := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : inv a ∈ S
  · have da : inv a ≠ a := fun h => fresh (h.symm ▸ ha)
    exact ⟨_,x,y+1,Finset.insert_subset (List.mem_toFinset.mpr ha) (x7 hs),
      hx,by omega,.invert _ used da proper run⟩
  · have he := x7 hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,hx,by omega,run⟩
lemma qk (w : Nat) : j8 (j8 w) = j8 w := ul false (Nat.le_refl _) (Nat.and_self _)
lemma q7 (w : Nat) : j8 (inv w) = inv (j8 w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [j8,inv,jt,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_and]
  cases full64.testBit i <;> cases w.testBit i <;> rfl
lemma q6 (w : Nat) : jv false full64 (inv w) = jv false full64 w := by
  have h := xq (w := w) (u := true) (Z := full64) (Nat.le_refl _) rfl
  have ht := congrArg (jv true full64) h
  change jv true full64 (w ^^^ full64) = jv true full64 w
  simpa only [vu true (Nat.le_refl full64)] using ht
lemma w4 {C : Circuit} {tab : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf tab x) :
    j8 ((w0 C.gates varTabs).getD C.output 0) = j8 tab := by
  have hbit : ((w0 C.gates varTabs).getD C.output 0) &&& full64 = tab &&& full64 := by
    apply Nat.eq_of_testBit_eq;intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · rw [ym hp,ym hp]
      have hev := zi C legal varTabs C.output p hp
      have hcmp := computes (j9 p)
      unfold Circuit.eval fOf at hcmp
      rw [ks ⟨p,hp⟩] at hcmp
      have hrm : varTabs.map (fun w => w.testBit p) = List.ofFn (j9 p) := by
        have hvl : varTabs.length = 6 := by decide
        apply List.ext_getElem
        · simp [hvl]
        · intro j hj1 hj2
          have hjv : j < varTabs.length := by simp at hj1;exact hj1
          simp only [List.getElem_map,List.getElem_ofFn,j9]
          have hge : varTabs[j] = varTabs.getD j 0 := by simp [List.getD,hjv]
          rw [hge]
      rw [hrm] at hev
      exact hev.trans hcmp
    · have hf64 : full64 < 2 ^ 64 := by rw [qw];omega
      have hfp : full64.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and,hfp]
  exact hbit
def qg (pool : List Nat) (v : Nat) : Prop := jv false full64 v = true ∨ j8 v ∈ pool
lemma wl {ws pool : List Nat} (h : ∀ w ∈ ws,qg pool w) (i : Nat) :
    qg pool (ws.getD i 0) := by
  cases e : ws[i]? with
  | none => left;simp [List.getD,e,jv]
  | some w => simpa only [List.getD,e,Option.getD_some] using h w (List.mem_of_getElem? e)
lemma xa {pool w a} (h : qg pool w) : qg (a::pool) w :=
  h.imp_right (List.mem_cons_of_mem _)
lemma wx (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (ws pool : List Nat),(∀ w ∈ ws,qg pool w) → (∀ w ∈ pool,j8 w = w) →
      ∀ i t,j8 ((w0 gs ws).getD i 0) = t → jv false full64 t = false →
        Can t pool (gs.countP (fun g => !jp g)) (gs.countP jp) := by
  induction gs with
  | nil =>
    intro ws pool avail _ i t eq proper
    change j8 (ws.getD i 0) = t at eq
    rcases wl avail i with ht | hm
    · have fixed := vu false (w := ws.getD i 0) (Nat.le_refl full64)
      rw [← eq] at proper
      exact Bool.noConfusion (ht.symm.trans (fixed.symm.trans proper))
    · exact ⟨{t},0,0,Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (eq ▸ hm)),by simp,by simp,.done⟩
  | cons g rest ih =>
    intro ws pool avail fixed i t eq proper
    have hg := legal g (by simp)
    have hr : ∀ q ∈ rest,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q h => legal q (List.mem_cons_of_mem _ h)
    let v := vi g ws
    have next (P : List Nat) (old : ∀ w ∈ ws,qg P w)
        (new : qg P v) (fix : ∀ w ∈ P,j8 w = w) :
        Can t P (rest.countP (fun q => !jp q)) (rest.countP jp) := by
      apply ih hr (ws ++ [v]) P _ fix i t eq proper
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact old w hw
      · simpa only [List.mem_singleton.mp hw] using new
    have skip (ok : qg pool v) : Can t pool
        ((g :: rest).countP fun q => !jp q) ((g :: rest).countP jp) := by
      apply kq (next pool avail ok fixed) <;> simp only [List.countP_cons] <;> split <;> omega
    by_cases ht : jv false full64 v = true
    · exact skip (Or.inl ht)
    by_cases hm : j8 v ∈ pool
    · exact skip (Or.inr hm)
    have fv : jv false full64 (j8 v) = false := by
      rw [vu false (Nat.le_refl full64)]
      exact Bool.eq_false_iff.mpr ht
    have expand := next (j8 v :: pool) (fun w h => xa (avail w h))
      (Or.inr List.mem_cons_self) (fun w h => (List.mem_cons.mp h).elim
        (fun e => e ▸ qk v) (fixed w))
    cases hn : jp g with
    | false =>
      obtain h | h | ⟨_,a,ha,b,hb,d,hd,eqv⟩ := yk false g hg.1 hg.2 (fun _ => hn) ws pool
        (wl avail)
      · exact (ht h).elim
      · exact (hm h).elim
      · change j8 v = j7 d a b at eqv
        rw [eqv] at expand hm fv
        have ok := v0 ha hb hd (fixed a ha) hm fv expand
        simpa only [List.countP_cons,hn,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok
    | true =>
      have go : g.op = .not := by cases z : g.op <;> simp_all [jp]
      cases es : g.inputs with
      | nil =>
        exact (ht (by simp [v,vi,go,es,jv])).elim
      | cons j restInputs =>
        have ev : v = inv (ws.getD j 0) := by simp [v,inv,vi,go,es]
        have eqv : j8 v = inv (j8 (ws.getD j 0)) := ev ▸ q7 _
        rcases wl avail j with h | h
        · exact (ht (ev ▸ (q6 _).trans h)).elim
        · rw [eqv] at expand hm fv
          have ok := uq h hm fv expand
          simpa only [List.countP_cons,hn,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok
lemma wj {C : Circuit} {t : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf t x)
    (fixed : j8 t = t) (proper : jv false full64 t = false) :
    Can t varTabs (C.gates.countP (fun g => !jp g)) (C.gates.countP jp) := by
  apply wx C.gates legal varTabs varTabs _ _ C.output t ((w4 legal computes).trans fixed) proper
  · intro w hw
    right
    have : ∀ a ∈ varTabs,j8 a = a := by decide +kernel
    rwa [this w hw]
  · decide +kernel
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds
abbrev j5 (u v : Nat) (w : Nat) : Prop := w.testBit u = true → w.testBit v = true
def kz (S : Finset Nat) (u v : Nat) : Prop := ∀ w ∈ S,j5 u v w
lemma j6.card_bound {t S k n} (r : j6 t S k n) : S.card ≤ k + 1 := by
  induction r with
  | done => simp
  | @binary D k n a b d _ _ used _ _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (insert b (D.erase (j7 d a b)))
    have j := Finset.card_insert_le b (D.erase (j7 d a b))
    omega
  | @invert D k n a used _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (D.erase (inv a))
    omega
lemma kj {u v a b d : Nat} (hu : u < 64) (hv : v < 64) (hd : d < 2)
    (ha : j5 u v a) (hb : j5 u v b) : j5 u v (j7 d a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · simpa only [j5,j7,k2,jt,Bool.false_eq_true,ite_false,opU,ite_true,decide_true,
      Nat.testBit_and,qv u hu,qv v hv,Bool.and_true,Bool.and_eq_true] using
      (fun h : a.testBit u = true ∧ b.testBit u = true => And.intro (ha h.1) (hb h.2))
  · simpa only [j5,j7,k2,jt,Bool.false_eq_true,ite_false,opU,one_ne_zero,ite_true,
      Nat.testBit_and,Nat.testBit_or,qv u hu,qv v hv,Bool.and_true,Bool.or_eq_true] using
      (fun h : a.testBit u = true ∨ b.testBit u = true => h.imp ha hb)
lemma ky {u v a : Nat} (hu : u < 64) (hv : v < 64) (h : j5 v u a) : j5 u v (inv a) := by
  simp only [j5,inv,yl hu,yl hv,Bool.not_eq_true'] at *
  cases eu : a.testBit u <;> cases ev : a.testBit v <;> simp_all
lemma wi {u v a b d} {D : Finset Nat} (hu : u < 64) (hv : v < 64) (hd : d<2)
    (o : kz (insert a (insert b (D.erase (j7 d a b)))) u v) : kz D u v := by
  intro w hw
  by_cases same : w = j7 d a b
  · rw [same]
    exact kj hu hv hd (o a (by simp)) (o b (by simp))
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)))
lemma wq {u v a} {D : Finset Nat} (hu : u < 64) (hv : v < 64)
    (o : kz (insert a (D.erase (inv a))) u v) (back : j5 v u a) : kz D u v := by
  intro w hw
  by_cases same : w = inv a
  · exact same ▸ ky hu hv back
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩))
lemma j6.equal_rows {t S k n} (r : j6 t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (o : kz S u v) (o' : kz S v u) : j5 u v t ∧ j5 v u t := by
  induction r with
  | done => exact ⟨o t (by simp),o' t (by simp)⟩
  | binary a b d hd _ _ _ _ _ _ ih => exact ih (wi hu hv hd o) (wi hv hu hd o')
  | invert a _ _ _ _ ih =>
    exact ih (wq hu hv o (o' a (by simp))) (wq hv hu o' (o a (by simp)))
lemma j6.mono_rows {t S k n} (r : j6 t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (zero : n = 0) (o : kz S u v) : j5 u v t := by
  induction r with
  | done => exact o t (by simp)
  | binary a b d hd _ _ _ _ _ _ ih => exact ih zero (wi hu hv hd o)
  | invert => omega
lemma j6.one_inversion {t S k n} (r : j6 t S k n) {p q u v : Nat}
    (hp : p < 64) (hq : q < 64) (hu : u < 64) (hv : v < 64)
    (bound : n ≤ 1) (o₁ : kz S p q) (o₂ : kz S q u) (o₃ : kz S u v) :
    j5 p q t ∨ j5 u v t := by
  induction r with
  | done => exact Or.inl (o₁ t (by simp))
  | binary a b d hd _ _ _ _ _ _ ih =>
    exact ih bound (wi hp hq hd o₁) (wi hq hu hd o₂) (wi hu hv hd o₃)
  | invert a _ _ _ rest _ =>
    by_cases m : a.testBit q = true
    · have up := o₂ a (by simp) m
      exact Or.inr (rest.mono_rows hu hv (by omega) (wq hu hv o₃ (fun _ => up)))
    · exact Or.inl (rest.mono_rows hp hq (by omega) (wq hp hq o₁ (fun h => (m h).elim)))
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds
abbrev j3 (R w : Nat) := jt true R w
abbrev kp (R w : Nat) := jv true R w
def jh (R w : Nat) : Nat := if kp R w then 1 else 0
def ju (R : Nat) (S : Finset Nat) : Nat := ∑ w ∈ S,jh R w
lemma yx {R a b d : Nat} (hR : R ≤ full64) (hd : d < 2) :
    j3 R (j7 d a b) = k2 true R d a b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · exact xn hR
  · exact xn hR
lemma v8 {R a b : Nat} (hR : R ≤ full64) (h : j3 R a = j3 R b) :
    kp R a = kp R b := by
  exact (vu true hR (w := a)).symm.trans ((congrArg (kp R) h).trans (vu true hR (w := b)))
lemma w5 (R w : Nat) (D : Finset Nat) :
    ju R (insert w D) ≤ ju R D + jh R w := by
  by_cases hw : w ∈ D
  · rw [Finset.insert_eq_of_mem hw]
    omega
  · simp only [ju,Finset.sum_insert hw,Nat.add_comm,Nat.le_refl]
lemma un {R w : Nat} {D : Finset Nat} (used : w ∈ D) :
    ju R (D.erase w) + jh R w = ju R D := by
  exact Finset.sum_erase_add _ _ used
lemma ux {R c a b : Nat} {D : Finset Nat} (used : c ∈ D) :
    ju R (insert a (insert b (D.erase c))) + jh R c ≤ ju R D + jh R a + jh R b := by
  have h₁ := w5 R a (insert b (D.erase c))
  have h₂ := w5 R b (D.erase c)
  have h₃ := un (R := R) used
  omega
lemma ua {t k n R : Nat} (hR : R ≤ full64) (ht : kp R t = false)
    {live : Finset Nat} (run : j6 t live k n) (pool : List Nat)
    (covers : ∀ w ∈ live,kp R w = false → j3 R w ∈ pool) :
    ∃ p,p.length + ju R live ≤ k ∧ qf true R pool p (j3 R t) := by
  induction run generalizing pool with
  | done =>
    exact ⟨[],by simp [ju,jh,ht],covers t (by simp) ht⟩
  | @invert D k n a used _ _ _ ih =>
    have eq := xq (u := true) (Z := R) (w := a) hR rfl
    have ec := v8 hR eq
    have priced : jh R (inv a) = jh R a := by simp only [jh,ec]
    have z₁ := w5 R a (D.erase (inv a))
    have z₂ := un (R := R) used
    obtain ⟨p,plen,prog⟩ := ih pool (by
      intro w hw wn
      by_cases same : w = inv a
      · subst w
        rw [show j3 R (inv a) = j3 R a from eq]
        exact covers a (by simp) (ec.symm.trans wn)
      · exact covers w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)) wn)
    exact ⟨p,by omega,prog⟩
  | @binary D k n a b d op _ used _ _ _ _ ih =>
    let c := j7 d a b
    have projected : j3 R c = k2 true R d a b := yx hR op
    have opr : d < km true := by change d < 4;omega
    have old (w : Nat) (hw : w ∈ D) (fresh : w ≠ c) (hwnt : kp R w = false) : j3 R w ∈ pool :=
      covers w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fresh,hw⟩))) hwnt
    have z := ux (R := R) (a := a) (b := b) used
    change _ + jh R c ≤ _ at z
    by_cases frozen : kp R a = true ∨ kp R b = true
    · have tri := y7 hR opr frozen
      have choice : kp R c = true ∨ j3 R c = j3 R a ∨ j3 R c = j3 R b := by
        rcases tri with tc | ca | cb
        · left
          exact (vu true hR (w := c)).symm.trans ((congrArg (kp R) projected).trans tc)
        · right;left
          exact projected.trans ((xu hR).symm.trans ((kv true hR).mp ca))
        · right;right
          exact projected.trans ((xu hR).symm.trans ((kv true hR).mp cb))
      have cz : jh R a + jh R b ≤ jh R c + 1 := by
        rcases choice with sc | sa | sb
        · unfold jh
          rw [sc]
          cases kp R a <;> cases kp R b <;> decide
        · have ca := v8 hR sa
          unfold jh
          rw [ca]
          cases kp R a <;> cases kp R b <;> decide
        · have cb := v8 hR sb
          unfold jh
          rw [cb]
          cases kp R a <;> cases kp R b <;> decide
      obtain ⟨p,plen,prog⟩ := ih pool (by
        intro w hw wn
        by_cases same : w = c
        · subst w
          rcases choice with q | q | q
          · exact Bool.noConfusion (q.symm.trans wn)
          · rw [q]
            exact covers a (by simp) ((v8 hR q).symm.trans wn)
          · rw [q]
            exact covers b (by simp) ((v8 hR q).symm.trans wn)
        · exact old w hw same wn)
      exact ⟨p,by omega,prog⟩
    · have az : kp R a = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inl h))
      have bz : kp R b = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inr h))
      have za : jh R a = 0 := by simp [jh,az]
      have zb : jh R b = 0 := by simp [jh,bz]
      obtain ⟨e,he,heq⟩ := zy hR hR (Nat.and_self R) opr (a := a) (b := b)
      let x := j3 R a
      let y := j3 R b
      have normC : j3 R c = k2 true R e x y := projected.trans heq
      obtain ⟨p,plen,prog⟩ := ih (j3 R c :: pool) (by
        intro w hw wn
        by_cases same : w = c
        · rw [same];exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old w hw same wn))
      refine ⟨(x,y,e) :: p,by simp only [List.length_cons];omega,?_⟩
      exact ⟨covers a (by simp) az,covers b (by simp) bz,he,normC ▸ prog⟩
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
lemma wy {t : Nat} {state : List Nat} {k n : Nat} (hp : j6 t state.toFinset k n) :
    opposing full64 t &&& w3 state = opposing full64 t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases row : (opposing full64 t).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    simp only [opposing,Nat.testBit_and,jb,k5,Bool.and_eq_true] at row
    by_cases hi : i/64 < 65
    · by_cases hj : i/65 < 64
      · simp only [hi,hj,ite_true,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at row
        have hq : full64.testBit (i % 65) = true ∧ t.testBit (i % 65) = false := by
          cases a : full64.testBit (i % 65) <;> cases b : t.testBit (i % 65) <;> simp_all
        have psmall : i % 64 < 64 := Nat.mod_lt _ (by decide)
        have qsmall : i % 65 < 64 := by
          by_contra! tooBig
          have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : full64 < 2^64)
            (Nat.pow_le_pow_right (by decide) tooBig))
          exact Bool.noConfusion (hq.1.symm.trans z)
        by_contra hn
        have same (w : Nat) (hw : w ∈ state) : w.testBit (i % 64) = w.testBit (i % 65) := by
          by_contra ne
          apply hn
          apply vo hw
          simp only [xz,Nat.testBit_xor,jb,k5,hi,hj,ite_true]
          cases x : w.testBit (i % 64) <;> cases y : w.testBit (i % 65) <;> simp_all
        have go := hp.equal_rows psmall qsmall
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)) ▸ hv)
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)).symm ▸ hv)
        exact Bool.noConfusion ((go.1 row.1.2).symm.trans hq.2)
      · simp [hj] at row
    · simp [hi] at row
lemma uy {d a b : Nat} (hd : d < 2) : j7 d a b = j7 d b a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · change j8 (a &&& b) = j8 (b &&& a)
    rw [Nat.and_comm a b]
  · change j8 (a ||| b) = j8 (b ||| a)
    rw [Nat.or_comm a b]
lemma kn {xs : List Nat} {D : Finset Nat} {a b c : Nat}
    (before : xs.toFinset = insert a (insert b (D.erase c))) (used : c ∈ D) :
    (u6 xs a b c (decide (a ∈ D)) (decide (b ∈ D))).toFinset = D := by
  ext w
  have index : w ∈ xs ↔ w = a ∨ w = b ∨ (w ≠ c ∧ w ∈ D) := by
    rw [← List.mem_toFinset,before]
    simp
  simp only [List.mem_toFinset,x5,decide_eq_true_eq,index]
  by_cases ha : w = a <;> by_cases hb : w = b <;> by_cases hc : w = c <;> simp_all
abbrev vc := Nat × Nat × List Nat
def ji (t bins : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ bins+1) && (opposing full64 t &&& w3 xs == opposing full64 t)
lemma w6 {t bins n k : Nat} {xs : List Nat} (nodup : xs.Nodup) (live : j6 t xs.toFinset k n)
    (budget : k ≤ bins) : ji t bins xs = true := by
  have card := live.card_bound
  rw [List.toFinset_card_of_nodup nodup] at card
  simp only [ji,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨by omega,wy live⟩
def Excludes (t : Nat) (p : vc) : Prop :=
  ∀ k n,k ≤ p.1 → n ≤ p.2.1 → ¬ j6 t p.2.2.toFinset k n
lemma ug {R : Nat} {xs : List Nat} (distinct : xs.Nodup) :
    ju R xs.toFinset = jo xs R := by
  induction xs with
  | nil => simp [ju,jo]
  | cons w ws ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons]
    have hsum : ju R (insert w ws.toFinset) = jh R w + ju R ws.toFinset :=
      Finset.sum_insert (by simpa using nw : w ∉ ws.toFinset)
    rw [hsum,ih nd]
    cases oh : jv true R w <;> simp only [jo,jh,kp,oh,List.filter_cons_of_neg,
      List.filter_cons_of_pos,Bool.false_eq_true,not_false_eq_true,ite_false,ite_true,List.length_cons,
      Nat.zero_add,Nat.add_comm]
lemma excludes_ticket {t : Nat} {p : vc} {v : Ticket}
    (distinct : p.2.2.Nodup) (valid : ValidTicket full64 t v)
    (ok : jw v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0 = true) : Excludes t p := by
  rcases v with ⟨r,l,price,pool⟩
  rcases valid with ⟨zr,_,proper,floor,setup,setupOK,plen,produces⟩
  obtain ⟨cover,budget⟩ := vm ok
  intro k n hk hn run
  have targetFree : kp r t = false := by
    change (!jv true r t) = true at proper
    cases z : jv true r t <;> simp_all [kp]
  obtain ⟨path,short,good⟩ := ua zr targetFree run pool (by
    intro w hw h
    have covered := List.all_eq_true.mp cover w (List.mem_toFinset.mp hw)
    simpa only [h,Bool.false_or,List.contains_iff_mem] using covered)
  have belongs := qi r setup (jg true r) path (j3 r t) setupOK (produces.symm ▸ good)
  have low := floor (setup ++ path) belongs
  rw [List.length_append,plen] at low
  rw [ug distinct] at short
  change p.1 + price < l + 0 + jo p.2.2 r at budget
  change l ≤ price + path.length at low
  change path.length + jo p.2.2 r ≤ k at short
  omega
def k8 (s : List Nat) (a b : Nat) : Bool :=
  s.all fun w => !(w.testBit a) || w.testBit b
lemma v1 {xs : List Nat} {a b : Nat} (h : k8 xs a b = true) : kz xs.toFinset a b := by
  intro w hw ha
  have m := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  simpa only [ha,Bool.not_true,Bool.false_or] using m
def uz (t : Nat) (p : vc) (code : Nat) : Bool :=
  let a := code % 64
  let b := code/64 % 64
  let c := code/4096 % 64
  let d := code/262144 % 64
  t.testBit a && !t.testBit b && k8 p.2.2 a b &&
    (p.2.1 == 0 || (p.2.1 == 1 && t.testBit c && !t.testBit d &&
      k8 p.2.2 b c && k8 p.2.2 c d))
lemma ub {t code : Nat} {p : vc} (h : uz t p code = true) : Excludes t p := by
  simp only [uz,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨pa,pb⟩,ab⟩,h⟩ := h
  have small (v : Nat) : v % 64 < 64 := Nat.mod_lt _ (by decide)
  intro k n hk hn run
  rcases h with z | ⟨⟨⟨⟨one,pc⟩,pd⟩,bc⟩,cd⟩
  · have m := run.mono_rows (small _) (small _) (by omega) (v1 ab)
    exact Bool.noConfusion ((m pa).symm.trans pb)
  · rcases run.one_inversion (small _) (small _) (small _) (small _) (by omega)
        (v1 ab) (v1 bc) (v1 cd) with m | m
    · exact Bool.noConfusion ((m pa).symm.trans pb)
    · exact Bool.noConfusion ((m pc).symm.trans pd)
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
abbrev Blocks (α : Type) := List (List α)
def valuesOf (symbols : Blocks Nat) (width word : Nat) : vc :=
  (word % 16,word / 16 % 16,(jm width (word / 256 % 16) (word / 4096)).map
    (fun i => (lookupBlock symbols i).getD 0))
def k4 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && k4 f as bs
  | _,_ => false
lemma vp {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (ok : k4 f as bs = true) {b : β} (hb : b ∈ bs) : ∃ a,f a b = true := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [k4]
  | cons a as ih =>
    cases bs with
    | nil => simp at hb
    | cons b' bs =>
      simp only [k4,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hb with rfl | tail
      · exact ⟨a,ok.1⟩
      · exact ih ok.2 tail
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
lemma v7 (u flip : Bool) (Z tab mask : Nat) (pts mpts rfZ rfL : List Nat) (k : Nat) (trP : List Nat)
    (hB : jj u flip Z tab mask pts rfZ rfL = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hSub : k6 u Z tab rfZ rfL)
    (hChk : (chkSubsT u Z (jt u Z tab) mask pts mpts rfZ rfL k (ur u Z) [] trP).isSome = true) :
    LowU u Z tab (k + 1) := by
  intro P hP
  by_contra hlt
  have hle : P.length ≤ k := by omega
  unfold jj at hB
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hB
  have hZ : Z ≤ full64 := by omega
  have hnt : !jv u Z tab = true := by
    have : jv u Z tab = false := hB.1.1.1.1.2
    simp [this]
  have hTnot : jt u Z tab ∉ ur u Z := by
    intro hm
    have ha : (ur u Z).any (· == jt u Z tab) = true := List.any_eq_true.mpr ⟨_,hm,by simp⟩
    rw [ha] at hB;simp at hB
  have hPM : qm u flip Z tab mask pts = true := hB.2
  obtain ⟨S₀,steps,hS0,hS0pw,hpor,hslen⟩ := zj hZ hnt hTnot hP
  exact xk hZ hPM hmpts hSub k (ur u Z) [] trP
    (z6 (jg u Z)) hChk S₀ steps hS0pw hS0 (fun _ h => by simp at h)
    (fun w hw => by simpa using hS0 w hw) (by omega) hpor
def vy (t z h : Nat) (cuts : List (Nat × Nat)) (trace : List Nat) : Bool :=
  let pos := t &&& z
  let neg := z ^^^ pos
  let p := (List.range 64).filter (fun i => pos.testBit i)
  let n := (List.range 64).filter (fun i => neg.testBit i)
  let flip := decide (n.length < p.length)
  let pts := if flip then n else p
  let mask := if flip then pos else neg
  let rz := cuts.map Prod.fst
  let rl := cuts.map Prod.snd
  ya z t cuts && jj true flip z t mask pts rz rl &&
    (chkSubsT true z (jt true z t) mask pts (pts.map (2 ^ ·)) rz rl h
      (ur true z) [] trace).isSome
lemma w2 {t z h : Nat} {rs : List (Nat × Nat)} {tr : List Nat}
    (prices : verifiedPrices t rs) (ok : vy t z h rs tr = true) :
    LowU true z t (h+1) := by
  simp only [vy,Bool.and_eq_true] at ok
  exact v7 true _ z t _ _ _ _ _ h tr ok.1.2 rfl (yw prices ok.1.1) ok.2
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction PEqualNP.MetaComplexity
def qu (t : Nat) : Bool :=
  varTabs.sublists.all fun s => s == varTabs ||
    (opposing full64 t &&& w3 s != opposing full64 t)
lemma ve {t S k n} (all : qu t = true) (live : j6 t S k n)
    (sub : S ⊆ varTabs.toFinset) : S = varTabs.toFinset := by
  let xs := varTabs.filter (fun v => v ∈ S)
  have same : xs.toFinset = S := by
    ext i
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have available : xs ∈ varTabs.sublists := List.mem_sublists.mpr List.filter_sublist
  have choice := List.all_eq_true.mp all xs available
  have separated := wy (same.symm ▸ live : j6 t xs.toFinset k n)
  change (xs == varTabs || (opposing full64 t &&& w3 xs != opposing full64 t)) = true at choice
  rw [separated] at choice
  have eq : xs = varTabs := by simpa using choice
  exact same.symm.trans (congrArg List.toFinset eq)
lemma vn {r t price k n : Nat} {S : Finset Nat} (rz : r ≤ full64)
    (useful : kp r t = false) (value : LowU true r t price)
    (sub : S ⊆ varTabs.toFinset) (live : j6 t S k n) : price ≤ k := by
  obtain ⟨p,plen,prog⟩ := ua rz useful live (jg true r) (by
    intro w hw proper
    exact z3 rz (List.mem_toFinset.mp (sub hw)) (by simp [proper]))
  have floor := value p prog
  omega
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
def prepare (prices : List (Nat × Nat)) (codes : Blocks Nat) : Blocks Ticket :=
  codes.map (List.map fun i => jn (y3 prices i))
def ja (t : Nat) (prices : List (Nat × Nat)) (i : Nat) : Bool :=
  decide (i % 1024 < prices.length) && vg full64 t (y3 prices i)
lemma ready_prices {prices : List (Nat × Nat)} {codes : Blocks Nat} {t : Nat}
    (floors : verifiedPrices t prices) (ok : codes.all (fun bs => bs.all (ja t prices)) = true) :
    ∀ b ∈ prepare prices codes,∀ v ∈ b,ValidTicket full64 t v := by
  intro b hb v hv
  obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok bs hbs) i hi
  simp only [ja,Bool.and_eq_true,decide_eq_true_eq] at h
  apply wv h.2
  have m : prices.getD (i % 1024) (0,0) ∈ prices := by
    simp only [List.getD,List.getElem?_eq_getElem h.1,Option.getD_some,List.getElem_mem]
  exact wp floors _ m
def uu (g : Codebook) (code : Nat) : List Nat :=
  k7 g.1 g.2.1 g.2.2.2 (unpack g.2.2.1 20000 code)
def tapeAt (g : Codebook) (bl : Blocks Nat) (i : Nat) : List Nat :=
  uu g ((lookupBlock bl i).getD 1)
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction
inductive BitTree where
  | leaf (value : Nat)
  | fork (zero one : BitTree)
def BitTree.read : BitTree → Nat → Nat × Nat
  | .leaf v,bits => (v,bits)
  | .fork l r,bits =>
    if bits % 2 = 0 then l.read (bits >>> 1) else r.read (bits >>> 1)
def lengthClass (c : Nat) : Nat × Nat :=
  if c < 8 then (c+3,0) else if c = 28 then (258,0) else
    let bits := c/4-1
    (3 + ((4+c % 4) <<< bits),bits)
def distanceClass (c : Nat) : Nat × Nat :=
  if c < 4 then (c+1,0) else
    let bits := c/2-1
    (1 + ((2+c % 2) <<< bits),bits)
def w9 (history length distance : Nat) : Nat :=
  if length ≤ distance then
    let width := 6*length
    let slice := (history >>> (6*(distance-length))) % (1 <<< width)
    (history <<< width) ||| slice
  else
    let width := 6*distance
    let cycle := history % (1 <<< width)
    let repeats := length/distance
    let rest := length % distance
    let total := width*repeats
    let copies := cycle * (((1 <<< total)-1) / ((1 <<< width)-1))
    let tailBits := cycle >>> (6*(distance-rest))
    (((history <<< total) ||| copies) <<< (6*rest)) ||| tailBits
def readHistory (symbol distance : BitTree) : Nat → Nat → Nat → Nat
  | 0,_,history => history
  | fuel+1,word,history =>
    if word ≤ 1 then history else
      let (tag,next) := symbol.read word
      if tag < 64 then readHistory symbol distance fuel next ((history <<< 6) ||| tag) else
        let len := lengthClass (tag-64)
        let n := len.1 + next % (1 <<< len.2)
        let (key,remBits) := distance.read (next >>> len.2)
        let dist := distanceClass key
        let d := dist.1 + remBits % (1 <<< dist.2)
        readHistory symbol distance fuel (remBits >>> dist.2) (w9 history n d)
def readTrace (symbol distance : BitTree) (word : Nat) : List Nat :=
  (unpack 6 20000 (readHistory symbol distance 12000 word 1)).reverse
def qq (f : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | i,n+1 => f i && qq f (i+1) n
lemma rangeSound {f : Nat → Bool} {i n : Nat} (h : qq f i n = true) : SectionOK f i n := by
  induction n generalizing i with
  | zero => trivial
  | succ k ih =>
    simp only [qq,Bool.and_eq_true] at h
    exact ⟨h.1,ih h.2⟩
def floorTest (t : Nat) (domain : Nat → Nat × Nat) (cuts : Nat → List Nat)
    (trace : Nat → List Nat) (i : Nat) : Bool :=
  let v := domain i
  decide (0 < v.2) && (cuts i).all (fun j => j < i) &&
    vy t v.1 (v.2-1) ((cuts i).map domain) (trace i)
lemma pricesFromIndices {t : Nat} {domain : Nat → Nat × Nat} {xs : List Nat}
    (floor : ∀ j ∈ xs,LowU true (domain j).1 t (domain j).2) :
    verifiedPrices t (xs.map domain) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨floor _ (List.mem_cons_self ..),ih (fun j hj => floor j (List.mem_cons_of_mem _ hj))⟩
lemma floorTableSound {t count : Nat} {domain : Nat → Nat × Nat} {cuts trace : Nat → List Nat}
    (checked : SectionOK (floorTest t domain cuts trace) 0 count) :
    ∀ i < count,LowU true (domain i).1 t (domain i).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro less
    have good := sectionResult checked i (Nat.zero_le _) (by simpa using less)
    simp only [floorTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
    have m := w2 (pricesFromIndices (fun j hj => ih j (good.1.2 j hj) ((good.1.2 j hj).trans less))) good.2
    rwa [Nat.sub_add_cancel good.1.1] at m
end PaidCircuit
namespace PaidCircuit
open SynthesisBounds TableRestriction PEqualNP.MetaComplexity
lemma assembleLower2 {t r k : Nat} (hk : 3 ≤ k) (mask : j8 t = t) (proper : jv false full64 t = false)
    (start : qu t = true) (rz : r ≤ full64) (useful : kp r t = false)
    (floor : LowU true r t (k - 3))
    (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP jp)
    (two : Excludes t (k - 3,2,varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : k ≤ s := by
  obtain ⟨C,legal,size,computes⟩ := hs
  obtain ⟨S,b,n,sub,hb,hn,live⟩ := wj legal computes mask proper
  have essential := ve start live sub
  have binaries := vn rz useful floor sub live
  have negs := drop C legal computes
  have parts := wg C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  have h2 : C.gates.countP jp ≤ 2 := by omega
  exact two b n (show b ≤ k - 3 by omega) (show n ≤ 2 by omega) live
lemma assembleLower3 {t r k : Nat} (hk : 4 ≤ k) (mask : j8 t = t) (proper : jv false full64 t = false)
    (start : qu t = true) (rz : r ≤ full64) (useful : kp r t = false)
    (floor : LowU true r t (k - 4))
    (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP jp)
    (two : Excludes t (k - 3,2,varTabs)) (three : Excludes t (k - 4,3,varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : k ≤ s := by
  obtain ⟨C,legal,size,computes⟩ := hs
  obtain ⟨S,b,n,sub,hb,hn,live⟩ := wj legal computes mask proper
  have essential := ve start live sub
  have binaries := vn rz useful floor sub live
  have negs := drop C legal computes
  have parts := wg C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  by_cases h2 : C.gates.countP jp ≤ 2
  · exact two b n (show b ≤ k - 3 by omega) (show n ≤ 2 by omega) live
  · exact three b n (show b ≤ k - 4 by omega) (show n ≤ 3 by omega) live
def jl (w : Nat) : Nat := (w * kr) ^^^ (w * kh)
private lemma uv {w : Nat} (hw : w ≤ full64) : jl w = xz w := by
  have h64 : w < 2 ^ 64 := by rw [qw] at hw;omega
  have h65 : w < 2 ^ 65 := by omega
  unfold jl xz q3 u4
  rw [Nat.mod_eq_of_lt h64,Nat.mod_eq_of_lt h65]
private lemma xv (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← Nat.lor_assoc,Nat.lor_comm a b,Nat.lor_assoc]
private lemma ke (a : Nat) : 0 ||| a = a := by
  apply Nat.eq_of_testBit_eq;intro i;simp [Nat.testBit_or]
private lemma vw (a : Nat) : a ||| a = a := by
  apply Nat.eq_of_testBit_eq;intro i;simp [Nat.testBit_or]
private lemma zw (c : Nat) (l : List Nat) :
    w3 (k3 c l) = xz c ||| w3 l := by
  induction l with
  | nil => simp [k3,w3]
  | cons x xs ih =>
    unfold k3
    split_ifs with h1 h2
    · rfl
    · subst h2;simp only [w3];rw [← Nat.lor_assoc,vw]
    · simp only [w3,ih];rw [xv]
def qe (dps : List (Nat × Nat)) (a b : Nat) : Nat :=
  dps.foldl (fun acc p => if Nat.beq p.1 a || Nat.beq p.1 b then acc else acc ||| p.2) 0
private lemma xc (xs : List Nat) (a b acc : Nat) (hle : ∀ w ∈ xs,w ≤ full64) :
    (xs.map (fun w => (w,jl w))).foldl
      (fun ac p => if Nat.beq p.1 a || Nat.beq p.1 b then ac else ac ||| p.2) acc =
      acc ||| w3 (xs.filter (fun w => (w != a) && (w != b))) := by
  induction xs generalizing acc with
  | nil => simp [w3]
  | cons w ws ih =>
    have hw := hle w (List.mem_cons_self ..)
    have hws : ∀ x ∈ ws,x ≤ full64 := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons,List.foldl_cons,List.filter_cons]
    have hcond : (Nat.beq w a || Nat.beq w b) = !((w != a) && (w != b)) := by
      have ha_eq : (w != a) = !(Nat.beq w a) := rfl
      have hb_eq : (w != b) = !(Nat.beq w b) := rfl
      rw [ha_eq,hb_eq]
      cases Nat.beq w a <;> cases Nat.beq w b <;> rfl
    rw [hcond]
    cases hk : ((w != a) && (w != b))
    · simp only [Bool.not_false,↓reduceIte,Bool.false_eq_true]
      exact ih acc hws
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,w3,uv hw]
      rw [ih (acc ||| xz w) hws,Nat.lor_assoc]
private lemma wm (xs : List Nat) (a b : Nat) (hle : ∀ w ∈ xs,w ≤ full64) :
    qe (xs.map (fun w => (w,jl w))) a b =
      w3 (xs.filter (fun w => (w != a) && (w != b))) := by
  unfold qe
  rw [xc xs a b 0 hle,ke]
private lemma zd (xs : List Nat) (a b : Nat) (ha : a ∈ xs) (hab : a ≠ b) :
    w3 (xs.filter (fun w => w != b)) =
      xz a ||| w3 (xs.filter (fun w => (w != a) && (w != b))) := by
  induction xs with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hwb : (a != b) = true := bne_iff_ne.mpr hab
      simp only [hwb,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,w3]
      clear ih ha hab hwb
      induction ws with
      | nil => simp [w3]
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hyb : (y != b)
        · simp only [Bool.false_eq_true,Bool.and_false,↓reduceIte];exact ihy
        · by_cases hya : y = a
          · subst hya
            simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,w3]
            rw [← Nat.lor_assoc,vw];exact ihy
          · have hne : (y != a) = true := bne_iff_ne.mpr hya
            simp only [hne,Bool.true_and,↓reduceIte,w3]
            rw [xv,ihy,xv]
    · cases hwb : (w != b)
      · simp only [Bool.false_eq_true,Bool.and_false,↓reduceIte];exact ih ha'
      · by_cases hwa : w = a
        · subst hwa
          simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,w3]
          rw [ih ha',← Nat.lor_assoc,vw]
        · have hne : (w != a) = true := bne_iff_ne.mpr hwa
          simp only [hne,Bool.true_and,↓reduceIte,w3]
          rw [ih ha',xv]
private lemma yc {α : Type} {c : Bool} {x y : α} {xs : List α} (h : y ∈ xs) :
    y ∈ (if c = true then x :: xs else xs) := by
  cases c <;> simp [h]
def ki (opp bins negs nxs : Nat) (xs : List Nat) (a b dpa dpb covRest c : Nat) (tail : List vc) : List vc :=
  if !jv false full64 c && !j2 c xs then
    let dpc := jl c
    let k11 := if Nat.blt nxs (bins + 1) then (bins,negs,u6 xs a b c true true) :: tail else tail
    let c00 := covRest ||| dpc
    let ok00 := Nat.beq (opp &&& c00) opp
    let k01 :=
      if Nat.ble nxs (bins + 1) && (ok00 || Nat.beq (opp &&& (c00 ||| dpb)) opp) then
        (bins,negs,u6 xs a b c false true) :: k11
      else k11
    let k10 :=
      if Nat.ble nxs (bins + 1) && (ok00 || Nat.beq (opp &&& (c00 ||| dpa)) opp) then
        (bins,negs,u6 xs a b c true false) :: k01
      else k01
    if Nat.ble nxs (bins + 2) && ok00 then
      (bins,negs,u6 xs a b c false false) :: k10
    else k10
  else tail
private lemma ye {opp bins negs nxs a b dpa dpb covRest c : Nat} {xs : List Nat}
    {tail : List vc} {q : vc} (hq : q ∈ tail) :
    q ∈ ki opp bins negs nxs xs a b dpa dpb covRest c tail := by
  unfold ki
  cases (!jv false full64 c && !j2 c xs)
  · simpa using hq
  · simp only [↓reduceIte]
    exact yc (yc (yc (yc hq)))
def v4 (opp bins negs nxs : Nat) (xs : List Nat) (dps : List (Nat × Nat)) :
    List (Nat × Nat) → List vc
  | [] => []
  | (a,dpa) :: rest =>
    let rec inner : List (Nat × Nat) → List vc
      | [] => []
      | (b,dpb) :: bs =>
        let covRest := qe dps a b
        let t0 := inner bs
        let t1 := ki opp bins negs nxs xs a b dpa dpb covRest (a ||| b) t0
        ki opp bins negs nxs xs a b dpa dpb covRest (a &&& b) t1
    inner rest ++ v4 opp bins negs nxs xs dps rest
def qz (opp bins negs nxs : Nat) (xs : List Nat) (dps : List (Nat × Nat)) :
    List (Nat × Nat) → List vc
  | [] => []
  | (a,_) :: rest =>
    let t0 := qz opp bins negs nxs xs dps rest
    let c := a ^^^ full64
    if !jv false full64 c && !j2 c xs then
      let dpc := jl c
      let k1 := if Nat.blt nxs (bins + 1) then (bins,negs,u6 xs a a c true true) :: t0 else t0
      if Nat.ble nxs (bins + 1) && Nat.beq (opp &&& (qe dps a a ||| dpc)) opp then
        (bins,negs,u6 xs a a c false false) :: k1
      else k1
    else t0
def u7 (opp : Nat) (p : vc) : List vc :=
  let xs := p.2.2
  let nxs := xs.length
  let dps := xs.map (fun w => (w,jl w))
  (match p.1 with | 0 => [] | b+1 => v4 opp b p.2.1 nxs xs dps dps) ++
  (match p.2.1 with | 0 => [] | n+1 => qz opp p.1 n nxs xs dps dps)
private lemma zq {opp bins negs nxs a dpa b dpb : Nat} {xs : List Nat}
    {dps bs : List (Nat × Nat)} {q : vc}
    (hb : (b,dpb) ∈ bs)
    (hq : ∀ t0,q ∈ ki opp bins negs nxs xs a b dpa dpb (qe dps a b) (a &&& b)
                    (ki opp bins negs nxs xs a b dpa dpb (qe dps a b) (a ||| b) t0)) :
    q ∈ v4.inner opp bins negs nxs xs dps a dpa bs := by
  induction bs with
  | nil => simp at hb
  | cons y ys ih =>
    rcases y with ⟨by_,dpy⟩
    unfold v4.inner
    rcases List.mem_cons.mp hb with heq | hy
    · cases heq;exact hq _
    · exact ye (ye (ih hy))
private lemma xp {opp bins negs nxs a b : Nat} {xs l : List Nat} {dps : List (Nat × Nat)}
    {q : vc} (hl : l.Pairwise (· < ·)) (ha : a ∈ l) (hb : b ∈ l) (hab : a < b)
    (hq : ∀ t0,q ∈ ki opp bins negs nxs xs a b (jl a) (jl b) (qe dps a b) (a &&& b)
                    (ki opp bins negs nxs xs a b (jl a) (jl b) (qe dps a b) (a ||| b) t0)) :
    q ∈ v4 opp bins negs nxs xs dps (l.map (fun w => (w,jl w))) := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    obtain ⟨hx_lt,hpw⟩ := List.pairwise_cons.mp hl
    simp only [List.map_cons]
    unfold v4
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ rest := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact hb'
      exact List.mem_append_left _ (zq (List.mem_map.mpr ⟨b,hb',rfl⟩) hq)
    · have hb' : b ∈ rest := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · have := hx_lt a ha';omega
        · exact hb'
      exact List.mem_append_right _ (ih hpw ha' hb')
private lemma wh {opp bins negs nxs a : Nat} {xs l : List Nat} {dps : List (Nat × Nat)}
    {q : vc} (ha : a ∈ l)
    (hq : ∀ t0,let c := a ^^^ full64;
      q ∈ (if !jv false full64 c && !j2 c xs then
        let dpc := jl c
        let k1 := if Nat.blt nxs (bins + 1) then (bins,negs,u6 xs a a c true true) :: t0 else t0
        if Nat.ble nxs (bins + 1) && Nat.beq (opp &&& (qe dps a a ||| dpc)) opp then
          (bins,negs,u6 xs a a c false false) :: k1
        else k1
      else t0)) :
    q ∈ qz opp bins negs nxs xs dps (l.map (fun w => (w,jl w))) := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.map_cons]
    unfold qz
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hq _
    · have hrest := ih ha'
      dsimp only
      cases (!jv false full64 (x ^^^ full64) && !j2 (x ^^^ full64) xs)
      · simpa using hrest
      · simp only [↓reduceIte]
        exact yc (yc hrest)
private lemma yo {xs : List Nat} {a b c : Nat} {ka kb : Bool}
    (hpw : xs.Pairwise (· < ·)) (hab : a < b) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∉ xs) :
    (u6 xs a b c ka kb).length = xs.length - (if !ka then 1 else 0) - (if !kb then 1 else 0) + 1 := by
  have hcf : c ∉ xs.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have h1 := zv hcf
  have h2 := (zt (yh hpw) (Nat.ne_of_lt hab) ha hb ka kb).1
  unfold u6;rw [h1,h2]
private lemma x4 (l : List Nat) (a : Nat) (hnd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun w => w != a)).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    obtain ⟨hx,hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.length_cons]
      rw [List.filter_eq_self.mpr (fun y hy => by simp only [bne_iff_ne,ne_eq];exact fun h => hx (h ▸ hy))]
    · have hxa : x ≠ a := fun h => hx (h ▸ ha')
      simp only [bne_iff_ne,ne_eq,hxa,not_false_eq_true,↓reduceIte,List.length_cons]
      have := ih hnd' ha';omega
private lemma yb {xs : List Nat} {a c : Nat} {keep : Bool}
    (hpw : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hc : c ∉ xs) :
    (u6 xs a a c keep keep).length = xs.length - (if !keep then 1 else 0) + 1 := by
  have hcf : c ∉ xs.filter (fun w => (w != a || keep) && (w != a || keep)) :=
    fun h => hc (List.mem_filter.mp h).1
  have h1 := zv hcf
  have hfilt : (xs.filter (fun w => (w != a || keep) && (w != a || keep))).length =
      xs.length - (if !keep then 1 else 0) := by
    cases keep
    · simp only [Bool.or_false,Bool.and_self,Bool.not_false,↓reduceIte]
      have := x4 xs a (yh hpw) ha;omega
    · simp
  unfold u6;rw [h1,hfilt]
private lemma zk {c : Nat} {xs : List Nat} (h : c ∉ xs) : j2 c xs = false := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    unfold j2
    have hne : Nat.beq w c = false := by
      rw [Bool.eq_false_iff];intro heq;exact h (Nat.eq_of_beq_eq_true heq ▸ List.mem_cons_self ..)
    rw [hne,Bool.false_or]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
private lemma xt {a b : Nat} (ha : a ≤ full64) : a &&& b ≤ full64 := by
  have h1 : a &&& b ≤ a := Nat.and_le_left
  omega
private lemma wt {a b : Nat} (ha : a ≤ full64) (hb : b ≤ full64) : a ||| b ≤ full64 := by
  have h64 : a < 2 ^ 64 := by rw [qw] at ha;omega
  have hb64 : b < 2 ^ 64 := by rw [qw] at hb;omega
  have hor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow h64 hb64
  rw [qw];omega
private lemma x3 {a : Nat} (ha : a ≤ full64) : a ^^^ full64 ≤ full64 := by
  have h64 : a < 2 ^ 64 := by rw [qw] at ha;omega
  have hf64 : full64 < 2 ^ 64 := by rw [qw];omega
  have hxor : a ^^^ full64 < 2 ^ 64 := Nat.xor_lt_two_pow h64 hf64
  rw [qw] at hxor ⊢;omega
private lemma w8 {a b : Nat} (ha : a ≤ full64) (hb : b ≤ full64) :
    j7 0 a b = a &&& b ∧ j7 1 a b = a ||| b := by
  constructor
  · change (a &&& b) &&& full64 = a &&& b
    have hle := xt (b := b) ha
    apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.testBit_and]
    rcases Nat.lt_or_ge i 64 with hi | hi
    · rw [qv i hi,Bool.and_true]
    · have hlt : a &&& b < 2 ^ 64 := by rw [qw] at hle;omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)),Bool.false_and]
  · change (a ||| b) &&& full64 = a ||| b
    have hle := wt ha hb
    apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.testBit_and]
    rcases Nat.lt_or_ge i 64 with hi | hi
    · rw [qv i hi,Bool.and_true]
    · have hlt : a ||| b < 2 ^ 64 := by rw [qw] at hle;omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)),Bool.false_and]
private lemma ww {opp bins negs a b c : Nat} {xs : List Nat} {ka kb : Bool} {tail : List vc}
    (hpw : xs.Pairwise (· < ·)) (hle : ∀ w ∈ xs,w ≤ full64) (hc64 : c ≤ full64)
    (hab : a < b) (ha : a ∈ xs) (hb : b ∈ xs) (hfr : c ∉ xs) (hpr : jv false full64 c = false)
    (hlen : (u6 xs a b c ka kb).length ≤ bins + 1)
    (hcov : opp &&& w3 (u6 xs a b c ka kb) = opp) :
    (bins,negs,u6 xs a b c ka kb) ∈
      ki opp bins negs xs.length xs a b (jl a) (jl b) (qe (xs.map (fun w => (w,jl w))) a b) c tail := by
  have hok : (!jv false full64 c && !j2 c xs) = true := by
    simp only [hpr,zk hfr,Bool.not_false,Bool.and_self]
  have hlenE := yo hpw hab ha hb hfr (ka := ka) (kb := kb)
  rw [hlenE] at hlen
  have hrest := wm xs a b hle
  have hdp_a := uv (hle a ha)
  have hdp_b := uv (hle b hb)
  have hdp_c := uv hc64
  unfold ki
  simp only [hok,↓reduceIte]
  cases ka <;> cases kb
  · simp only [Bool.not_false,↓reduceIte] at hlen
    have h00_eq : qe (xs.map fun w => (w,jl w)) a b ||| jl c = w3 (u6 xs a b c false false) := by
      unfold u6;rw [zw,hrest,hdp_c,Nat.lor_comm]
      have hff : xs.filter (fun w => (w != a || false) && (w != b || false)) = xs.filter (fun w => (w != a) && (w != b)) := by
        congr 1;funext w;simp
      rw [hff]
    have hok00 : Nat.beq (opp &&& (qe (xs.map fun w => (w,jl w)) a b ||| jl c)) opp = true := by
      rw [h00_eq,hcov];exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 2) = true := Nat.ble_eq.mpr (by omega)
    simp only [hble,hok00,Bool.and_self,↓reduceIte];exact List.mem_cons_self ..
  · simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hlen
    have h01_eq : (qe (xs.map fun w => (w,jl w)) a b ||| jl c) ||| jl b = w3 (u6 xs a b c false true) := by
      unfold u6;rw [zw,hrest,hdp_c,hdp_b]
      have hfb : xs.filter (fun w => (w != a || false) && (w != b || true)) = xs.filter (fun w => w != a) := by
        congr 1;funext w;simp
      rw [hfb,zd xs b a hb (Nat.ne_of_gt hab)]
      have hcomm : xs.filter (fun w => (w != b) && (w != a)) = xs.filter (fun w => (w != a) && (w != b)) := by
        congr 1;funext w;exact Bool.and_comm _ _
      rw [hcomm]
      apply Nat.eq_of_testBit_eq;intro i
      simp only [Nat.testBit_or];cases (w3 (xs.filter (fun w => (w != a) && (w != b)))).testBit i <;>
        cases (xz c).testBit i <;> cases (xz b).testBit i <;> rfl
    have hok01 : Nat.beq (opp &&& ((qe (xs.map fun w => (w,jl w)) a b ||| jl c) ||| jl b)) opp = true := by
      rw [h01_eq,hcov];exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
    apply yc;apply yc
    simp only [hble,hok01,Bool.or_true,Bool.and_self,↓reduceIte];exact List.mem_cons_self ..
  · simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hlen
    have h10_eq : (qe (xs.map fun w => (w,jl w)) a b ||| jl c) ||| jl a = w3 (u6 xs a b c true false) := by
      unfold u6;rw [zw,hrest,hdp_c,hdp_a]
      have hfa : xs.filter (fun w => (w != a || true) && (w != b || false)) = xs.filter (fun w => w != b) := by
        congr 1;funext w;simp
      rw [hfa,zd xs a b ha (Nat.ne_of_lt hab)]
      apply Nat.eq_of_testBit_eq;intro i
      simp only [Nat.testBit_or];cases (w3 (xs.filter (fun w => (w != a) && (w != b)))).testBit i <;>
        cases (xz c).testBit i <;> cases (xz a).testBit i <;> rfl
    have hok10 : Nat.beq (opp &&& ((qe (xs.map fun w => (w,jl w)) a b ||| jl c) ||| jl a)) opp = true := by
      rw [h10_eq,hcov];exact Nat.beq_refl opp
    have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
    apply yc
    simp only [hble,hok10,Bool.or_true,Bool.and_self,↓reduceIte];exact List.mem_cons_self ..
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hlen
    have hblt : Nat.blt xs.length (bins + 1) = true := Nat.blt_eq.mpr (by omega)
    apply yc;apply yc;apply yc
    simp only [hblt,↓reduceIte];exact List.mem_cons_self ..
lemma wd {t : Nat} {p : vc} (sorted : p.2.2.Pairwise (· < ·))
    (hle : ∀ w ∈ p.2.2,w ≤ full64) (missing : t ∉ p.2.2)
    (allNext : ∀ q ∈ u7 (opposing full64 t) p,q.2.2.Nodup → Excludes t q) : Excludes t p := by
  rcases p with ⟨bins,ns,xs⟩
  intro k n hk hn run
  change k ≤ bins at hk
  change n ≤ ns at hn
  change t ∉ xs at missing
  change xs.Pairwise (· < ·) at sorted
  change ∀ w ∈ xs,w ≤ full64 at hle
  generalize before : xs.toFinset = S at run
  cases run with
  | done =>
    apply missing;rw [← List.mem_toFinset,before];simp
  | @binary D j i a b d op ab used fa fb prop rest =>
    cases bins with
    | zero => omega
    | succ budget =>
      have cap : j ≤ budget := by omega
      suffices ∀ (a' b' : Nat),a' < b' →
          xs.toFinset = insert a' (insert b' (D.erase (j7 d a' b'))) →
          j7 d a' b' ∈ D → j7 d a' b' ≠ a' → j7 d a' b' ≠ b' →
          jv false full64 (j7 d a' b') = false → False by
        rcases Nat.lt_or_gt_of_ne ab with lt | gt
        · exact this a b lt before used fa fb prop
        · have comm := uy (a := a) (b := b) op
          have rev : xs.toFinset = insert b (insert a (D.erase (j7 d b a))) := by
            rw [← comm,Finset.insert_comm b a,before]
          exact this b a gt rev (comm ▸ used) (comm ▸ fb) (comm ▸ fa) (comm ▸ prop)
      intro a' b' hab bef hus hfa hfb hpr
      have ha : a' ∈ xs := by rw [← List.mem_toFinset,bef];simp
      have hb : b' ∈ xs := by rw [← List.mem_toFinset,bef];simp
      have hfr : j7 d a' b' ∉ xs := by rw [← List.mem_toFinset,bef];simp [hfa,hfb]
      let ka := decide (a' ∈ D)
      let kb := decide (b' ∈ D)
      let c := j7 d a' b'
      let s := u6 xs a' b' c ka kb
      have hs : s.toFinset = D := kn bef hus
      have ssort : s.Pairwise (· < ·) := z8 sorted
      have yes := w6 (yh ssort) (hs.symm ▸ rest) cap
      simp only [ji,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
      have hraw := w8 (hle a' ha) (hle b' hb)
      have hmem : (budget,ns,s) ∈ v4 (opposing full64 t) budget ns xs.length xs (xs.map (fun w => (w,jl w))) (xs.map (fun w => (w,jl w))) := by
        apply xp sorted ha hb hab
        intro t0
        have h01 : d = 0 ∨ d = 1 := by omega
        rcases h01 with rfl | rfl
        · have hc_eq : j7 0 a' b' = a' &&& b' := hraw.1
          have hc64 : a' &&& b' ≤ full64 := xt (hle a' ha)
          have hfr' : a' &&& b' ∉ xs := hc_eq ▸ hfr
          have hpr' : jv false full64 (a' &&& b') = false := hc_eq ▸ hpr
          have hlen' : (u6 xs a' b' (a' &&& b') ka kb).length ≤ budget + 1 := hc_eq ▸ yes.1
          have hcov' : opposing full64 t &&& w3 (u6 xs a' b' (a' &&& b') ka kb) = opposing full64 t := hc_eq ▸ yes.2
          change (budget,ns,u6 xs a' b' (j7 0 a' b') ka kb) ∈ _
          rw [hc_eq]
          exact ww sorted hle hc64 hab ha hb hfr' hpr' hlen' hcov'
        · have hc_eq : j7 1 a' b' = a' ||| b' := hraw.2
          have hc64 : a' ||| b' ≤ full64 := wt (hle a' ha) (hle b' hb)
          have hfr' : a' ||| b' ∉ xs := hc_eq ▸ hfr
          have hpr' : jv false full64 (a' ||| b') = false := hc_eq ▸ hpr
          have hlen' : (u6 xs a' b' (a' ||| b') ka kb).length ≤ budget + 1 := hc_eq ▸ yes.1
          have hcov' : opposing full64 t &&& w3 (u6 xs a' b' (a' ||| b') ka kb) = opposing full64 t := hc_eq ▸ yes.2
          apply ye
          change (budget,ns,u6 xs a' b' (j7 1 a' b') ka kb) ∈ _
          rw [hc_eq]
          exact ww sorted hle hc64 hab ha hb hfr' hpr' hlen' hcov'
      exact allNext _ (List.mem_append_left _ hmem) (yh ssort) _ _ cap hn (hs.symm ▸ rest)
  | @invert D j i a used fa prop rest =>
    cases ns with
    | zero => omega
    | succ negs =>
      have ha : a ∈ xs := by rw [← List.mem_toFinset,before];simp
      have hfr : inv a ∉ xs := by rw [← List.mem_toFinset,before];simp [fa]
      let keep := decide (a ∈ D)
      let c := inv a
      let s := u6 xs a a c keep keep
      have b' : xs.toFinset = insert a (insert a (D.erase c)) := by simpa only [Finset.insert_idem] using before
      have hs : s.toFinset = D := kn b' used
      have ssort : s.Pairwise (· < ·) := z8 sorted
      have yes := w6 (yh ssort) (hs.symm ▸ rest) hk
      simp only [ji,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
      have hlenE := yb sorted ha hfr (keep := keep)
      have hlen1 := yes.1;rw [hlenE] at hlen1
      have hok : (!jv false full64 (a ^^^ full64) && !j2 (a ^^^ full64) xs) = true := by
        simp only [prop,zk hfr,Bool.not_false,Bool.and_self]
      have hmem : (bins,negs,s) ∈ qz (opposing full64 t) bins negs xs.length xs (xs.map (fun w => (w,jl w))) (xs.map (fun w => (w,jl w))) := by
        apply wh ha
        intro t0
        simp only [hok,↓reduceIte]
        change (bins,negs,u6 xs a a (a ^^^ full64) keep keep) ∈ _
        cases hkp : keep
        · simp only [s,c,hkp,Bool.not_false,↓reduceIte] at hlen1 yes
          have hble : Nat.ble xs.length (bins + 1) = true := Nat.ble_eq.mpr (by omega)
          have h0_eq : qe (xs.map fun w => (w,jl w)) a a ||| jl (a ^^^ full64) =
              w3 (u6 xs a a (a ^^^ full64) false false) := by
            unfold u6
            rw [zw,wm xs a a hle,uv (x3 (hle a ha)),Nat.lor_comm]
            have hff : xs.filter (fun w => (w != a || false) && (w != a || false)) = xs.filter (fun w => (w != a) && (w != a)) := by
              congr 1;funext w;simp
            rw [hff]
          have hok0 : Nat.beq (opposing full64 t &&& (qe (xs.map fun w => (w,jl w)) a a ||| jl (a ^^^ full64))) (opposing full64 t) = true := by
            rw [h0_eq,yes.2];exact Nat.beq_refl _
          simp only [hble,hok0,Bool.and_self,↓reduceIte];exact List.mem_cons_self ..
        · simp only [s,c,hkp,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hlen1
          have hblt : Nat.blt xs.length (bins + 1) = true := Nat.blt_eq.mpr (by omega)
          apply yc
          simp only [hblt,↓reduceIte];exact List.mem_cons_self ..
      exact allNext _ (List.mem_append_right _ hmem) (yh ssort) _ _ hk (show i ≤ negs by omega) (hs.symm ▸ rest)
def vk (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index code : Nat) (p : vc) : Bool :=
  let i := code / 3
  if code % 3 = 0 then
    match lookupBlock tickets i with
    | some v => jw v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0
    | none => false
  else if code % 3 = 1 then
    match lookupBlock drops i with
    | some rows => uz t p rows
    | none => false
  else
    match lookupBlock headers i with
    | some word => decide (i < index) && (valuesOf symbols width word == p)
    | none => false
def xb (t opp : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index header : Nat) (tags : List Nat) : Bool :=
  let p := valuesOf symbols width header
  decide (p.2.2.Pairwise (· < ·)) && p.2.2.all (fun w => Nat.ble w full64) && !j2 t p.2.2 &&
    k4 (vk t symbols headers drops width tickets index) tags (u7 opp p)
lemma yr {t opp width index head : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {tags : List Nat} (hopp : opp = opposing full64 t)
    (ready : ∀ b ∈ tickets,∀ v ∈ b,ValidTicket full64 t v)
    (previous : ∀ j < index,∀ h,lookupBlock headers j = some h → Excludes t (valuesOf symbols width h))
    (ok : xb t opp symbols headers drops width tickets index head tags = true) :
    Excludes t (valuesOf symbols width head) := by
  simp only [xb,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,Nat.ble_eq] at ok
  have hmiss : t ∉ (valuesOf symbols width head).2.2 := by
    intro hm
    have ha : j2 t (valuesOf symbols width head).2.2 = true := by
      generalize (valuesOf symbols width head).2.2 = xs at hm
      induction xs with
      | nil => simp at hm
      | cons w ws ih =>
        unfold j2;rcases List.mem_cons.mp hm with rfl | hm'
        · simp [Nat.beq_refl]
        · simp [ih hm']
    rw [ha] at ok;exact Bool.noConfusion ok.1.2
  apply wd ok.1.1.1 ok.1.1.2 hmiss
  intro p hp hnd
  rw [← hopp] at hp
  obtain ⟨code,h⟩ := vp ok.2 hp
  unfold vk at h
  dsimp only at h
  split at h
  · cases hi : lookupBlock tickets (code / 3) with
    | none => simp [hi] at h
    | some v =>
      rw [hi] at h
      obtain ⟨b,hb,hv⟩ := fromBlock hi
      exact excludes_ticket hnd (ready _ hb _ hv) h
  · split at h
    · cases hi : lookupBlock drops (code / 3) with
      | none => simp [hi] at h
      | some w => exact ub (by simpa [hi] using h)
    · cases hi : lookupBlock headers (code / 3) with
      | none => simp [hi] at h
      | some w =>
        simp only [hi,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        exact h.2 ▸ previous _ h.1 _ hi
def tableTestUltra (t opp : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (getTags : Nat → List Nat) (i : Nat) : Bool :=
  match lookupBlock headers i with
  | none => false
  | some head => xb t opp symbols headers drops width tickets i head (getTags i)
lemma table_sound_ultra {t opp width size : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {getTags : Nat → List Nat} (hopp : opp = opposing full64 t)
    (ready : ∀ b ∈ tickets,∀ v ∈ b,ValidTicket full64 t v)
    (checked : ∀ i < size,tableTestUltra t opp symbols headers drops width tickets getTags i = true) :
    ∀ i < size,∀ h,lookupBlock headers i = some h → Excludes t (valuesOf symbols width h) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi h hx
    have ok := checked i hi
    rw [tableTestUltra,hx] at ok
    exact yr hopp ready (fun j hj => ih j hj (hj.trans hi)) ok
end PaidCircuit


namespace CircuitTable127870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (12302516365513740608 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [18, 17]⟩], 19⟩

set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 14 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable127870


namespace Desk127870
open SynthesisBounds TableRestriction PaidCircuit

def target : Nat := 12302516365513740608
def oppT : Nat := 0x2aa251420100514080110123018041008aa8115181c05140a0104060c0e05040a2aa017060605140a811103230205000a8aa0151100011402a11402280001100aa2a0053400001400a915123a1000140aa8a0011d180414082a15042e0c04140aab200217060504020b95112b0201040aab8000151001000083a5140a0800000aabb002251400100821b115121a00100aaab402091c00140a093415040e04040aaab502221604040a831515110a010002aba5022814010002a19505140a000000aaa1122a04040000a9351115120010082ab0142a080510082b1516150404040a0ba4172a020504020b9517151001000283a1070a0805100083b5172514000000a1b003320a05140020b51539140010002834123c0a0114080835153e140404080a15063f0a0014020305171f140100020385032f0a001400818115170404000880a1122b12000400203015351805100a2030163a1c0000080814171d1e05040a8804172e1e000002020507171e05100aa301072b0e000000818103351605140aa880013a0a0000002020103d14011402aa30103e1a0400080910143f1c041400aa84061f0e0500020304070f160514002ba103070a05000881910103140504000aa000211a01100a213400301c05100002b010381e00140a8915101c1e05140000a4040e1e04140aa21506070e051400012103030601040aa895110102051400000000000000000
lemma oppT_eq : oppT = opposing full64 target := by decide +kernel
def traceSymbols : BitTree := (.fork (.fork (.fork (.leaf 0) (.leaf 65)) (.fork (.fork (.fork (.fork (.leaf 7) (.leaf 9)) (.fork (.leaf 72) (.leaf 5))) (.leaf 1)) (.fork (.fork (.leaf 34) (.fork (.fork (.leaf 15) (.fork (.leaf 76) (.leaf 21))) (.leaf 8))) (.leaf 66)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 22) (.fork (.fork (.leaf 79) (.leaf 49)) (.fork (.leaf 81) (.fork (.leaf 45) (.fork (.leaf 52) (.leaf 84)))))) (.leaf 40)) (.fork (.leaf 14) (.leaf 38))) (.leaf 3)) (.fork (.leaf 67) (.fork (.leaf 69) (.fork (.leaf 71) (.fork (.leaf 41) (.fork (.leaf 77) (.leaf 42))))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 13)) (.fork (.leaf 11) (.fork (.leaf 17) (.leaf 39)))) (.leaf 33)) (.fork (.leaf 2) (.fork (.leaf 4) (.fork (.leaf 37) (.fork (.leaf 16) (.leaf 74))))))) (.fork (.leaf 64) (.fork (.fork (.fork (.leaf 35) (.leaf 36)) (.leaf 32)) (.fork (.fork (.fork (.fork (.leaf 18) (.fork (.fork (.fork (.leaf 83) (.fork (.leaf 82) (.fork (.fork (.leaf 51) (.leaf 87)) (.leaf 50)))) (.leaf 78)) (.leaf 75))) (.leaf 12)) (.leaf 68)) (.fork (.fork (.leaf 10) (.fork (.fork (.leaf 19) (.leaf 20)) (.fork (.fork (.fork (.leaf 80) (.leaf 44)) (.fork (.leaf 23) (.fork (.leaf 48) (.fork (.fork (.leaf 89) (.leaf 92)) (.leaf 43))))) (.leaf 24)))) (.fork (.leaf 70) (.leaf 6))))))))
def traceDistances : BitTree := (.fork (.fork (.fork (.fork (.fork (.leaf 3) (.fork (.fork (.leaf 23) (.leaf 2)) (.fork (.leaf 24) (.fork (.fork (.leaf 26) (.leaf 25)) (.leaf 0))))) (.leaf 9)) (.leaf 12)) (.fork (.fork (.leaf 8) (.leaf 18)) (.fork (.fork (.leaf 19) (.leaf 7)) (.leaf 15)))) (.fork (.fork (.fork (.fork (.leaf 20) (.fork (.leaf 21) (.leaf 22))) (.leaf 11)) (.fork (.leaf 13) (.fork (.leaf 6) (.fork (.leaf 5) (.leaf 1))))) (.fork (.fork (.leaf 16) (.leaf 14)) (.fork (.leaf 10) (.fork (.leaf 4) (.leaf 17))))))
def domains : Blocks Nat := [
[0x31010000010100000,0x30101000001010000,0x30050000000500000,0x30300000003000000,0x3c000c00000000000,0x33000300000000000,0x30300030000000000,0x300c000c000000000,0x41010101010101010,0x40101010101010101,0x40050005000500050,0x45050000050500000,0x40505000005050000,0x40055000000550000,0x30000005500000055,0x30000000055550000],
[0x30000000000005555,0x4c000c000c000c000,0x43000300030003000,0x40300030003000300,0x400c000c000c000c0,0x43030000030300000,0x40303000003030000,0x30000303000003030,0x30000030300000303,0x43030303000000000,0x40303030300000000,0x30000000030303030,0x3cc000000cc000000,0x43300000033000000,0x300cc000000cc0000,0x4cc00cc0000000000],
[0x400cc00cc00000000,0x30000000033330000,0x40f0000000f000000,0x400f0000000f00000,0x3000000f0000000f0,0x40f000f0000000000,0x400f000f000000000,0x30000000000f000f0,0x40222022202220222,0x42220222022202220,0x42222202022222020,0x40202020222222222,0x42200222222002222,0x42222222200220022,0x41111110011111100,0x41111111111110000],
[0x51050105010501050,0x51010505010105050,0x55050101050501010,0x51010101050505050,0x55050505010101010,0x50050505000505050,0x55050005050500050,0x50050005050505050,0x55050505000500050,0x55050505050500000,0x50105010501050105,0x50501050105010501,0x50101050501010505,0x50505010105050101,0x50101010105050505,0x50505050501010101],
[0x40500050505000505,0x50505050005050500,0x40505050500000505,0x50505050505050000,0x4002a002a002a002a,0x400a800a800a800a8,0x4008800aa008800aa,0x400aa00aa00220022,0x400aa00a000aa00a0,0x4000a000a00aa00aa,0x50054005400540054,0x50044005500440055,0x50055004400550044,0x50050005500500055,0x50055005000550050,0x50050005000550055],
[0x50055005500500050,0x40055005500000055,0x50055005500550000,0x64545000045450000,0x61155000011550000,0x61111000055550000,0x45555000011110000,0x44444000055550000,0x60555000005550000,0x55505000055050000,0x65550000055500000,0x60505000055550000,0x65050000055550000,0x50055000055550000,0x55555000000550000,0x45555000055000000],
[0x40000115500001155,0x40000111100005555,0x40000055500000555,0x40000505500005055,0x40000555000005550,0x40000050500005555,0x40000505000005555,0x40000555500005050,0x40000005500005555,0x44545454500000000,0x41155115500000000,0x40555055500000000,0x45550555000000000,0x45050555500000000,0x45555550000000000,0x61030103010301030],
[0x73010301030103010,0x42020303020203030,0x53030202030302020,0x61010101030303030,0x63030303010101010,0x52020202030303030,0x53030303020202020,0x63000303030003030,0x50000303030303030,0x63030303000003030,0x73030303030300000,0x60301030103010301,0x50302030203020302,0x50101030301010303,0x50303010103030101,0x40202030302020303],
[0x60303020203030202,0x50101010103030303,0x60303030301010101,0x40202020203030303,0x50303030302020202,0x60300030303000303,0x50303030300030003,0x50300030003030303,0x50303030303000300,0x60303030300000303,0x60303030303030000,0x48800cc008800cc00,0x6cc00cc0088008800,0x6cc00c000cc00c000,0x6cc00cc00cc000000,0x600c800c800c800c8],
[0x4008800cc008800cc,0x400cc008800cc0088,0x500cc00cc00440044,0x600cc00cc00880088,0x4000c00cc000c00cc,0x600cc00c000cc00c0,0x4000c000c00cc00cc,0x500cc00cc000c000c,0x500cc00cc00c000c0,0x500cc000000cc00cc,0x600cc00cc00cc0000,0x52300230023002300,0x63200320032003200,0x53300110033001100,0x53300220033002200,0x41100110033003300],
[0x43300330011001100,0x53300330022002200,0x53300030033000300,0x63300300033003000,0x60300030033003300,0x53300000033003300,0x63300330033000000,0x52323000023230000,0x63232000032320000,0x51133000011330000,0x63311000033110000,0x61111000033330000,0x42222000033330000,0x60333000003330000,0x63330000033300000,0x60303000033330000],
[0x63030000033330000,0x53300000033330000,0x53333000033000000,0x43300333300000000,0x40000000032323232,0x40000000033332222,0x40000000003330333,0x40000000030333033,0x40000000033333030,0x40000000000333333,0x40000000033330033,0x40000000033333300,0x4f000f00050005000,0x4f000f000f0000000,0x700d000d000d000d0,0x600e000e000e000e0],
[0x400a000f000a000f0,0x60050005000f000f0,0x500a000a000f000f0,0x600c000f000c000f0,0x5000000f000f000f0,0x600f000f0000000f0,0x700f000f000f00000,0x50700070007000700,0x50f0005000f000500,0x50f000a000f000a00,0x50f000f0005000500,0x50f000f000a000a00,0x503000f0003000f00,0x50f0003000f000300,0x50f000c000f000c00,0x5030003000f000f00],
[0x50f000f0003000300,0x40c000c000f000f00,0x50f000f000c000c00,0x50f000f000f000000,0x57070000070700000,0x5d0d00000d0d00000,0x550f0000050f00000,0x5f0500000f0500000,0x550500000f0f00000,0x5f0f0000050500000,0x530f0000030f00000,0x530300000f0f00000,0x5f0f0000030300000,0x500f00000f0f00000,0x5f0f0000000f00000,0x40000707000007070],
[0x40000b0b00000b0b0,0x4000050f0000050f0,0x40000a0f00000a0f0,0x40000f0f000005050,0x40000a0a00000f0f0,0x4000030f0000030f0,0x4000030300000f0f0,0x40000f0f000003030,0x4000000f00000f0f0,0x40000f0f0000000f0,0x60d0d00000d0d0000,0x5050f0000050f0000,0x60f0500000f050000,0x5050500000f0f0000,0x50f0f000005050000,0x6030f0000030f0000],
[0x40c0c00000f0f0000,0x50f0000000f0f0000,0x50f0f00000f000000,0x40000070700000707,0x400000b0b00000b0b,0x400000f0f00000505,0x400000a0a00000f0f,0x40000030f0000030f,0x400000f0300000f03,0x40000030300000f0f,0x400000f0f00000303,0x57070707000000000,0x5d0d0d0d000000000,0x5b0b0b0b000000000,0x5e0e0e0e000000000,0x550f050f000000000],
[0x5f050f05000000000,0x5a0f0a0f000000000,0x5f0a0f0a000000000,0x530f030f000000000,0x53030f0f000000000,0x5f0f0303000000000,0x500f0f0f000000000,0x5f0f000f000000000,0x40000000070707070,0x40000000050f050f0,0x40000000000f0f0f0,0x50707070700000000,0x40d0d0d0d00000000,0x50b0b0b0b00000000,0x4050f050f00000000,0x50f050f0500000000],
[0x50f0a0f0a00000000,0x5030f030f00000000,0x50f030f0300000000,0x503030f0f00000000,0x50f0f030300000000,0x4000f0f0f00000000,0x50f000f0f00000000,0x50f0f0f0000000000,0x57700000077000000,0x4dd000000dd000000,0x55f0000005f000000,0x5af000000af000000,0x53f0000003f000000,0x5cf000000cf000000,0x533000000ff000000,0x5cc000000ff000000],
[0x50f000000ff000000,0x4f0000000ff000000,0x600fa000000fa0000,0x500f3000000f30000,0x600fc000000fc0000,0x400cc000000ff0000,0x5000f000000ff0000,0x500f0000000ff0000,0x4000000dd000000dd,0x4000000f5000000f5,0x400000055000000ff,0x4000000ff00000055,0x4000000aa000000ff,0x4000000fc000000fc,0x40000000f000000ff,0x4000000f0000000ff],
[0x4000000ff000000f0,0x57700770000000000,0x5dd00dd0000000000,0x55f005f0000000000,0x5f500f50000000000,0x53300ff0000000000,0x5cc00ff0000000000,0x50f00ff0000000000,0x5f000ff0000000000,0x40000000077007700,0x400000000aa00ff00,0x400000000cf00cf00,0x4000000003300ff00,0x400000000ff00cc00,0x400000000ff00f000,0x500dd00dd00000000],
[0x500f500f500000000,0x500cc00ff00000000,0x4000f00ff00000000,0x500f000ff00000000,0x40000000000f500f5,0x40000000000fa00fa,0x40000000000f300f3,0x40000000000fc00fc,0x400000000003300ff,0x40000000000ff00cc,0x40000000000f000ff,0x40000000000ff00f0,0x40000000077770000,0x4000000005f5f0000,0x400000000f5f50000,0x40000000055ff0000],
[0x400000000ff550000,0x4000000003f3f0000,0x400000000f3f30000,0x40000000033ff0000,0x400000000ff330000,0x4000000000fff0000,0x400000000fff00000,0x40000f5f500000000,0x40000ffaa00000000,0x40000cfcf00000000,0x4000033ff00000000,0x400000fff00000000,0x40000fff000000000,0x40000000000007777,0x4000000000000dddd,0x40000000000005f5f],
[0x4000000000000f5f5,0x400000000000055ff,0x4000000000000ff55,0x40000000000000fff,0x4000000000000fff0,0x74545454545454545,0x71155115511551155,0x71111555511115555,0x75555111155551111,0x75555444455554444,0x71111111155555555,0x75555555511111111,0x70555055505550555,0x75550555055505550,0x70505555505055555,0x75555050555550505],
[0x75050555550505555,0x75555505055555050,0x70505050555555555,0x75555555505050505,0x75555555550505050,0x75555005555550055,0x75555550055555500,0x75555555500550055,0x75555555555550000,0x82323232323232323,0x71133113311331133,0x62222333322223333,0x83333222233332222,0x71111111133333333,0x72222222233333333,0x73333333322222222],
[0x80333033303330333,0x83333030333330303,0x80303030333333333,0x83300333333003333,0x60000333333333333,0x83333333333330000,0x750505050f0f0f0f0,0x60000f0f0f0f0f0f0,0x8f0f0f0f0f0f00000,0x80f050f050f050f05,0x60a0a0f0f0a0a0f0f,0x80f0f0f0f05050505,0x80f000f0f0f000f0f,0x80f0f0f0f0f0f0000,0x7ff00ff00aa00aa00,0x8ff00f000ff00f000],
[0x8ff00ff00ff000000,0x800dd00dd00dd00dd,0x600aa00ff00aa00ff,0x70055005500ff00ff,0x700aa00aa00ff00ff,0x800cc00ff00cc00ff,0x6000000ff00ff00ff,0x800ff00ff00ff0000,0x87777000077770000,0x855ff000055ff0000,0x8ff550000ff550000,0x755550000ffff0000,0x7ffff000055550000,0x83f3f00003f3f0000,0x833ff000033ff0000,0x7cccc0000ffff0000],
[0x8fff00000fff00000,0x80f0f0000ffff0000,0x8f0f00000ffff0000,0x7ffff0000ff000000,0x60000777700007777,0x600005f5f00005f5f,0x60000f5f50000f5f5,0x60000ffff00005555,0x60000aaaa0000ffff,0x60000cfcf0000cfcf,0x6000033ff000033ff,0x6000033330000ffff,0x60000ffff00003333,0x600000fff00000fff,0x60000fff00000fff0,0x600000f0f0000ffff],
[0x60000ffff00000f0f,0x60000f0f00000ffff,0x60000ffff0000f0f0,0x6000000ff0000ffff,0x60000ffff000000ff,0x7dddddddd00000000,0x75f5f5f5f00000000,0x7f5f5f5f500000000,0x7ff55ff5500000000,0x7ffaaffaa00000000,0x70f0fffff00000000,0x7f0f0ffff00000000,0x60000000077777777,0x60000000055ff55ff,0x600000000ff55ff55,0x600000000aaaaffff],
[0x600000000ff33ff33,0x60000000000ffffff,0x7aaaa5555aaaa5555,0x70000ffffffff0000,0x9aaaaffffaaaaffff,0x955555555ffffffff,0x9ccccffffccccffff,0x80000ffffffffffff,0xaffffffffffff0000]
]
def domain (i : Nat) : Nat × Nat :=
  let w := (lookupBlock domains i).getD 0
  (w % (2^64), w >>> 64)
def dependencies : Blocks Nat := [
[1,1,1,1,1,1,1,1,0x400,0x401,0x402,0x100800,0x401,0x402,1,1],
[1,0x404,0x405,0x101803,0x407,0x400,0x100c01,1,1,0x405,0x406,1,1,0x403,1,0x404],
[0x407,1,0x403,0x402,1,0x406,0x407,1,1,1,1,1,1,1,0x400,0x400],
[0x102808,0x408,0x102c08,0x408,0x408,0x40a,0x102c0a,0x40a,0x40a,0x40b,0x409,0x409,0x409,0x103009,0x409,0x409],
[1,0x40c,1,0x40c,1,1,1,1,1,1,0x40a,0x40e,0x40d,0x40a,0x10340a,0x40a],
[0x40a,0x40e,0x40d,0x10040c,0x1000020040d,0x40f00400,0x400,0x40f,0x1008010340c,0x40c,0x4000080b,0x40f0040c,0x103c000080b,0x40d,0x40d,1],
[0x40e,0x410,0x40e,0x40e,1,0x410,0x410,1,0x10400e,1,1,1,1,1,1,0x100008],
[0x10140004808,0x417,0x415,0x41b00008,0x10140006408,0x41b,0x419,0x41701412,0x106c17,0x41701419,0x10140006415,0x4030040604c09,0x413,0x409,0x105809,0x418],
[0x40100c16,0x409,0x10180106809,1,0x41a,0x40301813,0x41a,0x413,0x106813,0x4180181a,0x4030040606816,1,0x10101f,0x41c01011,0x41c0101f,0x101c14],
[1,0x41e,0x420,0x101c20,1,0x41e01c14,1,0x420,0x108014,0x41e,0x41e01c20,0x413,0x101412,0x41d,0x41d,1],
[0x405,0x405,0x107413,0x10140307412,0x40301813,0x41d,0x100c060141d,0x416,0x100015,0x400,0x1000030041d,0x42100400,0x421,0x40100c16,0x100c0007415,0x10840100c16],
[0x42100015,0x41d,0x41d,0x405,0x41b,0x421,1,0x41b,0x10841b,1,0x421,0x421,0x404,0x404,0x101c020500a,0x101c14],
[0x424,0x4270080a,0x427,0x42401c14,0x109c24,0x42401c26,0x101c0209823,0x413,0x422,0x422,0x425,0x425,0x413,0x108813,0x422,0x413],
[0x109413,1,0x425,0x109422,0x10540b,0x40b,0x108c0b,0x40b,0x40b,0x40b,0x108c15,0x415,0x415,0x423,0x423,0x417],
[0x417,0x424,0x424,1,1,0x109017,0x417,0x417,0x424,0x424,0x10040c,0x40c,0x100c010880c,0x40c,0x40c,0x40100c16],
[1,0x422,0x422,0x418,0x418,1,1,0x418,0x418,0x418,0x418,0x419,0x404,0x419,0x404,0x426],
[0x404,0x426,0x404,0x109819,0x419,0x419,0x426,0x426,0x41b,0x427,0x427,0x41a,1,0x41a,1,0x425],
[0x425,0x41a,0x10941a,0x41a,0x41a,1,0x425,0x425,0x41d,0x41c,0x422,0x422,0x10881d,0x422,0x41d,0x41c],
[0x422,1,0x100823,0x423,0x41e00823,0x41e,1,0x423,0x40e,0x10900e,0x40e,0x40e,1,0x424,1,0x424],
[0x424,0x405,0x41f,0x425,0x404,0x405,0x41f,0x425,0x404,1,1,1,1,1,1,0x420],
[0x426,0x420,1,0x426,0x427,0x427,0x427,0x427,1,1,0x427,0x427,0x10840f,0x40f,0x40f,0x40f],
[0x40f,0x421,0x421,0x421,0x421,1,1,1,1,1,1,1,1,0x410,0x410,0x410],
[0x410,0x410,0x410,1,1,0x453,0x454,0x103810004681802f0b8080f031,0x453,0x453,0x455,0x10046e1a8691582f0b8080fc34,0x458,0x45a,0x40e0406819c661906318860100420300910c410fc3e0f43c0ec3a,0x453],
[0x4621800802c4d0e4380dc360d4340cc320c430,0x453,0x45b,0x46e1b46c1ac6a1a4400300910c410fc3e0f43c0ec3a,0x11ac6919c0802c500e4380dc360d4340cc320c430,0x453,0x453,0x1038021b86b1a8691440a178521404f1384d1304b12838,0x453,0x10b07f0ac090681629c9b2047c220872187e2107d22889214822007b,0x46f,0x4171fc710b42c0ac2a0a428,0x10b42c0ac2a074b22c49e2a4722c0af2b8ad2acaa2a080,0x12ac73,0x1084bb2e8b92e0b72d8b52d0ac20c280b42c0ac2a0a475,0x10182d0b02b068a121076],
[0x4b620c281fc1a04c091f4811f08821c86210ad22889214822007b,0x1210a91f4a21f0b02bcae2b4ab2a8a822889214822007b,0x120c2b0241a1f4862bca422889214822007b,0x417018b30b0a027c1d278a5274a12989c21477,0x478,0x47a,0x130473,0x131078,0x13187a,0x10890f0ecd3348d033cce334cc32cca324c831c3a10c410fc3e0f43c3b07b,0x4fa3e4f83dcf63d4f43cc7f,0x425031174591444d124451043d0d42cee3283a10c410fc3e0f43c0ec82,0x13d8f53d0f3100d1088130951634cd2340ce334cc32cca324c831c85,0x516451134491043d0d42cf23c4ee3b4d33ac433bcec3a88a,0x48c,0x4044f9212f4bc044224811b4691828c8d],
[0x1094224e1374d1334c52046d1a460d32988e,0x4be,0x52a4a528300901244811c4611444,0x4c1,0x54b5294952147519444b0441244811c46114c2,0x1250462449624141248992609712cc32689524c8f,0x4c4,0x4c6,0x129c5e174592acaa2a05c16c5a1605515053,0x148ca9179244885c16c5a1605515053,0x51f4605e174ec2a85c16c5a1605515053,0x12ac53,0x453,0x4ee3b4a93acb22c4ef3a8b02bcae2b4ab2a8a8,0x4b22c524488ef2c0af2b8ad2acaa2a054,0x10781c03c215595554d525455053d4e5354c494573c11f],
[0x10892047d1e4751c46d1a460de374dc36cda364d835cd6354d42b85a,0x153126480f23c4ef3b0ea2bc5b,0x55153d4e5354c4842349cde374dc36cda364d835cd6354d42c05c,0x41c00d2117d190892047d1e4751b469183c8b2,0x105c0e574f337c681986518c6218460,0x10600e57cfa3e0f63d4f43cc681986518c6218460,0x56055d293a4e7390e3388e1380df1a0661946418c6218460,0x10415855d2b3d4e31a0661946418c6218460,0x1041625855e5752c3d8e4,0x1061593e8f93e0f73d8f53d0f3,0x105d5a4ad2a4a0f739460,0x1061625855e574f939861,0x105d5a561573e8e7,0x158d5b4bd2e4b5294a0fa3e4f83dcf63d4f43cc62,0x1090175915c3a4e839ce6394e438ce2384e037c64,0x418591625815d4b8fa3e4f83dcf63d4f43cc65],
[0x4185715b56959561573e8f93e0f73d8f53d0f3,0x41758d5f5752f3a4e839ce6394e438ce2384e037c66,0x41756d5955d303a4e839ce6394e438ce2384e037c67,0x158d6257d5d4b92d4b12b4a9283a068,0x10395b56959561574b92d4b12b4a9294a0e9,0x404430691b46c0813f4c8fc,0x11ad151a46e1b46c0693345d1645113449114410f4350b,0x11a46e065404d107419054110340901400ff3f8fd3f0fb,0x4061a86e1b41f4d9354c93143d00,0x4055601f4d9354c93144102,0x55b5655855d42439150693745d1645113449114410f4350b,0x155c6d065434e107419054110340901400ff3f8fd3f0fb,0x10415d53139420ba2e4b82dcb62d4b4,0x103d6153d4b52949521475194551109,0x40f589504f93d4f13b4e939,0x1041635856057d5e5753a],
[0x106d544f53c4ed3a4e4ba2e4b82dcb62d4b4,0x41058d625855e5754b529495214751544428b9,0x40e0406819c661946418c6218460,0x103c2156d5a5655855d565555454d525455053d4e5354c,0x122c7f5edbf6d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a569192629c2,0x164d865f5785dd765d5735c9715c16f5b96d5b16b5a9695a16759965,0x595,0x16f9bd6f1b46cdaf6b5ac6adaa6a5a869da56919661dc3,0x16719b661976418d62185]
]
def childrenAt (i : Nat) : List Nat := unpack 10 64 ((lookupBlock dependencies i).getD 1)
def traces : Blocks Nat := [
[0x37baeb5a8adee2f5b8,0x37baeb5a8adee2f5b8,0x37baeb5a8adee2f5b8,0xd6e075b8bdee2b5a8,0xd6e075b8bdee2b5a8,0xd6e075b8bdee2b5a8,0xd6e075b8bdee2b5a8,0xd6e075b8bdee2b5a8,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,1,0x4c3bbc387bec5adefb00fdb8a8,0x16d7dd9eca52f75039fd80e30b8a8,0x2625c389c5fb26fe33697f57deb830,0x6bec313d80492ebadea81cfebb830,0xd8eed4804abebb81fdea8,0x821bb5e3dfd55ac75b7d41bdeb830,1,1],
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[0xadbfb2794f66d4dfd50330b8a8,1,0x35f53c99db79bd80bea0638b8,1,0x37bfa7bbc3df3b27d807382fb8a8,0xad7edf76d0931fde3018e2a0e30b8a8,0xd8eed4804abebb81fdea8,0x11c19931f6c5ac75bc3ad66bb7d7deb830,0x98c70e2eb6f9f6df5dbc6f6fb830,0x6bec313d80492ebadea81cfebb830,1,0x6aaab2487949550abd13942ced1fd69132aa28d29229704ef4f878f3260bca1054df3d4df383b9e926f976fb0efe9c5c105c5554f515bacc63035ee2a6a8,1,1,1,1],
[1,1,1,0x9bbbf2641b64ed9722e048eed51b471d6c6cf44f136bad4db8c73a2b1d9317a539382dd563b74a846ac04e4ea9dad282e927ddf5feea3f8ed26c519f87649aec77465e520e11286b67520a5e706c9674f4de0a2249cbef5f5d87e8ecdef9330aad66bbc603cd7262555db36fbd35b406b6a2a2e0547a8,0x34da763e206f8606b6d445ad8d556a3c1d0f5bdb473db6f70d,0x82124f8244e957e7ac9e79c2e3ac275dbe2d29049cd668d6bfadddba6cad56f77ab8a0736919e37111e238a6b6ab5a8bcf717adc567a8a1438,1,1,0x341b62da8769daa6d1f2f71e0e26b9eeb51e0da6a8a75da,1,0xdeeb48d54388a38933dc2e652f6eebd716d56b33ce237b88c635a8852941c503dd0f514d69ae3c1b67a8,0x2de2f6d668819c09f688e0a764958ed15dbbb9e7ed23515a7cf4eb6479e04b9c50e272567a8a6924dfc3dfd7a6974dba8ed0e2c99f2f1b889a260d24dad6df6bad45eebbd6e0735c50ab8,0x341bcf4cb24652e7b8497d2f5dce615125d1befadf2ae2abd716d43a09bb38759376a237b88c6350335c35adad450aa8,1,1,0x15afc405f7070f75f9bdeb8a830],
[1,1,1,1,0x6ab6976737cf5d7dbee00,1,1,0x207da96d8b4957dbee00,1,0x33818fd89199756ecbd3ebb8a830,0x838c3f312e1fb70feb301fdeb8a8,0x4971875039eea6f4faef767bc6038,0xad48e0e7bd99bb36c5aebebb8a830,0x9bbe49db78fec071bd7f715038,0x15afc405f7070f75f9bdeb8a830,0xd55d5355bfc7fa8b85569d5fd5ba1ac3a0db7d337f7e63ee4e1670c17eda182ba37eb73097558b2951c7ba2c3ac4270c6f2b124922b754da5b5e2ef5e42424909ca0fc9ed8ffc92dde58d2c9c6fcddb478f325ebc71f93cc4dab31e9f0e072e4136df7196b84cebd2cfaba2425e21cdb7091c24fdf794bc4dba9d922215b573e55b498cac7d9481d2260e5baa78a7b31265e5483d677baf5de3c654afeae925fc39cbac772ce7c7a1902c30e60644743aebbda15d42602e846392ba97dd9dafdaf5d2c98be3b681fb121fb31703d0ef7b8038f7baa01b42a2a8d714d6b473db6b70d],
[0x153f722fece2380f40aec3dfcfde8fa1d2b5c93758ef47f7d3530ee1d51d06cdb5966b5cca1dfb8aabd6b625975bf4e7cd351b4ccdc5386045a49e073785bcfe92569b4f4b4991c9c5ebad1c8b6e5378cb6670c72561fd24faa19fc09a678fe4d6075121c726b3eb04b7f6fc24922003e9f27dedcddfaafe084803e7ab1c81f2372a700baa530e905cd1c46c3ac2345c2f1bb6ead9ec377567277531df26a9517a13800ef0efbb879589296fc6c50d65b87bc59f4ed4670f7541815b3c2cfd7b59873976e78ba015ab748eaef7273be35b13c7d55b2f157d538c56912aceaed8ac9b8ced3b73816c1b84900bb4ee8eb6a6f01dd2b39c1bb0d147111448e5735de6bbc8238ef783a92f455355e24d7a4bd15e82f7cb2781dad6773e4f767918db3cfaf2fc9d4b7c91ab8919e7c773ce1db9bbdac0e7151ed2a1d3d83b762ed514682f75db86bb3dd82f5b88c5d30,1,1,0x16c97a2b29e787e4eeb0a4e070764eef0ee378a55923347388c63eacd76612189e79ef6d9ee532f88cdb787a1efeadeda68ea8c7cacbbdaf1fa26c4c9e34d758f38e07bf673f86dadc3694bd271a88f69557138b8a868306d0aa8,0x9eeec74ef783a8983b18bb1b88d51eef4b5dbae836c5b70d,0x9ae063d4bac83b69c9c3653c8ef85ddd94a4c31333011430b8fd4bca18ac77758f38e07babb9ea78ee52ae49f1ff673654ebe49bd2614c9cfaf395e598f5877c926001d7f7ab75fcfecbdd450b8,1,0x1898c4a4ef6eeea990e79e73dc4c00e319c0e314aca24d39850f43deef44591bd8e70c737273d266b81e71c504f46e22d9edea8ac775f5dc4e29a16c147badfd76def73b4c1ad89d6da3d34db8a,0x671c71730bb1c51996ce9ec9e04e031c181ef676f2c6b779503aabd35f7ae27bc95436e1a6016c3518556ae29b438,0x5b25e8ade3f87e4eef09d86aeea4ee79db39e2603834e9c46312c439c54628079c7bdb679ca6364adfd7bc936e5d50ed1c36edb8dad6cac6b89c6e22da8f517baee59d4c7b6dc0c7b86d0ab8,0x176200dcb9c90eefd7e81f4b372b18dad86aba5cd6cad4854ac4ca7054790f4981a9a8de95d9fbf706cd5bf92768f2225e4a36525ba9fbdbe9879a232e7d4f42ea7e18f81dbdff71ff5407e187c8c0a90bae13a8a58b5e2d2a1b7b5bd6396dcbc05b6df324a5847f7f8925f40fc03f7754ce3beb7fa5e3235ba3b76edf8bdfb4e6238a43e899ebc958deaef06e763ae47381ba7745b12d89fb3ed97c69a46ede36971d12f9c32d816ad9e65305ccbedc8390f6b4f96b2654999c2ee2673b05ce8d9506fc36a9f35b2edbf8892ccd4c6ee273cc24e12d35771ef6b7ba05a60ee89fcd7276b2ddc3ed3e0e34dde6e9109e2a7eb29aed56cd7bf8ea726f0472f05fa5917aa3b7a357bdbb551557ab8a6a4bbe2d66ee27866177115bdcf6631d6aecf875c627ba8a4e34618a9ab7b74c60ebb7b875b5bfa37b96badb86d0b8,0x6a9a63dbbda64d75ad7593aa6ceaa2d6b4b36b6370d7631762611,1,1,1,1],
[0xb5e6fa8d5c5ed1e36b438abf44def29694d54e92ea2dad26c9fcec998cc931ace318ce7b6d6a1b7b86d0a8a,1,0x9eeec74ef783a8983b18bb1b88d51eef4b5dbae836c5b70d,0x26ef9276de3fb01c6f5903a8b8,1,0x317b7c8cf1b88d0f4af2f57f0e3550d1ef8dab2741b6275b68f66154db8a,1,1,1,0x5b25e8ade3f87e4eef09d86aeea4ee79db39e2603834e9c46312c439c54628079c7bdb679ca6364adfd7bc936e5d50ed1c36edb8dad6cac6b89c6e22da8f517baee59d4c7b6dc0c7b86d0ab8,0x27b1c45d8de9a76eba0ea3438a6bab63adc9ad8dedb54db8,0x207f4af1d94db00c7f5d7deb830,0x1a669ae6976c92271a494656c706fd046f6c03fe3799779d1f9239bccbc61d6407a0777cd7d3277df96be31ff6e78d53df7ed634ef37f5b2cefd1e3a725d243adfce6d1defcfb7be07b8492f9902dc939d9ca703c3776e40ad0e9154c161f13ee2ee04bc3a1f7b549797ac450c95e9dce518ac7b55265b12b8ab299727a97565f7b6fe35789725d0fd5ad15c9cb92dfb9dafdb893ce67665af0256e7952664f976ee519875bf6ebad919f113900f018c0c2f4c266ed9dd5545451834c06b059dcc7b6dee1b5a86d0ab8a,0x1a52f93b4e8051c0bde61783c4711bf8abcfdcdae7013c3dd43346b72cd091ec2422b7b513c6e6db2efaada8d6a1b5ebdcbaa4a51ee7676da9cb8b6eb8cd46c77555477e4e7a8adeeb9c93a024a6559d926d04eeb5dacde46f66893b0dadb824e71538b8a07b8d46e1a1a60d,0x16c179ea9d14a8ac5f81b62f0d75b12c16f23662f01bb388f11ef6d8de260370752b0abbc936aee8ea29cdbb633185c764cd7038e4a02182cc97909b74303967b601c637b2d24ea2aaaf75d0e1a38b8688dc7adb1306d0aa8,0xe3bac778c95fe219c3eadcf68617783fd7b79668c73d648eba53ad1f07d773c9c70db646e6b7e96f27a6965c387ffca1d966233e564a282b23e41f4923f8778ffc9a82a3c7a3ea34976e701df65bbed91ee35c33bba8d875a4f38d29715d429c8a69bee4f36fd79215c44868d264e1438ce9a995a47ccf76d624f1f3a5adbcb99513937bc5bd2b0704c5b9544e539b3ab6b05bf3a2a3acef849347b9c724d72adbc95e23e4efe7486cc93dbf49403913d8754996166a9c859e561be1968f3d4602437ce7b8b85e1d5b5bcf1b38a9f443966a8c09f260e776b5eba7d970f45035d61ebd02eb35d73dd757b515bdc4ef4d7baa029a1a60d],
[0x207f4af1d94db00c7f5d7deb830,1,1,0x1a669ae6976c92271a494656c706fd046f6c03fe3799779d1f9239bccbc61d6407a0777cd7d3277df96be31ff6e78d53df7ed634ef37f5b2cefd1e3a725d243adfce6d1defcfb7be07b8492f9902dc939d9ca703c3776e40ad0e9154c161f13ee2ee04bc3a1f7b549797ac450c95e9dce518ac7b55265b12b8ab299727a97565f7b6fe35789725d0fd5ad15c9cb92dfb9dafdb893ce67665af0256e7952664f976ee519875bf6ebad919f113900f018c0c2f4c266ed9dd5545451834c06b059dcc7b6dee1b5a86d0ab8a,0x103bae494ecfcc0601bdeb8a8,0x1a52f93b4e8051c0bde61783c4711bf8abcfdcdae7013c3dd43346b72cd091ec2422b7b513c6e6db2efaada8d6a1b5ebdcbaa4a51ee7676da9cb8b6eb8cd46c77555477e4e7a8adeeb9c93a024a6559d926d04eeb5dacde46f66893b0dadb824e71538b8a07b8d46e1a1a60d,0x375f84ed804ad63ddbcdec03a8b8,1,1,0x261d51dd9d8eceef7f748f5ba91cc6ee83e47e0db3e2fc4c7bd0768c1d3cee567be594f5225f7674a6ea5f19297ed02e9fe6284964294e2498544241e543b37ae4178fb5f8f601d45c50ab8,0x16c179ea9d14a8ac5f81b62f0d75b12c16f23662f01bb388f11ef6d8de260370752b0abbc936aee8ea29cdbb633185c764cd7038e4a02182cc97909b74303967b601c637b2d24ea2aaaf75d0e1a38b8688dc7adb1306d0aa8,1,0xe3bac778c95fe219c3eadcf68617783fd7b79668c73d648eba53ad1f07d773c9c70db646e6b7e96f27a6965c387ffca1d966233e564a282b23e41f4923f8778ffc9a82a3c7a3ea34976e701df65bbed91ee35c33bba8d875a4f38d29715d429c8a69bee4f36fd79215c44868d264e1438ce9a995a47ccf76d624f1f3a5adbcb99513937bc5bd2b0704c5b9544e539b3ab6b05bf3a2a3acef849347b9c724d72adbc95e23e4efe7486cc93dbf49403913d8754996166a9c859e561be1968f3d4602437ce7b8b85e1d5b5bcf1b38a9f443966a8c09f260e776b5eba7d970f45035d61ebd02eb35d73dd757b515bdc4ef4d7baa029a1a60d,1,1,0xf26b6038c04ad63ddbebec0330b8],
[1,1,1,0xc681ddef8d9db21d534c1dadf1d1f6b76a31a6bad6bb70d,0x1b74c67578d35f35ddde634a68c19d43c473e5c46a7c9e3511334cb61834c7c9cebf5c5b50d17df5bdc6ae2a9b538,1,0xc5b16d56aa4ec7aa8a6d469b7bdd677b69d770ebad6b47154d30,1,0x1a6b962bf23f728634e1ba72e2d24bcdad56f0eb5f81d6fefd762baf1737e8a0d9e4faf9b3b4bd0e7edf0eb19cc915669b4cba40b4f9781d733ba43f44ac176a4c521ce58d7352d9c651fafda627515b5b3c368638a12274838ebaa1b633f36bc71710cf77474a4f5eb7b0fd250c4b8b41c185435a38a31eeaa2e018730,1,0x1898822d2cc5eea1da6d35a630f06d1cc1d6b5daaa1cf757b8a,0x82124f8244e957e7ac9e79c2e3ac275dbe2d29049cd668d6bfadddba6cad56f77ab8a0736919e37111e238a6b6ab5a8bcf717adc567a8a1438,1,0xb4a6fbdd423babce36d1854b497e1c4cd0cf6329aa8b4d49b62633293ceca1992623dc463131edb3d436f70da061555b8a,0xbb4ed1eec38b6a9a7ca4fc1c4d514ebb4d6b473db6f70d,0x16bcdf32c9194b9c72367be3cd977ba92957bf8d7b6d5c5545a60d8b5d04dd9c1374c1d6c47b88c626a86b4c077b86d0a30],
[0xb78bdb5885c0ce04d262382ad58866b12aaeddd9a7322718eb77cca0e73b3dd889822759c73cf38a6924d0f7b1efead34ba698ca38eb64e3511bc6e223c470d35435ad1f6b31856eba9ae07bdc50ab8,1,1,1,1,1,0x35ed4bd6417d7d7703dea8,1,1,0x3e2f649f6018bafcdec03a8b8,1,1,1,1,0x153f722fece2380f40aec3dfcfde8fa1d2b5c93758ef47f7d3530ee1d51d06cdb5966b5cca1dfb8aabd6b625975bf4e7cd351b4ccdc5386045a49e073785bcfe92569b4f4b4991c9c5ebad1c8b6e5378cb6670c72561fd24faa19fc09a678fe4d6075121c726b3eb04b7f6fc24922003e9f27dedcddfaafe084803e7ab1c81f2372a700baa530e905cd1c46c3ac2345c2f1bb6ead9ec377567277531df26a9517a13800ef0efbb879589296fc6c50d65b87bc59f4ed4670f7541815b3c2cfd7b59873976e78ba015ab748eaef7273be35b13c7d55b2f157d538c56912aceaed8ac9b8ced3b73816c1b84900bb4ee8eb6a6f01dd2b39c1bb0d147111448e5735de6bbc8238ef783a92f455355e24d7a4bd15e82f7cb2781dad6773e4f767918db3cfaf2fc9d4b7c91ab8919e7c773ce1db9bbdac0e7151ed2a1d3d83b762ed514682f75db86bb3dd82f5b88c5d30,0x3555336765b9d10d21f5724b7e74f97fd3e5ebafc5fef67647f3b3f3bf1f26272ebad235ea4625caad904ca1d1fee286cad75373f41e0bf3152c8d2d5b2ef4c4946c6eff78599295ba721ec2783120eb7d4de6ef3ab09b7e49cb3070ced6d96446d99b4a84709d0724bb9a9adcbf6c9a2bb4e2c89314a9354f8797d79462c1ddd3956a24bb04c7a475a830e61559d75fbd2ef6bf74dc65d40e6ec37b41d98eddb5dd638e381ef7171d6b30c068e50c89d8492750da3d357ba68f7c6ddb70d],
[1,0x16c97a2b29e787e4eeb0a4e070764eef0ee378a55923347388c63eacd76612189e79ef6d9ee532f88cdb787a1efeadeda68ea8c7cacbbdaf1fa26c4c9e34d758f38e07bf673f86dadc3694bd271a88f69557138b8a868306d0aa8,0x9ae063d4bac83b69c9c3653c8ef85ddd94a4c31333011430b8fd4bca18ac77758f38e07babb9ea78ee52ae49f1ff673654ebe49bd2614c9cfaf395e598f5877c926001d7f7ab75fcfecbdd450b8,0x1898c4a4ef6eeea990e79e73dc4c00e319c0e314aca24d39850f43deef44591bd8e70c737273d266b81e71c504f46e22d9edea8ac775f5dc4e29a16c147badfd76def73b4c1ad89d6da3d34db8a,0x671c71730bb1c51996ce9ec9e04e031c181ef676f2c6b779503aabd35f7ae27bc95436e1a6016c3518556ae29b438,0x5b25e8ade3f87e4eef09d86aeea4ee79db39e2603834e9c46312c439c54628079c7bdb679ca6364adfd7bc936e5d50ed1c36edb8dad6cac6b89c6e22da8f517baee59d4c7b6dc0c7b86d0ab8,0x176200dcb9c90eefd7e81f4b372b18dad86aba5cd6cad4854ac4ca7054790f4981a9a8de95d9fbf706cd5bf92768f2225e4a36525ba9fbdbe9879a232e7d4f42ea7e18f81dbdff71ff5407e187c8c0a90bae13a8a58b5e2d2a1b7b5bd6396dcbc05b6df324a5847f7f8925f40fc03f7754ce3beb7fa5e3235ba3b76edf8bdfb4e6238a43e899ebc958deaef06e763ae47381ba7745b12d89fb3ed97c69a46ede36971d12f9c32d816ad9e65305ccbedc8390f6b4f96b2654999c2ee2673b05ce8d9506fc36a9f35b2edbf8892ccd4c6ee273cc24e12d35771ef6b7ba05a60ee89fcd7276b2ddc3ed3e0e34dde6e9109e2a7eb29aed56cd7bf8ea726f0472f05fa5917aa3b7a357bdbb551557ab8a6a4bbe2d66ee27866177115bdcf6631d6aecf875c627ba8a4e34618a9ab7b74c60ebb7b875b5bfa37b96badb86d0b8,1,1,1,1,1,1,1,1,1],
[1,0x3e2f649f6018bafcdec03a8b8,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[1,1,1,0x1bacd4902817bb7d7deb830,0x1e4902fb60137b1f6cf5903a8b8,1,1,1,1,1,0x190ef25993231e4b67e5787dc6d43be06e18d18f08cc8ec7b890d79f255e2ee766a529dbb6c2b7b414eb85cee9093e4ac15ae7f6192c69dc1bd73c5df224a1655d264c2f4ba9cbe57dcea41769606dc3b3f24f2392b2df5bdd11927bc749bcd0942669b113c98c9d5f11ef9b05de9aff93acea8cd9b6a5b8c1a035b7171502f5b8,1,0x5d1122624da39f1438b6ab6bf074631ec93f071bf9b5a86b6f70d,1,1,0x2d79bef6697946f1b47b57e8997b374b4a6ab93aa8b47a4d9333cec8946b38c6238e1adad436f70da038a],
[0x695e0a5766dbea063deb8,1,1,1,1,0x6e9231d5f6902fa8b830,0x15ad952db4817d7deb8,1,1,1,1,1,1,1,1,1],
[1,1,1,1,1,1,1,1,1,1,1,1,0x1377eb3767f565d56cef7f1bd77038a8,1,0x56f1875bb7ce2f7f0febbdde37ade830,1],
[1,1,1,1,1,0x3d9350464de92bc7150f6fe37bd7138,1,1,1,1,1,1,1,1,1,0x37b93b9c8aee4ee7bfba47add48e637675f96f994d24c276266bf3b037c7349d48da4722bf39eadd4b4b9a472524a434948a70bbf358be764cc4b81f2b50ecc3dacfb095e3800bebef5c50ab8],
[1,0xf24ce2fb60137b1f6cf5903a8b8,0x2d627cc0fbb3a92e0dc9caf1e3edad4bbc69b2c4883e6af117d0d82f8bcdf82b64927b67bb865d26a9239e2986896ecb79973aa48e9099a2b031de442d8a5eb52c849c4a0d7be7482827473a4b93cb77190c5fb5c8709ed75031c56f6a1830aab24b867848e9a632de1cc02dcc12a86926d6b47dacd517baee6b8a8e060f757b8a,1,0x5a6cf8d1a6f66ae08dca5f6f2337aa7bbf36259226c90737b4dce75e69e826e4eb3ab5ceeafb9bbf8b7f41829c564ebe64c77461df45a651c14e0d661973e6ca3c5d3ee9cd6e94499c5f173f748f122adb7cf0dd8d66446bdc8cf510eda6a4fde4cbbccf223f766996731f6701c77c4e848fef0d77c7099b6c68e899ae2a6f15d9b88b6647007a8adeee0c75c6a2e1ada88d5544c2a20c6111c6b151557b8a,1,0x19ec32ca58486521aa54b8c5b2f6713dc6adef677996f470f6bb2eeb1eb50f4742bbed6f75ddeeb7bb5d40c71775bd8f5a7d5af8085a7b3475d4928e38c493b5ce063ad6f40c73ddc0a8,1,1,1,1,1,0x6fbc02b56ede3deb8,1,0x34af052da4801d7deb8,1],
[1,1,1,1,1,1,1,1,1,0x16507ec9a4965d56cef7f0febb8a830,0x375f84ed804ad63ddbcdec03a8b8,0x20e30ced73f6640c7f5d7deb830,0x131792bc7027b330bdfd5f5dc3d038,0x35a4cfa925d5ed2f9eba818febb8,0x9bcb82364fb2f63819bd7f715038,1],
[1,1,0x6bea795f5dafeb7f0e2e0eb830,1,1,1,1,1,0x15ad952db4817d7deb8,0xd6952ba95acdefebebb8,1,1,1,1,1,1],
[1,1,1,1,1,0x1e4902fb60137b1f6cf5903a8b8,0x692401cad4ddbebec0330b8,0x1dafef9da018febaed9ebfb830,0x1bdb89ec64c724fe7bb79bdeb8a8,0x11fd86196d3b71af9eba837bd7038,0x23f24838c07e3ddbebec0330b8,0xf6eba9daebec6cdefbd387a0c07517038,0x1e4f6c025b31c927d7706f520638a8,1,1,1],
[1,1,1,0x15ad952db4817d7deb8,0xd69324a97a9012a8b8,1,1,0x24dbf8321eda57fb7f3777b3abfe7db1fee3dfa23bd65bb30d6f657660c5707cfccbb1c62f766c1cc344cef1f0a448b68a2762385467c418272ffff8371fff823687f7f3ffe0d6e3f1a8f5ff8e114d6d041047e2823617194631c35118c4611,1,1,1,0x5b5d9d9dcef1289fec66f3ffa893fca7f7b8ae98dbf6db5f9642709f046f94fce0fb16f3faee202539310219cf31dfaa6700d79ee086da1a99aa7e5cd5219071f889cb1d394985ec4f73ab304607c23f2ecf9fb7e6cf9795b74679c65c7f3eece1bebb8845a7b0692da31bcdea4e31c229ada8a2b88a28a70e83e4e15c05fc4e32,1,1,0x2d8e4fd13b8b38b987e2d0e22c3b4b162d7e700fd4057a6a297668fb3b33d7ea35b5bdbef417de6f7644b8f98fa28ee69d5fd62fdc35adaf84157c2a7d377ac27f6fce36d8f9faaa6c6318a2fb7c4fd68af445d68b041fd155c516a43516b9465965fcbe5f2feb57fdbe0f87a36a0f65a,1],
[0x68c339be2d2c2a89e79938d2e3b39753eaa52fcf9f9f3ce5c54b50d6b629d7fffff4a879445a0771687145a92d21a821d75dcb6db68a78b83f554f4f755b8a,1,1,0x68fe493cc712f2aa79c263944f267e79467c1dcd7f30cdf90a12d8fdb6db0cb3f4ee4be1592d8fa985f9e0829ea535aed8addcbe3295fbd17654b4abf7726329f9c1f082b80a660e2a2f60d7f4759f51b6c7cfd44ce0beee283ae94acb3dedde5965fea78e2a08a9f55577a2b5ad43545a7c6319c3ed53e84cb70ca10460103e1a7dc4f3e0c36,0x96597435dd98f36b67696a1e51ef0ce39e38cde5e9b135d2a3b5dc4f9fc33cc0f84b08e781ca4f9f9f3cb516f075152cd6fa969ad6c54261548708435fffff4a85e875d772a2d71b6db453c5c1f,1,1,0x13af419fb8521cb3f4d3ed2d95adb89e1f1719cfffbe7139fbf7367ef3cda25748e1479db83b5e10d2a80513a7ec03a6edd080594df4115bab2dbfa7645b4e534e1d321bbee1bab2552ce57ab0fd149f542ffb87a423eaa6f286f5cfe13a018f9e4cb5ae855eb2ffa85ecce52d252dd6ea8e1bd0a5d1d0a058153eb569308c66f2ddcf632d5e97584684b436c504df4e0fc3cfe524da6a2ea566bccbac5a8a9e3ce42850ccc30f96db8c05ee282da81befe98e28a2a9f1e856fc544511f3f124ae5fbdd46228897e1e6152e83e2598a0877909d714f6d68cba8bec620350b5e8a2cda8bd118c5d8c69e8ca9f5ad3e0f868b7116b60a9b15e83e0c22,1,0x354d4e17f0bf42fdf237789bac0cded819f870e39cef51fd3f43d31064ac357237ad37a8ed7ffa22f02f72668fd7cf3cfd77e57de80f86fd46d90ce70097e88c14f8e254f114dcaece6fc9fa37f86774d7f3f8f917a7370334481aba29a40cbeaf0c9c6957bf8a1bebe60f34959f1472f365cdc8b99fd6712e247c7f7d3f30230bee49f484381e0ce54b307e99085afc3787bd4da80fdc00a79a1bd07e1709ef90ff4bd5069e3a75f0f62d9eed21725e1527349fb58124bbdb114a996b2cb778762453ac76dccea5dffcd5f839197b73ffb7a329fa7dafd6dc64a0ca8e3f1f7bfdafcd6b8faf5c1cde61fd2663d1cfd07df9ffa59ea514dd43afa6e8dc6fc7e65e6efd1205993f22befc8965dcfff798f65a5ff156f52253f7f4bc0b0beb6663f275f0f31bb26280526ee51c1653d5fd761e1f14a86797ee197e57d07886de4164f243eb64a7cc27aa3ee4f604a8dd4c9e34ad63a63487e10f9506fa76342fb637122f38ed2df0dc3ccbb3663285eac4e3526a9f4449f027ca113abe5bf22bf37a7acaeb0a4ebc01300101427d0cf6783f734bf5c6bad257cc2a7e56ad2da998f21a9964df7621eb34bf9c28805ce50f44330069937f1e869267c4dba0fcc064db9a57dadc9a2a0ca9f8e98021eaf8102988a8e020a4fa5d35bf97be9afdfbedfeaf97cd4dc13cff57e227086d6b7faf846f9109bc7abc9ea96a5126448ad72224428170c73e42de18384f1ba3c7afeab77a25547bb6cc3f435347e8f67db64705d6ad6fed940fb5279bf3dc728334d55e84b33e43501f89dc1d47b075cda065475f5d76b8db907c5a089787b82ffe66cfcd7fb762fad33918cb42367e4ffbb98ac864e87cda50f01fa4d20f4eae74ba797ec21d5da5e33a27cc0e836fe41d8e0bf0601b792767b64ec736420a714472b6aa6b6b9df5f87f9bdf57e20abf46cfb8ec0d4bbbec41539965a7c29d169e144572a4be86bf073f4b55211affbeafec7cfbbba7af6441b03b9a3af3ce5edf60ae325e38968b0fb67f3736faeb6781f5faaaab4b5cd9f4bb5fc337ada63d03586cdb9cc1180fdc72164bc392f4b06ff56d3b6860c636576f4edaf432b2c107cfa1d9adb869f3f71b0db0fd6597fc86cf0d5b57d3856e42bddb9ec3b94af5c5c05500658cb84f630b96a5bad9c13c64c1dc9d7441067d3034e4fc389c0541e107ded3c00e3f202fc8c27b2d04de7e4488fad684d8239403082fb043a59f6e1d7683ea2aa83cc2a1f7118c52a53e2f7b89fff2cb2,1,0x79491c3c43a86156d5383c075536a31da27f64619653b282b438a8c1d75d0b96f71fffff887a88a28a0e1155040e7b8a,0x11bc40df966fbd1d9d2ab9b7c4c375d7f39731b9e1fc8fb5688e14b1cac00b64b33821b2795105643a9cd67ed88fc6ab1e69fffe7ffaa4d1fef0a8a8dd9d30bb9bf9b1f813dda54f055b23716fe23ca8fc81a7241b2bf64b1607df24372d6ae1250fd8cfebf0fafdc96f12bf9ea073d456ae56af4edd1f5275b8ad65a3ee3e8f7dcfb315f6a9eb67cf9f2c2a60dab70a697b7bdd1bedecf29e968da590c1f271ab3e124e647191cdd1cbf91c67d21cef4ad8ec7f011deda563ff5acb6c6cdbd2ae6959d8ba23fed1d4460dc6481dcc99a8f9290e271934e5ac981bcfcb1268402d5408f56cb258964bc7d2a572b4ad9c72305b9e859e61679bdd6d3cea5b2df0dc32c5a96d65c1e1f15aeb5a03a27fc8fbdf4f5c9d57e1dbf36e9217c7c3e1f5987878d5878ff8f24a1f50d0f6878fe8c4f3ce1c3dc4fe40bc0f4b706ecfb7d5ccfc869994cbb8030f8c639557f0f077380da8adaea9bf96fe436e75fad2b7c375d743d130aab64a943c4f5a88ad6b7f3386b6f70d,1,0x9d6f6e02db341aa62ecca0d85b3d966c3f67760fca22d13dbdc9216f67301136a790f49ebae6725e4d94b036ebfbff9f2fc22b0d571cd2761e867b6cdf3580525996b2cc98bfe7fad0ed5b42318644fce89778135f066bfbb7ab5d53e7d1f2d9167dbadcb9a0fce1946c6607e1fce699fbf73b01fec79b54cc1779553fbac9e92500f3b198cbd9fe9757f7f39349db923eeaccdabe30e1f25946bf18cff1dfae3e97f9e233dae04993251eafeeef87f4a057663ebe4a46e7b75f106ff5034a5b99125c212c564e9182e898de0537f37039a0c3944f81cdde5b2ef4e9f74f462ca3a44e2951d2252c887f8dc4bff11219dd8f5053516c526cd5aaac61f8e6e00b92d2ee079cc3ae28b0be3892b485c9d66ee975fd061dd2aa918d4dc7555e75d4ff79573dbf0beb8d51300ca7b3ef1fdc558546a4cb7f8a1e3e30fabcfeca4a2bbeae094542e77c331a12989b7d9b3fdef6feec7fd870e6f40f9fee3a757fa889fcf55937f4ebdde896ad61567cd8746897efccbc6b5a13631da2933c1a4bdb99f069292adb3cc7b72b9c4ad1469e7e1070658d3832ff20e1c9c795b3e7e2680ef39e1255d07fe458eaa3f193143e07f6911f1cb18887f4b1f396b7fe7ec1df6458b3ea63c228326e4fff3da1f79ae354ed0142e3594edc4bb4ee25b887be3b8ee911c61ceff9aa7ed5a1fcb24d5d5d9f6ffff5934592a54a7daeba7ee0f8ecdb0fd8c36c272ddd78617b9ec3ff370952b7b18432e82c85f9dca2cb27b1322aaab801e437668251f5127f34d76aa3f91590e32ca9d76b083fa20fc8fffffa5c3f9c23098c22fcbd14da3dd56ec2b644d821b76dc34f8b8,0x222615e10b5b92b9c3567e02b9c3156a3971de330608820b328a144309d8c104fd4e8738db2bacb05c39311ff52e0e4a6b31386ac1070e1d9706b1890c67b8e1ab6377d4b682885ebca312ec4c37039ee2a59e13e653ce32bdc655ba306a3fc44d74d6d45d8c6f71767be3b776e1d],
[0x126df833c9578e78e5eeb332b4d3c37bc6281ccca85f65cad82a45f22cb7aa555a4be8f501fda56f6da7e75ec1ae1f9cba4acf06fc9c8e750b3d7b6f4c962d86a1cfefbae0d834bee17d35feaeef7d7dbaa73db375b36db0ab205798dedadceafbb35697f63c65e33c59b1b8ae62761d7df4c0be7cbf17fd5f0b6aeaa341718d4fe41f5bcfad91f19a3f4c58a2a500fd62947f0593bc3185ecdd9325107cdddfde5ad1a170f808f515aca9f5c159aff2edad8d7b4b705b151d80bacf227c40ee28a2ec8f4b86c516b6c1f79533b0d61c765f2d1644449a9bb3ac5a2d7eb613a1881e104155c7159de69f65059d1ee291596117053db79d3c44dcf3f4b7a22e1e5c3e3870abb66fc6c39c51e5fa71ca22d67155056382797d92fab3dc16e5b88b5e5a8a1358ef047edd80fb46153358279896682a0aa2b5b0b0fc42f7babaad4efc86e8e3cc02d6f1d5fe765f653e61cf30cb1f8a961e5405f90113c2fb3b2fa2652c81b079e5e5e774d6a16ba13aeb28eca6ec965332dc2565c2cb388c627e2d64ada5030aac3715ff2cb2,0x7d6a7f015fe18561de5692cf7a9fb0663e60ecfc83b910936e63e24ca4ee5619132463259e9153dbc101a59afc162cfcb81e32e0bbcc2f4f7c6e5df56cb2bb3edb8209c94cd38388df2bd87857790d50b7b2d3cbe4ac9b2bd40a1fec6adfdd5b641235b045cb2fa6628a28667ae18e9afdc6314cac384260ad6409dddfdb916a81d57f2dfb1dfa9c60e383ea9ad0ffeb2b260e74a70e0c23a83b03508231cb0e943ebeab924c3d126e1b1753a8f1d137a2e3ffc3e9b0f059b356a26c796e50a0e50498da739e01713f3c7318cad78ff0685e1ca85e8abffc7e5a0760b506dc72d982d5a794b0a3f17be08bdecb7776656fa9f8b41005bcc05eae86794487f50a20896a8f6db64a35ca4af769422c13cbf4c660004e84eba6efcb16a0a828a28b941f64dad7d6d4507ca02896b9f5514b5446317a2a8f96250b0b817bdc162dca61ff2cb2,0x237125097791428a13c80a0a98bb4100fd18ba39084842a80a2be721d8c191fd0755092963190396e49136c9aab75c9cb9e18e76598b75cf9f7997f799bc55c504d9d545075b51d81728461554d69f6bbb3aea5e565c7a532d718c42882092dc05ff2cb2a1538,0x4f9d2fda1f47692bf3f9e3b846ee7b0e97acaefcf307a73d0bcde37176d8c69fe2fb72b76b4566e2b49a1b43b653c59bc83d92bb925054e3ff6b47a916ff1a74dd6f28670f20dbba7002dff2ffff8ac84fc2dfffffed03aa05d4576529cc20b162c87080f3ddbf1daeea6e50b7d98f11bb528b945fe4578847dcc515cfebc43f2af056c1b93c102b29b5e8faaf2a5e75bbc9a479462aefde62306c29ffe7e36c8f707d6907bdb3f79978898fd27c5ff2cb249667e1373ffe5b2fc93ef8c2d6e14f8acf20ef4a59f9d41752921579c627e67ae1d3913ad21f8b944f3dff799e70498ed6c3eb64f9ac152fa9ac69628bd849d3cde95a1ab42ed23f9f8aa065ec85a5dbed80473cf9fb2b56df9f1c71f71368a87fdc24cff904128859a7a14ff921da7e881210b2059e625c84b2772c79446f18c74dbdc5b4da2dfcb6cca72cf51779b8bcf71caf3ca1c4a13c40228dc54f686e86e32a6b69d75d177b70ec631e53dc6f711,1,1,1,1,1,0x2a00f6dd382bfa90f9401679ea17cea2982fd95e28d8d55e0f4d221bf47d8f8ece644f73c1c14f21f605d40442d0215f2294e1dfb13f46ff5d335f661b3ec56e510de500a54ea1702c788c31971efc9033baff9b65324f6a13a6d294ff0cb23b3e530be2b99fd573e1c5f0a5f41b7e05dedd6d6eff7d3aa076f9fcffbf8cdeb0e79c30b98ed9a8edf0832b33b84985f791bb3c19274e75e3d3dc8811bf4bd766c20b165014cdbb40bd810d1aad0c0fc89437b90f6b830d9bdc878d8ddba0b3037663e9e1fd14908348fdc85faa05372840e393ef211c136214f80e92f8fc93644ddccadf9ed4ad44dbacdf98a21e5e524991ded7015ebba2d3111cd7ef8476e61e6572fe2eff07adcde6fbe1af6699dbe1afff1c3d481f545fbac1bf1fe99d47b845787350d99b5f3029afa65b9e0953afc6a7e21890c3953cce1bf1c1b8fa2dbf1a1f8c629f8b34d394ffc0184a948cbb4dccfe3d03a455aa1a3bd0d4c54faab9ef5536e7cbf579892a05d00e7f8fb139be6ddcd763f4ccfd8cc093a66272d7911bb89b855ee55ced1a39f1663316fc5af40636f3b2cf4f0623e99ed9278f2313339c0177f9779f80810e4e22bb4da15bec736c65a9bf4bdf5b4e15f92cf42c164b71f5c950e17d9e3e8a28bde4ae34bd767d77e7231a70c6365fee3c2598697303dfacecbd39acb01dd3fd62fa65ffac4ee9c11926c1c3f9db48fd6da63ffee1675e34ba45e8e229747a3566181dded465ab3112d9d1f77e57da65965fc007711839584ab308d326862c58a012a5d7acfd3d079364884b94b67c0d94258f7afd5b2d54607da7dad07cc3be0a59f3e32d6fa1f5c6813a886ae25bd9e7376b64509f42850c3ca01a89edd63ce381d11bd04605d0827318c6bfd6509adf4315521457c273810e21e86b62d8d554f3842867304379ac5ee2c637b435575d557cf9fbe2df32dfb85bed060d,0x3213b2d446bd9c6d9eaa9bde27aa6023f09ecea0ee32c81ac7554552893fbd758023caf3c0add278435e8681532ef4335e2531aa6c4d2e7ec7912dd0769330dc9d9aa2b7b8c26c77fea828aab6303096d546e2a2ed9a8796d551025c18344e1ad6bd30c9d75d,0xc7d2320f75d7cd5e83ce44ddee0410462cc3f0f81f94d5f36f2c6d3aa34a48477246e73dba306de93bfa9b228cf1a5e5b39fac06878adc36c04060c114cefaa3cf1b8027e8f98933e95c7dcd25b8c46cf9f4b5afd457cd5f30af8e5be56c7abfb47e93eaeaf9f280f2836e6be10dff8c9fb5a3ecc2d3cb1fa77f538a5f70edefafb01cacb9ae10b67b47e6b5def1c1c2cfcb81cc33ef5b836207a6302ccbe930d67faa1b335a4ba6dd08201e501b8085e054b53c71f677c38d3e24e069c710f754efaa00d6e72d9366ec2712e72a5146fc2683e5c525cb356776c858d6f9829bf7759c75b063db60cedb67c7b6d28ff6da7e11a6fd7c7e6003198659e520112c4a947b64052ce44ae8eaad2d7d2d7c29e0207dddfe5cf6ef4b3c1aa7d4522c7daa65e50e9cf4545b38b3d0599380472ded2a2738b79eece7ab24e091ca51cbcbca03cb2f9f3e9b5171735a8513fbdfc4aff591642850c554d057c52c5ae0b347286b5a963545fafeb57ebe0febaeaa79f3f7c9eb7e7dc4f4a0c36,0x746a912e6ceb4c0b0fa4da537d6aa270f73c51f61ede7805a6a05b9470468b9222cbeee4ebbf2cb68ce3a5382e2c50f9e55f03e45d66f19b166f5418eff2febbfc85dd6b71fd34bbc09a56d99b8b4b2fc6a2f90f6d056c266ca4561a5177038b71a05fe830c25f5601718e249f9ff4564bbc505b6319764ea8bf833bb002cb41803e3fe3149a9380df3e2c52ffcb5f8643fb8b133a99c7eb9151347afe661f15e813dd7193fb57fe2963ff092f96e14738724e5e0a3023d6b147d17ecf2ba518f87625d47949293a8520a1fe8e597b039cddd53b2c3396be2cd74e74d1bae84f368de4e47669ec16e411b17f64dc75d9e927fff5429bec555aafcb2f4959bbdb57ff2cb21edb1f6b4272f0dcb566750b8597559527d1df6e3f4eefb71faec5fbd36982537dbdbfcd765d8c63257b0fd7d5b51f9ced99df6fda17d434d8ffe1ab26f4083c04f2243e67bf91b2d1e3eb97a27e5f220f36d77e1fdd9a94cc87fa70578aadaad4e20ccfe25d5561e32efb777271b08f91ab99dc2b9a07980885150f0ccaaafc2dc2c993ded635a66982c19b584cc3fcea3f863f3debc010ce01f9a6fb385ce8e60305cfe38fe1fff8b602d2dbfffffa36fd3dadf0fcc6de5731a9bed401c405d01f97fff87b40d6ff9a4fe03fea03ddebae64cde5316b7ab587beb1fbd6c9ead6a9e3a93d8e320fcab212ccb23e7c3638f58b3d66cf5911c3dbedc443ddbe4c646c518c989bc86eb78c6b5ab3bd71d27d7b7b8becefb3876a9f4c29b73c79e634e7ddb43da9727cf7d9f713e2cf8af6f7945b815528afa194c0257013bdde8f773b9458b9d7be9b34b564bdd1ff15d8b997dff2dba869daccbccfb92d77cff64b5171cdf79e051e198b974cf93a75e5fcf9312fba5f339f9c51f162c57d6b261f50d400ce3506cbec506aabd2e41e87cc7a207e865f0c8f474b99dece0bf38bbfac69e12dd7c3c70258ee5adfc3d7af41d635b5accc7541e8470863fc07205ba6dee917197cbe5fafd757a1b659b11fb84a15b3c914bb42b423a14ada1ba1b8427b363b42868be333de61d765f30cbef40f7037a12eeb1de9855cf1c86e1beb69b55f2f9817c7e51e801f0c05b27d970f405546e7622e862ec00e514d7bff5516e2a92be8309ed6ad714d14c109af70d6c5a8,0x13e4593af5f56ec77387f1277b996b8236581b0d475523cf9b95ec2a4f751cfc0ecc1b3dabe9eddde850b9693a9c2dc228cb38be58f20f6e79cf678e7bb8a4047507e7cf3cc07390ff423913b667e13dd158e1b75608d5b2fb5ec3698aef0829e27bc371b8f0b4d90e71514c42c5a707e14cb6186f5329c93ee11965769e8a58b5a3c9b914cc38927e9b4d2d18c5daa099e610cb541e15c7fb8c224474be13426b4619ea0be9679aeb8b69f54b5d54f3f3e7d67dc2568a8,1,0x2e0f904171e66760b0ff4df7d81b0372603d619382c14d267a14a5f2253e5d85df82dbe66ecce2a9d42d6fa4b8c94586557dbbee2c62a7cfcacc9ba7313fd14a9cb03ae9a0748ee882b051832ed1f1bee9b5b9fb99c0a4e3b97a2339e9c5e5c305fa70036637dc9ddc80649791e3452ba2de65a99f1fe94e09e4279e5f770aed30deeece064849bec2fe7c3f9815edf3e28949999c2df6d398ac74e2de4ee555bfc82c9f217fffbbb0f94cbcfc8a9cbc91526969fcfcab8d78b533880c0f2120c98a0dd2cb0b7c5dec151016d94e617df37fdb5065df2183d4e2ac6fc2dbddfa94f9ba38767bb9096d2fdbb1728aec56b853102198ff87c35dbd37a27d136f66ee799f9bcbc34fe5262cca24f3fd165903f226942082003e997ad7ee8313f7f13500fb73309f111cc0aa0d532e7db18c350d3dddef9ff97fdbbb6f8281eb393355c6088c1610e11942e77fa2cdfbb9edb9bffb3dcf2e7f89c96edd9e99d57d294bf7d2e6fd3292027fedcef814f246403b9b1843622b7d274454326e7a4bbf4b778333ba33e58c618dd9538f2735d284d7b7b5c83684fb6e5145f4f9efbb70dd70d524b3b3ffaeb1d3298f7bcad342a632f377af21ccea7e329418e2e1a478dc52f8a6ecbbbbca738f947652599f4f39727326ee3b4724c6fce481c4ec0f7172bcd449bf8b278e2368e043a65c5d86522fabde7e2891d5335f22f2fbd38b33efe290fbc870458670a2e2b3262efd7b80cc157192ee1e42ed963f1ee23fc299cfe5e3c89fc5b21da4f1b318b188426c92e6abf28aef971419b33c1981be68f95fc302e7f11b493cab2dfc050a677fecf36f819f53bbc23e5e51c4fcae58feca70fef48ab8aadd20991917c522c14c1b06e5439c84b7b956e85777ddd162c53ee9fca8f2763fa6c64faf8ec3a55a1ce2ef43ef8c33499579151381e162afd1571c4c8cceef95dc1633f94ab73e28e904cc0aaf967dc1a1e3aebb92d8cee2d937196590e3d09fffff851f66d93e29f167f289edaecd6f65b65901da1afeb8d871b16810e502359d35b510a2388a2f7118c530],
[0xbb914d151be312a07a7ff7bfde8ff53f53f3167c17c58358c0af676d23d10c79ee8ebeab2c8ad8cf9ce72814ab04f92aeefa8a4abd793d457a213989fe8a54f86ff5cf5d3306fe8a512590fb40dc75b1fcfab7cb5c73ee8c0ff854ba17e8cca3cc29cdb99c7a48e0b33814c6f695dc2e9829b90b8164a2b2bd251fa71de08e4c99fad9799832a9f201181b4c7ffc0bb5bf1132ac08e95f77f4bf907c479443d00dbe37a6475608a5f373f1738ce9ef3df359d38dcd3852bf7eebdadf96e9d0d348c31f15a65976340d375f38ef4b914c23c91ce07de30ff7f2175a0a56ba033bb7ed19308fe21bd2c0914c89a6e37b197390d4a81718c3cc2dabb56029a3e7e634db53f91f3220239e509fe9111893f9ba7b1f2ae0b2ba1e1997ce7b18fe7e790d70ccc7640b9d0e4186070a93830f98d063d59066e3a4d9449b412efdca5810d0621ccca498ba412d252f23be922f44af7c916b4b799c94373d5efe372d72b1983d6ec8962d6fc6b309df2ec94f1e4a6653a1e2905e1f9e74c398ac7c6bdef4f6b89373e95279a65ebb6a2339db7e7ef374bfca2635cda4876cf877d35493695aa7e7ffed3e507cebfd1e8bdafb9c21cea13649ceaf1069198e55088d2f053b85249b4e7fc4b80e7cf8cffca6622ed332923e63e7f6830db09a07d0719af833a7c0ecae53266ca64f1f36d0ad35b6d330dc2b836dd4cd773f8b9773f37f845e9b73f383515b0e2e72e8bb7bba099ce4ddfe63ddb9bc2df5f1da7ba2b3b4dd373b56f8c334a0e5240ac72b8f676eefdd08f61da669d91da7fe73e2b35009c11ca4cff9224bf7ffb19a7fffff70773c077c577d4d8bc1e4f6d3a366127ffff011ebe7b4367ee2bd5e88a835f8e9293dd4aeec4f3f4c3f72c9e94c7495cd3b2967e49507faeaecd38d32525064ac856cebb5e6cc15766cadbd82f79181cab6158964577d3a628adf8836ff30c7b495cabb7b7bf6edabfece4ba4f22ec03b9c983d0eedf94a11ab6cb333e13fa361060c176dfec6db9fbd992cff89be099a61992fcb2cbf8d96ef697e0820b13e4e0dd5dcbbf7931b3a1979fca288c11ddef7105b4da8a2c8fed860e9943adc38fe86a2e2432d12a50a78dae36a6b6b643b186c16ce830,1,0x1aaa6c428aa231cb28b20af7b51fa8aaa0275d77fffffb455a88a289e4c292a5a,1,0x357abd2d93b5047b8b9e66eddf3f34f3250e66ee7edb457768904f76a2ce1bd364d343ab9339a72b4d147e155c5731342fc3894fd4f8cf8be5c6ff639679d2e61c6e397ca32cfba7d2a14284b5503801cdd86a7e519ba57def55fb4276553969d1cec2ba7bb935d4b5127e3c9a4c8f96c77f2ccbf565f65363fbf71cadef53698297cc91b1fd7e552b742b606ee63566355f1731e9fdd7c7913d936f356f5253d74577e63f517dee3907b27a61b66942dfb169bdd429310a311bceeffecf18e8bc257e30b7ef6a246deb0fe9fbd5ce7f510aa455cde2a9f393054d726f12b9f5e6f57e58a5a42a2b5de1eba760967962397fb443336abf65be885f1fd1a847927f33cfec9bd870157c96d75be4ab6a19b498e9ce30cf2ce489bd0d2528aa2234708fc0c3e695920d3151a362da849672873877456f394535b136b7728da5b72e96ce8a9e36dfb4b9b544d9cf28b83c9379b11705b6945b93e7b3a5d8af144ba889fb607984527f24ea316e22a3f4961bb96760edd396d8e7cf9ee196435135d7531ffa8ae2237558a8bdd9dc5feaa39d71c7715e5a86aa30aa353541756d59f2b6bfd44c231ac865ce22d1072875d76bfffac375edcb38dab5187947173e4e75fae96bac2dc21bb36e1b10b8,0x1206fc91264d0f842869cb19926babc6b373412727c4657d3395eee4b12d2b8b9cf312ea35ab30593c2fc4b957e85e2b42af44b325081dc499034abc2f27870b7f530604957016790a7dfff77fff12339992752700c6494fb3fdd880777a23729a6e4c3329664bcd4e07237df965e1bec56936efcfdb3bd3af3f70fa81f3afa92e8dbe02b955e21bad31c3509c7adfdf31f2b8eb45608fb49f68355b99a43e926f7f437e28d8e3a86fb1e3efae8362e3650bcf3c3251258a2fe97fff01b7f502b80df7631c7c1660573fbfd69ff56969d3d4a668eaff58bff4d34bad6fbdc057a9539aa12d338924b5ab5496af986dfea12d4f95c7c4b5d0f7a196d35b762f753dfc5c6b59dca23066481ef6ad3c9b795e96a5bbdbbefffcb5a348a4e2e6b6ea1c846d1b74776e44a259afe91477d5feaabd3fe5477c11e13916cb28c5f639177d945cb59be505bc1d3caaac6fffe4ecb525dc63809cc31594ff8d9cf12dcd5b5ad2cd57ccdb4418357392df973fcac4f122a93736957be9123d0fcf009f1dc9e2a60f1414b24fb67fdb32f0cc9bbef7cd33b8b28df6936ddf7fd1ac1d3b8456254fa3ff90159b170f8994b835052ef8573dc0e0dc7fd773c157795d799013f382696516d1080ee184ba10eb0215a55819d70464ce930a1028c63165964014b03daeadaff65c0e231b88d06ed3a2aa1adfe75b720b24b7193aeba073183b5549471557b8a,1,1,0x1a397e88533e4c176c298dbf3251cfa3fdef6a6cca8566762144813b6c308176e656aced490630979450b73d5ffea157c8231f3e9feb038be047e5fbc21e5cd15f831aaf5ca5a82ab6c9d5ced87a5d7e725931a3423d51a605d26d59f9cdcc5e55e3e818cfb7c21a89652bc82d690dd2477fffba137cd3e7792ca3d31560ad31683b99303198a090b8573c32393a98b0850e25f6eaa9feec1d8b13fb4c7ad24aa36d845f965719728adaaab6da9ad698545714ebaee518c6a2a707ebffffe14f9f3e2800c22836130,0x31557ed5162742d39aad2e96697efe1a9dbefd79bfd3f764da577b4a6b35c82cdfdd799b60a037d70dc81cc4e9b0328ff3f05879ca55778fb7f89088562de499dd8ca191bea5e33f7ef2d143fb411b0b34a7d35e417af51594b3477ce2779bc2854a37fdb4778d439147229af9896661fed308eff7ec3ee9aafb08e3c3b62dc3b2a51f2573c3b3031bf5ce3f9f9bf59d78cca8396b859b67e0c0d61cc6c4936f66abf2c7b0777f3cc2056940cb2785f32611bdf5d5f97aa0f56715dc657b0acd615b5ad4bb226ddc1c141ea4f2dd3ca4eea2e2a27d25e46e912ec19194cc49461af2f06ced2d6103810f0714480ebaee496b94525f7b6a1c7838c58ef61c71e26100ee0817e88ae1a8fffff85b6c3d4783db08f7ba8261557b8a,0x105db41110d91184225b029f09892cc4bf9977038f2ca2ca7c8694560d4412c915b3dadff96593b93aed6d56f27d4273c443e7ea056134a070d6b76da7d43aebb95556a3c1d411c4631db6c371fffff0a7cfadc253f3e7e1a8,1,1,0x56b7de837a80527aeb10533bcd150f942a6546afb792d10c177e8557b79a5fdab505275381dc623df9dbf8da493df0f528e1a4120cc3ee32437dafb448a1cfc86fe68348dd8bf04996517263a4ad5fc53f15283c8fa7e05cc205b4f864f1a859970efe6d571eaf7cafc17859c0cc7b421248a458fe137f74a9efa2a4646e83e4efdfa7d2a5265a41c8f58d33cfecdd31b9c3c3de3f3e4a0c491beb85096ea4df539973e1a1f6a74d2dd1bfa78de64f9929646569c340c658c8602da2401ced1f2f3cbe6fe54366f6b999ff471d2327fd1b0dbef44e103f6a8f20639de354a5dcaeffee6cf7b4ff21b94ec92249ecfce3c7228faa4ab7fab777030cb7924c49d1dca0c1f896619cb6d65cf557e776f8e69e2e3215d2c28ec4fe4b375fae561bc094be6e5f8e34ce53988598d5f841df842daa8f4daee44929890199d5c4acee74061491cca37ff0e4a3a533efd53344fbb0e1c47fd896da6537fb0dfc482c70170acccb2d965d41a256edc9d9ba9fe349cd1ab7b20b37f1816ab78ae3c78dfe10fee3d69316de957fc7de7373a53cb163f382c943a03221ee131abe0a97aa4e6a96ad2adeb9fdeb8f38a6163546454bd52b9ea5c9e7e6e3f68dab38ec399e57839faa2ad337594b53abc1372927cac5c0a04f9eac7864346e7ec38db91f553240a0cc2a3b8c5a5b5e91c395ab364a7b55f9e55f4f529c25a83ff995f35fb32a6394c7caabcc6a19542913bd9182a59c6e74b0a9413fb85625a9ac8fa26dfbe9e75105192f79cef69394bd566cc77cd893771b38d367e2b5b797966d26732f255f629b5a425fb624f8dbd74ab5dbd801f579fe6d635bc91cf246dd98929837473a7ac0e6e12f67ee2d3f4e50e53577a226eebf443edaf4bb3289038449924b71b6d5028f08a79005619cbde3f8775932b4c085d447a76be54b78ea57e9db9c5fb08a77873ce2abd30fced8e5b37a0b49990a6d2ec23e7b67e11299e269544fa865313a899dd7bdb55c5c35ad75d772aa88aa3188e3ffffe154e2a28fa53e7c04a27027ad425,0xb66b3f551cb2cbf9ef08aa6a56c4d69f6983be0eb0d404105b4f3e7e2b5adc260d6cf50d,0x2db7f4c8e9fc4a0ab308f6b4f89b7eb8b5b1ac3f76f4c5d758fa610b3638999d5d6a12fcab9f8d73d43add4cebdb08d9d75d65032c3873ae676ff5e474d6b21f750bf32c6e0c130b72e4ed5382e6a8e0ac2c4e9b75b52db529f68e536b7245f7fdb03fcc98d603be3f613d22fc7f753ff80ee514a8b1beda7cfa51563a7a380beea0bf0d884a2776750bb15da773b61120e42d28cd16cf96aef6dbd3ee2d9963586ebc39eb1b5a7d189bcb643a936cce572aa939517f85a6c097932c5b7251e47fe447ffa396579f6e1f5afb043ed5f5930f7da2d59ad95b59b2d0399791beb2dbcc2ad2b5acb88db2d596e273a42b34f27d7ddcf309ed87e9f572bf76e09e36fd75aedcf3e4631a0d71ba9d6e2b8e343920807c8ad93bacdb6af6dd9eea1cc876cb388f51b411cc2b7546f6aaeaf6e16e72ea36e8551e65bffffe16d5b115315b1f72b80ab1efa59cb1a85264608c962f4a45a6d64d6801a388c6c981c11707b8aebae1ba0f83d5c54589790e75c59726e438ca7ca7155933ba032cb24a7cf9fa9f3e9945db7017fbdee03eb6a0fa8b5041de513d96a9ecfb4b5425a9e1f459972654aca7d96a8b4113eb2038],
[0x1cbaf1ee06731cd6e708dfc7cd09b4070e7ef0117f25b4d9b36dafbf9b17567d880c49ee69625ca87981730622b87608dd263c3b9e1d213b6c3405adf0cca3b0febf78eddef6fce0d268c31c880eb46bf38afa33e8a10f8d7ee00e5db01f6ee61f97342b8f82b64b556d96eb74e2fcbbbce8edbe47d97a16d10afd1cb6d999c17dadaff880f1bb749e8860863162c50f41bcca5568c6b85b016b88d9cf9da6b1ecde6b55356fc1d4f515fa7938e7b01848fad680dca587eb459fad1151ad0e0ab2cc07193dd6c389eea0438b413b17b694b8aa75ad8d66af0186555fe26b50c42aad8fb5a94127cf9f1446e0045c21437b88b3d0a1e5a8,0x348ab7d5de91351f575a449a93b0ac9eea0433d9bddc63b467bdc51b88c5b551aa8bb4772e53631ecfce6fd0609ecfce6fd0609bc799cdd9f37754f6e3c1d4f53de1b8f06d9cc3fc514f711457b80a22338,0x1a261027bf14b69df1efc4ada36972bf4ffd8b7c63e942faf239fa0f3a6089efb92c87d517f59b4ce0cbf8f936cb53f3a933767330d27309c003cde9eeaee4fce696bf6e2a36cb38fee4177a53ef43e6b1cfdf50c50f2f304f9c2ed23fef4ad3e8a8cc0b3db9e5e850c938f73e7fcca3dd982c5ebc3e8e1176f8f9f9b0c7db634bb886722a794433915263db2e960867c65ab274130657acb71ac169432c656b7948b95f66d9658b162bdc797a7b9ea2efe5dcf739823730dc0202c1fc90434f24d2037d82b884d29e1ecf32e78238210bbb430ee5254524376916b47a1b47a1f62cf9ce5beced2df67116287b7296225cbcf1f55d9d545adb96d6c625afe431b88c5b54ee555fe26b5a58c36d20aab63ed6a59f3e7c5888d40b8,0xd3b26d961ef8fe2d99197d8c1bfbef5d3d3fef0c77af37fddb1e05b3cf4dadfd373f0eff66932a725f733665eaf1c583e32ae3ab9250bb5660d3b5fa53314ebc788752a6f6a6cce247476e8cc541b27f451f6f0b3d47d2e4f839cc7058b9cf28271049b75fee9a8ccf922ddf3efe6b8f9fb1eb9230af34983f2793512cdfe1c6439f161fce804ddb6942de7cb8c99f379f6ea5239a332ba488f108e0ab61b9f7c38bce2bf653e7cf07c90e521b09e486c92e8e6c73ae3732deef39ed5bf67896ae15aafc8b71ba74a9f80a98a116daa302b5e6565f1dfddf4f39f90b3d476586a943a0b7d8f7bd03aa5d285e49b1b696e0b5450956ea2f4ad55f09ed9d5d4671cf2ef67a7bd871b6c287297c99eceada82f1cf4284bd018b1e8ec5e99784368daaffb2c71b5d6e4eef6f0e26b032db9467c621ebde9fecfd3150566c5434777bae78f513efcec7bc2e89ad6d46871b52f76f025f130aab6b8afb0b3aaa83ed03888b8,0x33eae22da2dab68bc1d4f4b584d2d4525dae318bad6b679eea8fce0fd65965fc20824a7de8,0x27f6cfbb5c45ebdaae2aaa7c63176a8b545169c535ad8b96597fa3e96820822c85e8,0x9695143b899d82189150bc7988b92d54faaa8aa8fd45c455113d15570cb96551917c3cbe1e196a2318ba86aa2b5ad2dfffff0b6db67d,0x34f338aa4dec27e96a893a79155041faaf59f8a2d5454b9647f2433d0cf096a2318bb53ee1ad6cffffff85b6db4f,0x36e99782fc8920934708d41d33ccc6d36a2a1d6994e32c81e0c49252a231449135d68ec6317670ebaee54d6d7f8c42776b8,0x6af4b99430d93b5e54b347f6bb81d5a5dd73d6be1e8e363df18c6a22d220820b6a13b4a6fbc075159396597f768376e2aae071fffff881f078aa22,0xc6aa6ca76a2ef556db7b6a8caabfb6316ba1543aefaf60ae02,0xc868ee6aa86b31d3bb387635575fffaa09147513a4c3af46554eb6316d76a8dafb5c6ceed38,0xff37f31cb1985c3ee9ffcbca4b87c97ffe2e13fee3f8e3d4b6976c49d74c1dcb2cae29ada883e1a3711,0x16d544fd551fa8fffff8496abd73da7db719553bb6db44fa7cf966a18ad,0x2daa8d1d7547a4b376b76ab2db6d8b3ed435f6e02aaff14511f6c542d4a952cf,0x16d544fd545fffff859553bb6db4494f9f3e95e89f547a4b0d6d42d3ed4adb8],
[0x1977e59dd97aaf4a31884105b54438aaa6fae2a30a4a7cfdc1fcb2c8b73aed43b3ffffff16a90c40f958ae22,0x5b55176ab2db6d9962d40555fe28a23e952a59e5aa8f770d656d435f5b15a85b38,0x16d5469b04557acb35daacb6db6658b0435f62b42aaff14511f6a1b84a952cf,0xe3bff79716254bdae2e233e2331fcf8591623f9f12f68535d95995c4bcce4a07932bb3c4ee1bfee3fff0e2287f492ed565156c42ccfd534269671554628c62d0aa1a0453889e86edb341f2b1a88b633db145e8,0x2870d71443509934661fb5d92c8889c358c440b2f75d772c200ffb3ce57a565deb3f61ff6b4c48d055b51ff06d89ada092d00d9edc22a2b681f2b15c455b6d4d8b08,0x5d7425aef1eeb3613032136398372cdd28957d2cffe995ecd34fefce705c12dfafdf1dfcd99de95b3bc4cffffb07c9fe876dedb2460adf5e74d83374efd9e96402e9c73f6d81d3f24dbbfa5054a198c758a0bbc231248050f924f7bf6d2a4865944e93c9f891801fe67b2a44ce2651fb7c15eb8c3eba2de87f1659611931cbbc20820c8e6afcc69aa4c69abe50ebb840efaef6a8c92435613beb2cfd965cb88f2a76e2e1df9e3e65b187adddb9445a52eae28567b6db7a98b796ebcb947195ee397970876aa1700eb69407154630a6c62d,0x1be13d27d4d6ea72f6448637143ca49fd8af45fb181c55771887c6de7ca10a11574eaa72daa0281fbc198b2c8cf2106da16cd0f17283daed98c31dfe1d2bff282dc4a387860eba29cb9cd92a0e5d3ec6351189e850edfa3165f9729491c51628807628abda8ac229f5ad6bd1e236aaaa1e8cb2cbfc5aa4a59d75d8c5d884105b21aa43162d40a9ae22c57b7111f8a2,0x6f850d2599abbbc2ef484ad95ede3e6827fc13a8dfb184dfdd60b63e8b7317408ec2ae9f6ae3b0170d67e387726e728a67d00a9788db2aecb2c7cc5e61c2194bb65e80fa0fa5131be425aab89f84d7f6c6f85adca70ae1ad27783f76697164ac2dbade92fad242855fb29661ebdfce1c27a268f1e0428e1e532b2d79347722b50caf493add25d372cb2ff145121b86565ae4cd43b18c7608209e80f4707cf9f4ada50e51557b8a9f3e7c5,0x4952eb928a62a4682ecd7ce11700fee28a207c0a37193df5ef99ae7c8e96aecfe31c71b5fce4432b60af20fc4fc55d91ede83da627aaacb2feb644afc476107b095ef08ccf7a5053014c39c44e1c47e9578f9f2af5bb8883046b7f4b09ecbfe597ae5b1edb41e4d1dc8baf68261b5ee2318bbea5b5846db47945a9092a509b4b810708cb2cbfd35b510611,0x92a4a4d309904ff670fc3916e1551b4c3656be52ac0ae3517f356e4334f4bcdf3d5f6a71fcc6fb63be63e51ceb7b1823d2e5079ccb62a7968b7c99d9fe8514411e70e368d27e25c7ab02fcb32e7c196734ffd8990991b728dae61f966e1bbea5b5b53c3116a5d8c63da180e5a8db6cb2cbfd35b5107b8ed711,0x20a9596eecf0afb577462cb1a8952f306e55b279e774b5b86eda2f375f245bc4d42e38a088a2e5c03ee76d2a3f218a27d3ac3e8d290b66301d79346fb42b0465cae24f191c656b97d797d79fc7d8c2afe9e5bededb74f1aba0e92d5c5df866fcef1f60bec10fa67d307764c4a6b43dad76318bae97ddcb2cbfd5c3ed4553ed56640e387d7d7d0820b688fc5150a30,0x1500a60f31ee0c104998087e87ad5fadc86f8c2b068261abfeaa7132899b2bd13c526544c5d965276cacacb51aff56a0b32e450f7b65bdcd3ed5c521a2d540f0a1f701f50fa94bf0f0f0faaa6e5965fe28a2421ecacb5c99a876318ec1041410071c1f3e7d2cf9f3e2d0aa8,0xd4f03da6cda7d51eee2abd73e29c4518c5d4b547d2b5adcb24b97ffffc2,0x2b5e8722654ed36b276a9310c1e03dd536a1b579f713e79f389f4d8d367d47ffffc2a8b6a4ad6fad29f,0x2e1c438e22ad89118c23cb731223dfd08e114541dcf71a88c5c40b5f98f95ab8a684d6baebb97fffb7fa0b6a,0x1bd40ee59d5e5de436993e3b0aa0209b39248d44622fd5917c4b3e3d77951db9b33afd615025c5713082a77275d0b64e7baa6ce1b4d6b62ebaee55fffd376a8],
[0x147bf6b249a385d286e0dfb6a136f0749ebc02b60718555468fd51f6b7fb46c38dafb5c6d5b18463175ad89a96aa7e59218a6197ffffc2,0x68fd2575b16e554d3f8f963f38ff541362d9b1633e3535d545b142d3f1a8,0x265471bafdb957705c2cd3d31e0b7e57c895ccbf1168f472f77920d523f3163dd1bfed9910d66545b56d8f55fb05ff5afbd2f6203d3067154723fee2b8cff066525fa94eae644ef5b998baf7bfe65d05eece96aeb99786733a280bbe8aaac7f50181935649e67252960f7fdbfff8c71bdaec5d6f8c51314e6d1be71b32a8bf740d2521948dd3a0a278921c4cfc83620a498714ce518b5e451e21373f1b812f4f867ec2e2b9ae0a4e1b23263309c37f4ed2b68daadff0caab83b10a695c5ec42c3a9a5301d4063167b9e1cd0de60b92237cbd124cbf3c1cfa6ff1bf869a7a46f8c583163e633920e77f7c9fe37fffbff652fde03ee252266bd7fc79e99fb313f0cac6ff8a6e7fd55c0922c4e9a011848da653aa230309232c42c6c5a8cc872a52e70e913eabbcea25614d7cd45d55e173b173939c65e1ab9f6134ac0d48b814f84b79b95ab87b612ce5373c9e1cff81decf23c8ca77f78741033e0a5e9f77733c66458f9f05df4379f6a5f186033669467e831de1f3285995108136a30a7747a529d1c2c4ccccd11675c06326ac8c88051673460c91efd33af07a0be325aee79ffa8182d0194e05f90365b81e3f4a96a7d0db2ffbe0e9c8de37325c9bd0a87e31b370aea0c72f837faae54e71cc7e5bd3bd93bdb056adf9410b3c77d3fa40a43eee71eb038125b0d38ecd499d06bd0f04429653307e926e5256cd7d76951a4b33e7e64ba602375537fe3e6c7c7c334c86391e62d3e2490fa4a0fcc861c87e051b3b2bc2f4bf1ed44786d5ce4da119321389b9525db67a837f6bbf8b620fab2aad1487c94dfd616e5baa33f82f4ce0fbbe5641e685f382fdd37f7cfde7b4f6a460a780c9036480f7ba581b2c70c1baffbebf54faf37fa0cd64ee7e9a5570971b53dc5616533ef5705c9f248ad86dbe8a6cf97ca26617ffe30cf7ac6ae910cdf3bf1efacc6c447c10d953f86d4fb3b5e05c233ee34ee1e1aa034dc558f90543dc64dccfd6eef27dfcd3ccf86e8ff31b9d23e74db743f4c5e728fdadc7bbceabe3c2ff7f0624f476c33c86c1e2785c2430c65580672a3fdac19faf31de3cd3cf875f14c092cabcd1c499fffff09b3d2e115236697d05bd433cb222b4f326129318c5da4a690ae3f15678dbd146f3e15b5e563a9db6bcc151c39c778d8a73bd0ee6a7c5febd17b77932babbf5dbd3bf6c3979fee8774d223a4e1022693eb6e511fb409855e150abea7ecd6b0c1f3b3639d755b2b6b59b9f735c78ece7a0e9720e96cd7d8f11a62234fcff3db5f57d3130a95a4e1a6fb9ca1f6d41bbab04f0dcbeff023c3739076fe3d83524729fa1dfffba876f2f31b208ff86873873877db4dd9c97f9ad6ccd8fbfffc236178373009bcab4b0742acc39e19985678e78678fd5659f3989539a59e499377f411b22497499af4be36fa057dc7770e7012d452d894dd9c6e96e1d892ce228a24b61a5c20f71056d27928e2870e8e2397b64bab48b7ce8e121f4b102181c3a63c9c3479a5d2a38198a58e38a9a8b1278fc15ada798bd13394f61613e39ccdb073ae254eca46b77b794dbc6bd19e4a520a0c63c49ae073850c6f4107e91d878436a02a8ffb54540de837bc21a8938b803d41aa063dc5eb7191f3181f3e7f0ce128c35998f906e2a8d707e78338,0xb2bcb2e5587cdf72dded943d0b8e75fe0bfc6faf3566c31bdab37f613d16b2b42fe4cdbc570dfb42193793c9cf382197c3799bef345cf1172a2afb69f9c4e22b7f21a61075ef8f3fef1f9fd98d3df19f19e00ebe927b7c1bb19aa731fa714a523ecadf15dc07dbb73f6a7ec2e6708c219ef75d8aec52c6afccbacf865f63eeab9ac81e8bd953b04c8ee3d38caf21e47dac3c71e4eeaba6fc49ea947e1dcb7ed665bdbadee3d27b849ea8d38a91cacd1bf51b5599762db160d735ab087c18d4b914187487ee3a6542cb16841e1fe1c4f222a803ebd12e2de5ecb37c5c779ebc57994d6ed8afc2beda14a121090f3b79bc861f751070e9677379f30976f59b56cb10e314aa6307639234b1418ae2234460071d659bacb37a7838b9bb08730d2b3d249e9ef724f25bc81c46934216277193a59c5b72770db88b51fea109f4a7df4fbe81de8e0fa57766aefcc9c8ccbd895650d61ad9067c115056a6a29ed5c4f34fb8a35184f7b3de8,0x9b0610a3b0efa0c245c41adf1db16b7d6fa1438615b4347ae478c0306770bf64c1d43cbad08b68f5838c4e33064acb086e98319a38779a60cf9961d975fb58e82c86c2d9adc191805560d317e03dfefe3deecbdb8275df8ddc2e0a4c03082b0a764a3db291202e4119202485fdfb1aae0488a164913084508284b4806f013173af528bbe66eb0e23a29f7992222fc29f38328f997e90d17eb7372c3406fba30534220ae4e7c8e571ea8c14d4882c559a2e9191b80f96ca3fdfc4c402b16e04a0e8b334fa408b947be408de0d82c1c2e768c7a278f8ea34911fa9355b33fb3d469076e7c882b2529605cee7b849ea2e60c3093f0f4564192532d362e5dcf1105ea052780b344797385b7338e409307e46e0cbf428deebee0c80fa06178e38e5917f231080332ffc30558fb3082be20bc268e1459664c39b8d0ad82e0ab1178df5a987258fff60fe790b8bf597b073178401892b6116fc5dffeb7d6ff7d956fadf0f0ed45cde42f540836c5db8758460eaee65a045033790669ee0cd63c5da99b7430de566885fa6347317a83e54a4a0c7d128fbb080d31e09d8f23c25b1990e1382e62a20fd6766ec278092e0fc0fdfe04b2a2934b9992d294975b624916c6f3ff707b8ef9049bc5c207fbd1ad5b3e057d35206cc1d6fcc82b60d09c59a43314bcd066104e7f124416368f06ba7e815c95636833621bf1e22e4238916e645ae32f6478f132cb0f8b89ea02c186539797d370e3f314ac51e50b707f3f3f021a0bd9879d8c7b47dd9d155ae08a40b883f906f00b47a419c92fdf39dfbae105a9a3e4be3f688b11a640cc59fc386f88501be850c10ad5b97e1e2596b83ebfa16092630848f9feff1f73109b6c75b4e77fe57218bf184db3115a2b1c42bbcbef14b76ddef7131737c453ac886ea39fd96feea64c462dc9bfb83af841a3336ddf38631832123ab068258721f9606ffdb258be2c1a770be461ebfa61bd84193700526c8403130839dade789f85619790f51d02dda60fc708c697eb838b42cde884386db6aa3f4a49ba8207de828dfefb11f75eae0df6985049e9e7cdd29eb12bb8303aa5b0e641d0be71b77f59659098b2cbd52bfe6db3dcb9fe7843a65a602f5a60ce6fc37b84c3f7357d8707fb82599dc1fbb1ee86291ec83273f0db05d763faa3f0352637d03e738b4c18d34c8d8f3d898f490cc4fc5cd8664c3092efd69df5e1eb423db79dd1f894c07c5bed7a28b0b58e7c65efcb2f2283c22e3c78bdd70dc3ef9caec19769e6c7b1d30e9dabe7e8bfe834307cbf44ba4a742f40882d03ac55b83ac69e2e6fcdf02c9c87317839845fec2f17570ea0b185eaec1b3660e628d16ab04aed60fe55c4978f8c72ac1ce58cb131e96b1a4b945c776217823d190e4ad8b2acc187ce40c59164051e34c82495c666d6092b05a9118073e76720ba80d68019e94d86160203b4dd48413c4695190651e3ddf709fa49fc79938ce3934ad12c9c99247c338726bc49c781a1666afbe20e7bbc43c691cc89a84662f4c84849ca7169837797be2fddf997f0667cfdeb7dfd2388c566fec7eff2b3e7dcc16ec0d1640e9909a7350fa1e29911f225c353267e8eb0de4c6874c17cbe3e6cda1908f1ca7bdb20ae7af55225106b1aebe2b7abddca07cc76b950cda2d108390f5283399c5e561d4c61371c96d4c2efd9e0a924527bbf88ccc28e5c2f377e9993e84f9f36e779baf8cc049bece7194e8097648048d24cebcb717aa576fdcc1696d1b81ec9b560bf26fb9c66b99b482c4ce44f199b6fbb3acbf66c26395f3ccde935bcf0607ceba9ed75adc436622a429472c1b9cdb36f319b2584f505cbcf228f06c336cc784412a4e805910b075ab2fdef125fc4b2ca6b77c9a9b3cc64c18c9babe8f27f984bd22f28161668006e35f8621846783586af40160cfef2eae539cecb3ba9df79e06ce530811d859b828dc12668d46f5985ab51849d83f761df5f1a2bd1e3ac9ea6515839203369e7948e82c5eff6e1038b6b4b2b09634dcbe3acd2ffaf74b05947154ca6a6569bac151eb9b9b0f8142aa33d2443eb85d78c2eb4063cc14e57e9aad8cce71bfbf9be295473087c670e938a5a677e4bda563359c5db7d8620101cc135cddf04b02c3078ba97315f7e9fd96faf1ca4f74623777cae17cfeeabdfaff9a97f6419f76b0e2c67dcf5ae2fc6bfb03166a854cfcc209477185f08262717700a9a1ff84209defc5a2a609cbbfc4fa6e98738b23a76041a4b24317ec741df6e3efc39c643dc10d88b8c06ac253bf676cc45a3f43b8f03f53d328c83f0795f4fc0bd114e09c64b9bfb1590eaa33268de83ff17b4ed32df17e7c0a5f68f57d0f962de235052afd103ab899b35267cf3255dbf76b830dbc7a16a177699dca22b26fcbdf738ff7863483fc026fd87a2f50c9ae34e3f1eefee1b86b825573ad82c7c5b8b922e6218c1871bd66af09079f8c9c7994fa45ec6f7977a66031bb3423a7df0c9df8134d4bfc8ddd777a53610870254756de154ff1b93af9a9c6a9c6395d3fc57a2e87c5abd19ecd3fc10cd7eed588739c9f322dfe7ea8d83755fd3e94d11fd299337c10cf5a84d35e9a490873e2cbad4d0c87063efc46ecf918831bb33320264c9375ab68f4dfb94b57eef0629b8a73e2107321c3c10e200842c828e921f83dd2eccd01b66e67e4dc21c85f4a4590f48777e308b43880b881ce3846cbf193a33b3a8a2bac846ff648e4c117660b1ea669d765e8de02629790131e377cc4f633f1b343311b197a185f7c661640da7f74afdcfb88b2a1d4f799860cb8b9b05250985fd6477c80ba030745fa03b0858bf71c16030a4592cf1650bc5c226e1f45c292f71be0e8a5d1fb19a704243433b68baf8578f6b07029e7a2c05fac4936f9482dfac5306e3cb86723e2fddfb148318c6223dac5862d888b95ed25a0f4250f9a777b267fa9f210673014cad365e69fa7893e3d3b3db82bf03261ff3bfd5e67fa8b910644920fddff2348731d16e81573d9498b602ea96f32948325290b2ddbf54a65cbbe4e7d56b5d224747324055ec95771c6241c2f2f7284a1e1e67980ffefb79fd9948d6ca3965177e8c71d78037ff1a1975e7dd8fd01ea034826f19a20cfffbfbb18976e18914d339890dffdd5bf95cc2716fec475d5b63273a0e99b466fb868dce3eefcf348c04014eb0adbd82d84cfbec266930b4b937f3547fc21f1f2e996d2f54823240cef46c836fa25bb6af127c5bb65c7a36def4eb5460325c30a38abbbdae9187163fd9c716f4e2c61f11805bbe2f98a4dac60318dec94e265e7a4c64a60439ed5abea4289e2ca1c59861ad6c2d372178198b84e0331e3daeb60eb11c2c58d7b7682e5c044833ac64cde25283badd438b36fd53630af262c1921ce20819b75a6ffaf8c849fe47d9857cc35109fffd021ada661e291eb4a4bce70f7cfa43c0352eebd674bfd3830b1781eee0d9a4110447e6e02db4d3fc464cd8e4ff95f6f212e65d77de8b37b92ea8f87f182becee63fc39071e37f58f4163e7995c998f60ff611d60c76f18673eff778c062478eab8e6a233df3e582ff717cddd5cc86c05d0d3476fe945ce37689b9e99a431bf4c18f898d2ebe2374798f8ce23248cc6fe33128cbfcf734effb99d32b09181f040f7d19de99f7d0ec7a32167c0acf632e2c343c02b2cff7cb1baefe242e7a54a14ae83a085d66bc666dccd0baa8e2e30befcfc3365bb55d267b6d07e1bd7a63eb1901be14292f33bec030713de17568d39449a34cc5d8c12d05bcd020f4e0d02f56fdc76efc2998f9e6e95cdf8a38bf79dc5502eb0ec2e81f033d69be3d4cacdcfa380df14eb6b502f46eef803b185f7ce619550ba07595a9a50fa00c41e803df702f00bf6e2e5f19db772a5e1140a260a512fd66eb37be88d943f9a14997c8f1d722bd4eef740b159a2d8bd32e043811760d26cf15a4cf83af15abe8b7b60b24c3fbfdf9223111995327621cf82ff726f99eb1a2fbfacff5287866b3bb01a3d14d31b831c93f4c4373fbf424e27913e13a0594375cb4f05fbb500f7fd81940ae491345abb7fbef120767ee7ed3e61b12929bf73c4aecfe6d3f5a7856043067c46490c32b6b00bbadfde8c9eb27e2f0c1da2fd4e9ef1a1d43384d0ae8413f19d8fb50e78a060ae9af781d6538597e5aaf1ba009fc1732020725bf5f7969c13379cc9f94fce93ee278c173331e4d36b096a00f77d9b4a14ade06d5085969df42d6dee8108612171b0a7c4dca70b17a9a898c87a2ae0a63c8dbac850dbff7e4cb6ae0c6334d6aff7e93aff7c13fb5f9fa0ce849dde171bad8fef92e37e22733b7210b1ec55c075f31c6d51e0ff40ddefd57f6af81df0a82d7ebef41b42de689bd985f7dc416730f47a2bf08cb0ad39ad412ad37913751661bc16997c24abe9fef08dbdcd2c9b1df4806078179796dbfad39ee8183557adc74f77fa23e7cfad914311ee2018a2c4718a2890d77d13c5d38d6efeb6b00eb6ff8d4d270fe63d7e7162a17405d7810ed02ca34f8647bb38762ed021d78175b7c3aebb7daf2cb2ff5ade1e6992f300a6b02baea54a967962c59f4be5f2fd7f5b6a31a61b7e8153a6b41d6b94c2d1f4eef6540dea4676f09c15590693a467e500f01977c480c28170f8f44ebb8bd055d2598429c9c1be09382fdcae6fcf387024e0f4113079c0bcb8999442fddf342abd6f4e8265ea46e74977771cfa6b88e691fbb376f6da122a3a53d2b536c9c9dbf628d078cd9e7e9a32d8ef67933b3c49cebcd2176b016f7ee9df489b7301d67c5949d29923f43da1e48fd89a02d8971d177f7c201486f6b659277fab6d8c81d27b2b5afb0906e70979ed329d53bf04009f7020f22a10b430f9c443f31c6fbfdf0177609f4ea37fcd82fde163fdfdf05f7e9b4c17e4183426cbfaa4cafd9df6f10a1fb3ff6870b79ef149c2179973b744a6db8a4f6bbe3e30ae47c135a1ed6b7fee3e4ab2d1d3f1babf10bfd82299f24fbefce10bc8c4246fd490bb0290948289bb64a40bfe46b29c79f3bf424f290a6944d652d6082ace8f8659eb69435119ddfa109e7df8a1efda3efa1bce0a31eff7d51befff5e6ee3bf18ecf4df7ff1f7c0bd1884156f4423e09e0f2e8e2b81aceb4ad989d5b5adf4b2c7f30cafa7bde3a8739c65b564eede53bdcff3f879ffd5dc41015bd2b26dd43c876b31ae36a2f7bad68fdb65fd86f751d571977111e46cecfc40203711308aa10bdbdfce391d08e5621d9a370d1ea22a17b05e8013dcf7a7b0f69edf6704f0bce177eafe150e6fdee00743766fbcbc8fed9ea329e7b8add71799c46b51579a8a09ddb5a7a5a075a08657d2c1fad5f2fbc0eb3c808276b6082080d820f337e08,0x1766d8156d56e47ddf82b337eb17fde3a204f129909b6a80a9924e857970f4a8e6ab5e1be539c73eabb70b34c16ae05012be9497ee6e83ad6be1eea28045fdd0e397ab88367f327733334a31f89ce3108f2ac9becdba97fd5b64bd8b5f368c0a374b1b17c5f62dfc2e7c65f2fd17d6596ce2f97cbe2e897d7c04d1fd7f91f392700d45200f23e7149cae7619f4ae9e5f80d6eb33a416318f23c1f3e7e7d40080d47bd20485f0bc51d7ea9ad6d46db6d164ebaec54a952b2bebebe9205aa9c57ffffc24285096a80f0f0fb81502e0bf42b08,1,0x5d75a1c2b81686d6bde178834d4ded24a83a2e3c9dc0b6ce6337f8edc0db92d7af8f5dc7e644abbe872e067e7a96fd1d74d1b700ba2fa4750cacaca55b20725f63edbbadbddd1e494775c08e10df3b75b7ae6152bb0952dffffec582c76e75b0ecc313ce05d771e18e5ada4b9be331c0848283995938a2ebb88e91be3c5221f18855010407a9cbd7b34fe9c078787c5bb6cd7d9be1f5c0811a86cf8b42aaa0bfd7f3e7cfa56c58ad4318960ed6f785db875d9db375aeb5aece1a7ba88c5da,0x39c6c37f1fdfbb30a7fe29f0395b1e156ff1e2b4d81adffe92b8b098bfe30b4be3be70c8927ff85a39977f85d7f19b5a5240981aedffba32b4451fb23da65a824a048f7c0ce98bd07242928f263aa2076d28ba4c054f97363e3fd592351fb5ed2df957eed6a47b69124e55523f2fe20716aedf8435e73f981bbf881be05f891850a840ad4bd3efef315ca060fc56dba958d5c7fe06ac062478db02774ab10f8b6064e9fb9bf3efe0dfbd2f22db04bfe4892f963c1773e60834689fd75f4bdce5a21735b47ff9add02af35770513fe1948fa8569f3060634ccf51185cf231f41bfdff848c48208f4793d30822ab3fcd81c3a88f06237a437e9d829dfb11e0db0448174be81e8ffc8c9fed76c1885922b04a3d8e7bfec7ffadb18156fdc6c3031d48f1a70718ada00b94d3122c77c97ab0b55e59103dcdfe671d2e6a89256e4b21be87d207c2f4e3736181716afeba9f340fe7f20c8d2b5d54d3c2ac95b53a6a40bfaa902936a732f5243d71f2a8ffb694ffc6fd606afefae6fd6dfa5fe8af9139eb4817ab9e76ab39f4a7d6ac6d947b76123de622a0d62cc66610368e9dfafdb6dfd46efab563852c79810afe99206c79b1edbef379578f37eebff4673a23f8b106817f232b960f9dfaa1e40bced651e6bf581006be795ff73ff5e61e47fff72e50a48567b83b9ee7e0f979fcc116dffaa77b6fe3b9a87c9814bb08fa8d82d8cb6f2b848f290e02c27f3c7a55e4a74a4aa0ed5d4cadfff85fea5fb6f07d9735fec3f5b6354df5bb9553ada12665dc84105b528534809c188a24150ff6d857f353dcf38f07504c1b18b5dcb277f8b8]
]
def traceAt (i : Nat) : List Nat := readTrace traceSymbols traceDistances ((lookupBlock traces i).getD 1)
def floorAt : Nat → Bool := floorTest target domain childrenAt traceAt
def symbols : Blocks Nat := [
[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffffff,0x5555555555555555,0xeeeeeeeeeeeeeeee,0xffccffccffccffcc,0xffff000000000000,0x33003300330033,0x1111111111111111,0xffffffff,0xf0f0f0f0f0f0f0f,0xffff0000ffff],
[0x3333333333333333,0xff00ff00ff00ff,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xffffffffaaaaaaaa,0x55555555,0xffffffffcccccccc,0x33333333,0x5555555500000000,0xccffccffccffccff,0x3300330033003300,0x3333333300000000,0xaaaaaaaaffffffff,0xccccccccffffffff,0xff88ff88ff88ff88,0xffffffff88888888],
[0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xffcc000000000000,0xf1f1f1f1f1f1f1f1,0xffcc0000ffcc0000,0xffccffcc00000000,0xffffaaaaaaaaaaaa,0x555555555555,0x111111111111,0xffffeeeeeeeeeeee,0xffffcccccccccccc,0xaaaaaaaa00000000,0xaa88aa88aa88aa88,0xe0e0e0e0e0e0e0e0,0x1133113311331133,0xeecceecceecceecc],
[0xeeee0000eeee0000,0xeeeeeeee00000000,0xf1f11111f1f11111,0xf0f00000f0f00000,0xffeeaaaaffeeaaaa,0xfffff0f0f0f0f0f0,0xffff111111111111,0xffff1111ffff1111,0xffff111100000000,0xffffffff11111111,0xffffcccc00000000,0xffffccccffffcccc,0xffccffccff00ff00,0xcccccccc00000000,0xffffffffeeeeeeee,0x1313131313131313],
[0xecececececececec,0xffffffffa0a0a0a0,0xffff0000a0a00000,0xa5a5a5a5a5a5a5a5,0x505050505050505,0xfafafafafafafafa,0xffffa0a0a0a0a0a0,0x5f5f5f5f5f5f,0xfafa0000fafa0000,0xfafafafa00000000,0xffff050505050505,0xffaaffaaffaaffaa,0xffffffffaa00aa00,0xaa00aa00aa00aa00,0xff00ff0000000000,0xffaa0000ffaa0000],
[0xffaaffaa00000000,0x1111333311113333,0xe0e0c0c0e0e0c0c0,0xeeeecccceeeecccc,0xffeeffccffeeffcc,0xbbbbbbbbbbbbbbbb,0xffaaff00ffaaff00,0xf1f1f3f3f1f1f3f3,0xffee0000ffee0000,0xffeeffcc00000000,0xbbbb3333bbbb3333,0x5050f0f05050f0f,0xfafaf0f0fafaf0f0,0xffffffffaaaa0000,0xffccffccaa880000,0xffff0000aaaa0000],
[0xffffaaaaffffaaaa,0xffffaaaa00000000,0x303030303030303,0xfcfcfcfcfcfcfcfc,0xffffaa88aa88aa88,0x557755775577,0xffff0000cccc0000,0xffeeffccaaaa0000,0xf3f3f3f3f3f3f3f3,0xaeae0c0caeae0c0c,0xaeaeaeaeaeaeaeae,0xc0c0c0c0c0c0c0c,0x333333333333,0xffff333333333333,0xffff0c0c0c0c0c0c,0xff000000ff000000],
[0xffccccccffcccccc,0xffaaff00aaaa0000,0xffccffcccccccccc,0x3333333333003300,0xffffffffff00ff00,0xffff0000ff000000,0xaaaa0f0fafaf0f0f,0xf0f0f0f0f0f,0xffffff00ff00ff00,0xffff0f0f0f0f0f0f,0xafaf0f0fafaf0f0f,0xafafafafafafafaf,0x1111111133333333,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0xffffaaaaaaaa0000],
[0xf0f55555f5f,0xfffff0f0aaaaa0a0,0xfffff0f0fffff0f0,0x1515151515151515,0xeaeaeaeaeaeaeaea,0xffc0ffc0ffc0ffc0,0xffffffffc0c0c0c0,0x3f3f3f3f3f3f3f3f,0xc0c0c0c0c0c0c0c0,0xa8a8a8a8a8a8a8a8,0xfcfc0000fcfc0000,0xeeaaeeaaeeaaeeaa,0xffffffffcc00cc00,0xcc00cc00cc00cc00,0xaaaa8888aaaa8888,0x303333303033333],
[0xfcfcccccfcfccccc,0xaa880000aa880000,0xffeeaaaaaaaaaaaa,0x11555555555555,0xf0f0f1f1f1f1f1f1,0x33557755775577,0xffccaa88aa88aa88,0x554455445544,0xffff5555ffff5555,0x2222222222222222,0x3333000033330000,0xffaaaaaaffaaaaaa,0x1111555511115555,0xeeeeaaaaeeeeaaaa,0xffccff00ffccff00,0xffffffffcccc0000],
[0xcccc0000cccc0000,0xf0f0c0c0f0f0c0c0,0x1111111155555555,0xeeeeeeeeaaaaaaaa,0xaaaaaaaa88888888,0x555511115555,0xffffaaaaeeeeaaaa,0xfaaafaaafaaafaaa,0x333033303330333,0xfcccfcccfcccfccc,0xfffffffff000f000,0xffff0000f0000000,0xfffff000f000f000,0xf000f000f000f000,0xaaa0aaa0aaa0aaa0,0xfff0fff000000000],
[0xfff0fff0fff0fff0,0x505555505055555,0xfafaaaaafafaaaaa,0xffff0000f0f00000,0xaaaaa0a0aaaaa0a0,0x50555555555,0xfffffafaaaaaaaaa,0xfffff0f000000000,0x505050555555555,0xfafafafaaaaaaaaa,0xf0f0f0f000000000,0xfffffffff0f0f0f0,0xaaaaaaaaa0a0a0a0,0xffffaaaafafaaaaa,0x555505055555,0xffcccccc00000000],
[0xaaaaaa00aaaaaa00,0xffffff0000000000,0xffffff00ffffff00,0xffaaffaaaaaaaaaa,0xaaaaaaaaaa00aa00,0xfffffafafafafafa,0x50505050505,0xffffffaaffaaffaa,0xffffafafafafafaf,0xccccdddddddddddd,0x505050505050,0xff00ff55ff55ff55,0xaaaaafafafafafaf,0xf0f05050f0f05050]
]
def headers : Blocks Nat := [
[0x5040902080706717,0x5040a09020807727,0x5040a02000c0b717,0x5040902000c06717,0x40a0902000c0d717,0x5040a0902000c727,0x5040a0908000e727,0x5040a0208000b727,0x5040902080006727,0x50a090208000f727,0x40a090208000d727,0x5040a09020800737,0x50409020807628,0x504090200070c718,0x504090800070e718,0x5040902080007728],
[0x50402000c0b618,0x5040902000c0f718,0x5040902000c0d718,0x5040902000c628,0x5040908000e0f718,0x5040908000e628,0x5040208000b628,0x5090208000f628,0x504090208000f728,0x4090208000d628,0x504090208000d728,0x50409020800638,0x5040a0302080710818,0x504030208010706818,0x5040a0302080107828,0x5040a0208001011818],
[0x5040a0302080010828,0x5040a0201000c11818,0x504030201000c06818,0x40a030201000c0d818,0x5040a030201000c828,0x5040a030801000e828,0x5040a0208010011828,0x504030208010006828,0x50a03020801000f828,0x40a03020801000d828,0x5040a0302080100838,0x5040302080710719,0x5040302080107729,0x504030208000710819,0x50403020100070c819,0x50403080100070e819],
[0x504030208010007829,0x5040208001011719,0x5040302080010729,0x5040201000c11719,0x504030201000c0f819,0x504030201000c0d819,0x504030201000c729,0x504030801000e0f819,0x504030801000e729,0x5040208010011729,0x503020801000f729,0x50403020801000f829,0x403020801000d729,0x50403020801000d829,0x5040302080100739,0x50a0902010012727],
[0x50a0902011307727,0x50a020013100b717,0x50a0902001310727,0x50a090100130e727,0x50a020100130b727,0x5090201001306727,0xa09020100130d727,0x50a0902010013737,0x5040902001210718,0x504090100120e718,0x5040902010012728,0x5040902011307728,0x504020013100b718,0x50409020013100d818,0x5040902001310728,0x504090100130e728],
[0x504020100130b728,0x509020100130f728,0x409020100130d728,0x50409020100130d828,0x5040902010013738,0x50a0302010012728,0x50a0302011307728,0x50a0902001310717,0x50a030201001310818,0x50a0200131011718,0x50a030200131011818,0x50a0302001310728,0x50a020100131011818,0x50a03020100131011918,0x50a030201001310828,0x50a03020100130e818],
[0x50a030100130e728,0x50a03020100130e828,0x50a0201001311728,0x50a030201001311828,0x5030201001306728,0xa03020100130d728,0x50a0302010013738,0x504030201001210819,0x504030100120e719,0x50403020100120e819,0x5040302010012729,0x5040302011307729,0x5040902001310718,0x504030201001310819,0x5040200131011719,0x504030200131011819],
[0x5040302001310729,0x504020100131011819,0x50403020100131011919,0x5040302010013100d919,0x504030201001310829,0x50403020100130e819,0x504030100130e729,0x50403020100130e0d919,0x50403020100130e829,0x5040201001311729,0x504030201001311829,0x503020100130f729,0x403020100130d729,0x50403020100130d829,0x5040302010013739,0x14050403020107729],
[0x140504030100070e819,0x1405040302010007829,0x14050402001011719,0x14050403020010729,0x1405040301000e0f819,0x5040301000e15719,0x1405040301000e729,0x14050402010011729,0x1405030201000f729,0x140504030201000f829,0x1404030201000d729,0x5040302010015729,0x14050403020100739,0x5040a09020107728,0x5040a0902000c717,0x5040a0902000710818],
[0x5040a090100070e818,0x504090201000706818,0x5040a0902010007828,0x5040a0200100b718,0x5040902001006718,0x5040a09020010728,0x5040a0901000e728,0x5040a0201000b728,0x5040902010006728,0x50a090201000f728,0x40a090201000d728,0x5040a09020100738,0x50409020107629,0x5040902000c618,0x5040902000710719,0x504090100070e719],
[0x5040902010007729,0x5040200100b619,0x504090200100f719,0x504090200100d719,0x50409020010629,0x5040901000e0f719,0x5040901000e629,0x5040201000b629,0x5090201000f629,0x504090201000f729,0x4090201000d629,0x504090201000d729,0x50409020100639,0x16040a03020107728,0x1604030201000706818,0x16040a0302010007828],
[0x16040a02001011718,0x16040a03020010728,0x16040a0301000e728,0x16040a02010011728,0x16040302010006728,0x160a030201000f728,0x40a0302010017728,0x16040a03020100738,0x16050403020107729,0x160504030100070e819,0x1605040302010007829,0x16050402001011719,0x16050403020010729,0x1605040301000e0f819,0x1605040301000e729,0x16050402010011729],
[0x1605030201000f729,0x160504030201000f829,0x1604030201000d729,0x5040302010017729,0x16050403020100739,0x5040a03020107729,0x5040a030201000c818,0x5040a030201000710919,0x5040a030100070e819,0x5040a03020100070e919,0x504030201000706819,0x5040a0302010007829,0x5040a09020010718,0x5040a0302010010819,0x5040a02001011719,0x5040a0302001011819],
[0x5040a03020010729,0x5040a0201001011819,0x5040a030201001011919,0x504030201001006819,0x5040a03020100100d919,0x5040a0302010010829,0x5040a030201000e819,0x5040a0301000e729,0x504030201000e06819,0x5040a030201000e0d919,0x5040a030201000e829,0x5040a02010011729,0x5040a0302010011829,0x5040302010006729,0x50a030201000f729,0x40a030201000d729],
[0x5040a030201000d829,0x5040a03020100739,0x5040302010718729,0x5040302010762a,0x50403020100180e819,0x5040302010018729,0x50403010007180e819,0x5040302010007180e919,0x504030201000718829,0x504030201000c719,0x50403020100071081a,0x504030100070e71a,0x50403020100070e81a,0x504030201000772a,0x50402190010619,0x5040200101a629],
[0x5040200101b11719,0x504030200101b729,0x50409020010619,0x504030201001071a,0x5040200101161a,0x504030200101171a,0x5040302001062a,0x5040201001a629,0x504030201001b729,0x504020100101171a,0x50403020100101181a,0x50403020100100f81a,0x50403020100100d81a,0x504030201001072a,0x504030201000e71a,0x5040301000e0f71a],
[0x5040301000e62a,0x504030201000e0f81a,0x5040302011c000e819,0x5040302011c000e0d919,0x504030201000e0d81a,0x504030201000e72a,0x50402190100629,0x5040201001162a,0x504030201001172a,0x5030201000f62a,0x504030201000f72a,0x40302011c000d729,0x403021d01000d729,0x4030201000d62a,0x5040302011c00729,0x5040302011c000d829],
[0x50403021d0100729,0x50403021d01000d829,0x504030201000d72a,0x5040302010063a,0x5041e020800628,0x5041e020100629,0x1f050403020100729,0x5040302080020729,0x504030201002072a,0x504090200210c718,0x504090800210e718,0x5040902080021728,0x50403020100210c819,0x50403080100210e819,0x504030208010021829,0x509220200130c716],
[0x5092202080013726,0x50924230013616,0x509240200130c717,0x5092402080013727,0x5040925230013716,0x50409250200130c817,0x504092502080013827,0x5260a0902130c716,0x50a0902081327716,0x5260a09020813726,0x50a0902001328716,0x5290a09020013726,0x50a09230013616,0x50a090200130c717,0x50a0902080013727,0x50409230013617],
[0x504090200130c718,0x5040902080013728,0x50a09030200130c817,0x50a090302080013827,0x50409030200130c818,0x504090302080013828,0x5260a030201130c817,0x50a030208011327817,0x5260a0302080113827,0x52a0a0302080013827,0x50a030201001328817,0x5290a0302010013827,0x50a0323010013717,0x50a03020100130c818,0x50a030208010013828,0x5040323010013718],
[0x50403020100130c819,0x504030208010013829,0x5040902002b0c718,0x504090208002b728,0x504090302002b0c818,0x50409030208002b828,0x504030201002b0c819,0x50403020801002b829,0x5040a0902082c727,0x5040902082c628,0x5040902002c0c718,0x504090208002c728,0x5040a092d000c717,0x5040a09082d00727,0x504092d000c618,0x50409082d00628],
[0x5040902002e618,0x50409022f00628,0x50a09233000616,0x50a090230000c717,0x50a0902083000727,0x50409233000617,0x504090230000c718,0x5040902083000728,0x504090231000c718,0x5040902083100728,0x50409320200617,0x504090233000c718,0x504093308000e718,0x5040902330800728,0x50434092300616,0x504340902000c717],
[0x5043409020800727,0x504092202000c717,0x5040922020800727,0x50409242202000c817,0x504092422020800827,0x5040a092402000c817,0x5040a0924020800827,0x50409242300617,0x504092402000c718,0x50409240208000e818,0x5040924020800728,0x50409252300617,0x504092502000c718,0x5040925020800728,0x52604092300616,0x526040902000c717],
[0x5040902080027717,0x5260409020800727,0x526040a0902000c817,0x5040a0902080027817,0x526040a09020800827,0x5040a09020028717,0x529040a090200727,0x535040a09000c717,0x535040a090800727,0x5040a092300617,0x5040a0923000c717,0x53604090200617,0x536040a090200717,0x5370a0902000c717,0x5040a0902000c718,0x5040a09230800717],
[0x5040a090208000c818,0x5040a090208000e818,0x5040a09020800728,0x504092300518,0x5040923000c618,0x538040902000c717,0x537040902000c718,0x3905040902000c718,0x5040902000c619,0x50409230800618,0x504090208000c719,0x504090208000e719,0x50409020800629,0x50a0902300010717,0x50a0902300100727,0x5040902300010718],
[0x5040902300100728,0x5040a0902080010818,0x5040a090201000c818,0x5040a0902080100828,0x5040902080010719,0x504090201000c719,0x5040902080100729,0x5042503020800728,0x5360409030200717,0x536040a09030200817,0x5040a090302000c818,0x5040a0903020800828,0x504090302000c719,0x5040903020800729,0x53a0403020800728,0x53b0403020800729],
[0x5043c020800628,0x5040302083d00729,0x5040a032d0100728,0x504032d0100629,0x50403302d0100728,0x50403312d0100728,0x5040a032d01000c818,0x5040a03082d0100828,0x504032d01000c719,0x50403082d0100729,0x50a030230010010818,0x50a03023001000e818,0x50a0302300100728,0x504030230010010819,0x50403023001000e819,0x5040302300100729],
[0x50a0323300100717,0x50a03023001000c818,0x50a030208300100828,0x5040323300100718,0x50403023001000c819,0x504030208300100829,0x5040302310100729,0x50403023101000c819,0x504030208310100829,0x3e050403020100729,0x5040332020100718,0x50403023301000c819,0x50403330801000e819,0x504030233080100829,0x5260403230100717,0x52604030201000c818],
[0x504030208010027818,0x526040302080100828,0x526040a030201000c918,0x5040a030208010027918,0x526040a0302080100928,0x52a040a03020800828,0x5040a0302010028818,0x529040a03020100828,0x535040a0301000c818,0x535040a03080100828,0x5040a030208010010919,0x5040a03230100718,0x5040a032301000c818,0x5360403020100718,0x536040a03020100818,0x5370a030201000c818],
[0x5040a030201000c819,0x5040a0323080100818,0x5040a03020801000c919,0x5040a03020801000e919,0x5040a0302080100829,0x50403020801001081a,0x50403230100619,0x504032301000c719,0x53804030201000c818,0x53704030201000c819,0x390504030201000c819,0x504030201000c71a,0x5040323080100719,0x50403020801000c81a,0x50403020801000e81a,0x504030208010072a],
[0x5040902003f618,0x50409024000628,0x504030201003f719,0x5040302400100729,0x41050409020010718,0x4105040901000e718,0x41050409020100728,0x526420301000e717,0x5420302010027717,0x5264203020100727,0x5420301000e618,0x54203020100628,0x504420301000e718,0x5044203020100728,0x4105040302010010819,0x4105040301000e719],
[0x41050403020100729,0x50403010043618,0x5040301002144719,0x5040345010021729,0x5040902002110719,0x504090100210e719,0x5040902010021729,0x504090302002110819,0x50409030100210e819,0x504090302010021829,0x546040301000e718,0x5040302010047718,0x5460403020100728,0x5040a030100210e819,0x5040a0302010021829,0x50403020100211081a],
[0x504030100210e71a,0x504030201002172a,0x50a030201001344818,0x50a034502010013828,0x504030201001344819,0x504034502010013829,0x1405040302010044819,0x1405040345020100829,0x50a0333010044718,0x50a0345330100728,0x5040333010044719,0x5040345330100729,0x50a0348020100728,0x5040348020100729,0x5040349020100729,0x526040302010044818],
[0x504034502010027818,0x526040345020100828,0x54a0403020100718,0x5040a0302010044819,0x5040a0345020100829,0x504030201004471a,0x504034502010072a,0x5044b022f00628,0x50403022f002e719,0x50403022f00629,0x50403022f0010719,0x504030201002e719,0x50403022f0100729,0x4c050403020100729,0x5044b0201004d729,0x5040902004d10719],
[0x504090201004d729,0x504030201004d1081a,0x504030201004d72a,0x50a4b030201001310918,0x50a4b0302010013828,0x5044b030201001310919,0x5044b0302010013829,0x5044b030201002b10919,0x5044b030201002b829,0x5044b4e020100729,0x50a4f03020100728,0x5044f03020100729,0x504500302010010819,0x5045003020100729,0x5044b0302010027818,0x526044b03020100828],
[0x535040a4b030100828,0x5040a4b0302010010919,0x5040a4b030201000e919,0x5040a4b03020100829,0x5044b030201001081a,0x5044b030201000e81a,0x5044b0302010072a,0x50403520051618,0x50403535200628,0x5040a54020051717,0x5040a54025300727,0x50454020051618,0x50454025300628,0x5040a0302530051818,0x5040a03025300728,0x5040302535500718],
[0x5040302530051719,0x50403025300629,0x504560253000e718,0x50456025300628,0x55458570013616,0x5545802001351717,0x5545802530013727,0x5045459570013716,0x504545902001351817,0x504545902530013827,0x526545713515,0x50a54570013616,0x50a5402001351717,0x50a5402530013727,0x50454570013617,0x5045402001351718],
[0x5045402530013728,0x50a540302001351817,0x50a540302530013827,0x504540302001351818,0x504540302530013828,0x50a0302535a00717,0x50a0357530013717,0x50a030253001351818,0x50a03025300130e818,0x50a0302530013728,0x5040302535a00718,0x5040357530013718,0x504030253001351819,0x50403025300130e819,0x5040302530013729,0x5040a09020051717],
[0x5040a09025300727,0x50409020051618,0x50409025300628,0x5040a0302530010818,0x5040a0302010051818,0x5040a0302530100828,0x5040302530010719,0x5040302010051719,0x5040302530100729,0x50924570013616,0x5092402001351717,0x5092402530013727,0x5040925570013716,0x504092502001351817,0x504092502530013827,0x50a09570013616],
[0x50a0902001351717,0x50a0902530013727,0x50409570013617,0x5040902001351718,0x5040902530013728,0x50a090302001351817,0x50a090302530013827,0x504090302001351818,0x504090302530013828,0x50a5402001310717,0x50a5402010013727,0x5045402001310718,0x5045402010013728,0x50a030253001310818,0x50a0357010013717,0x50a030201001351818],
[0x50a030253010013828,0x504030253001310819,0x5040357010013718,0x504030201001351819,0x504030253010013829,0x50a03020100135b818,0x50a035c02010013828,0x50403020100135b819,0x504035c02010013829,0x50456020100629,0x50a560201001310818,0x50a56020100130e818,0x50a5602010013728,0x504560201001310819,0x50456020100130e819,0x5045602010013729],
[0x50a56030201001310918,0x50a560302010013828,0x50456030201001310919,0x504560302010013829,0x5d050409020010718,0x5d050409020100728,0x5d040a03020100728,0x5d05040302010010819,0x5d050403020100729,0x5d05092402001310817,0x5d05092402010013827,0x504095e02001310817,0x504095e02010013827,0x5d0a0902001310717,0x5d0a0902010013727,0x5d050a0902001310817],
[0x5d050a0902010013827,0x5d055f0902001310817,0x5d055f0902010013827,0x5d05040902001310818,0x5d05040902010013828,0x5d0a090302001310817,0x5d0a090302010013827,0x5d0504090302001310918,0x5d0504090302010013928,0x5d0a030201001310818,0x5d0a03020100130e818,0x5d0a0302010013728,0x5d050a030201001310918,0x5d050a03020100130e918,0x5d050a0302010013828,0x5d055f030201001310918],
[0x5d055f03020100130e918,0x5d055f0302010013828,0x5d0504030201001310919,0x5d050403020100130e919,0x5d05040302010013829,0x140560030201130e818,0x14056003020113728,0x56103020100130e818,0x5610302010013728,0x56003020100130e819,0x5600302010013729,0x14050a0902001310817,0x14050a0902010013827,0x1405040902001310818,0x1405040902010013828,0x14050a030201001310918],
[0x14050a03020100130e918,0x14050a0302010013828,0x14055f03020100130e918,0x14055f0302010013828,0x140504030201001310919,0x14050403020100130e919,0x1405040302010013829,0x5092402001362717,0x5092463020013727,0x504092502001362817,0x504092563020013827,0x50a0902001362717,0x50a0963020013727,0x5040902001362718,0x5040963020013728,0x50a030201001362818],
[0x50a036302010013828,0x504030201001362819,0x504036302010013829,0x56409021310616,0x5640902011365716,0x56409020113626,0x50a0902132c10717,0x50a090201132c727,0x5040902132c10718,0x504090201132c728,0x160a0902001310717,0x160a0902010013727,0x16050a0902001310817,0x16050a0902010013827,0x5660902001310717,0x5660902010013727],
[0x1605040902001310818,0x1605040902010013828,0x5092202001310717,0x5092202010013727,0x5092402001310718,0x50924020100130e818,0x5092402010013728,0x504092402001310818,0x504092402010013828,0x504670902001310817,0x504670902010013827,0x5040925025a0013817,0x504092502550013817,0x504092568020013817,0x504092502001310818,0x50409250201001310918],
[0x5040925026900716,0x5040925026a13716,0x50409250200136b817,0x5040925020100130e918,0x504092502010013828,0x52a2609021327716,0x5260902136c616,0x52a26090213626,0x53529091327615,0x53526091328615,0x53529260913625,0x5290a09021327716,0x5260a09021328716,0x529260a090213726,0x53526091310616,0x5352609011327716],
[0x53526090113626,0x5260a09021310717,0x5260a0902011327817,0x5260a09020113727,0x52a0902001327716,0x526090200136c716,0x52a2609020013726,0x5260a0902001310817,0x50a090201001327817,0x5260a0902010013827,0x50a090200136c717,0x52a0a09020013727,0x5350a09001310717,0x5350a09010013727,0x50a09025a0013717,0x50a0902550013717],
[0x50a0968020013717,0x50a09020013101a817,0x56d0a09020013717,0xa09020013101b717,0x50a0902001310718,0x50a090201001310818,0x50a09026900616,0x50a09026a13616,0x56e09020013616,0x50a090200136b717,0x50a09020100130e818,0x50a0902010013728,0x504090200136c717,0x52a0409020013727,0x5040a0902001310818,0x5040a0902010013828],
[0x50409025a0013718,0x5040902550013718,0x5040968020013718,0x50409020013101a818,0x50409020013101b818,0x5040902001310719,0x504090201001310819,0x50409026900617,0x50409026a13617,0x504090200136b718,0x50409020100130e819,0x5040902010013729,0x504096f02001310818,0x504096f02010013828,0x504094e02001310818,0x504094e02010013828],
[0x5240302010013728,0x50425030201001310918,0x5042503020100130e918,0x504250302010013828,0x50a0903025a0013817,0x50a090302550013817,0x50a090302001310818,0x50a09030201001310918,0x50a0903020100130e918,0x50a090302010013828,0x5040a090302001310918,0x5040a090302010013928,0x5040903025a0013818,0x504090302550013818,0x504090302001310819,0x50409030201001310919],
[0x5040903020100130e919,0x504090302010013829,0x160a030201001310818,0x160a03020100130e818,0x160a0302010013728,0x16050a030201001310918,0x16050a03020100130e918,0x16050a0302010013828,0x566030201001310818,0x56603020100130e818,0x5660302010013728,0x16056603020100130e918,0x1605660302010013828,0x160504030201001310919,0x16050403020100130e919,0x1605040302010013829],
[0x504700302001310818,0x504700302010013828,0x504036f0201001310919,0x504036f02010013829,0x5047103020100728,0x504720302001310818,0x504720302010013828,0x504034e0201001310919,0x504034e02010013829,0xa030201001373717,0x740a030201001310818,0x740a03020100130e818,0x740a0302010013728,0x50a030201001373817,0x74050a030201001310918,0x74050a03020100130e918],
[0x74050a0302010013828,0x5750302010013728,0x504030201001373818,0x740504030201001310919,0x74050403020100130e919,0x7405040302010013829,0x55f0a03020100728,0x52a260302011327817,0x526030201136c717,0x52a2603020113727,0x5352903011327716,0x5352603011328716,0x5352926030113726,0x5290a0302011327817,0x5260a0302011328817,0x529260a03020113827],
[0x5352603011310717,0x5352603011327717,0x53526030176616,0x5352603011377717,0x53526030113627,0x535260301130e717,0x535260302011327817,0x5260302011377717,0x5352603020113727,0x5782603020113727,0x5260a0302011310818,0x5260a030201130e818,0x5260a0302011327818,0x5260a03020113728,0x52a030201001327817,0x52603020100136c817],
[0x52a260302010013827,0x5260a030201001310918,0x5260a03020100130e918,0x50a030201001327818,0x5260a0302010013828,0x50a03020100136c818,0x52a0a0302010013828,0x5350a0301001310818,0x5350a03010076717,0x5357903010013717,0x5350a0301001377818,0x5350a03010013728,0x5350a030100130e818,0x50a0302010076717,0x50a030201001377818,0x5350a0302010013828],
[0x5780a030201001310918,0x5780a0302010013828,0x50a0302015a0013818,0x50a030201550013818,0x50a036802010013818,0xa020100131b1a717,0x50a02010013101a818,0x50a0302010013101a918,0x56d0a0302010013818,0xa0302010013101b818,0x50a030201001310819,0x50a0302017a0013818,0x50a0302017b0013818,0x50a0302016900717,0x50a0302016a13717,0x56e0302010013717],
[0x50a03020100136b818,0x5790a0302010013818,0x50a03020100130e819,0x50a0302010013729,0x50403020100136c818,0x52a040302010013828,0x5040a030201001310919,0x5040a03020100130e919,0x5040a0302010013829,0x5040302015a0013819,0x504030201550013819,0x504036802010013819,0x504020100131b1a818,0x50402010013101a819,0x5040302010013101a919,0x5040302010013101b919],
[0x50403020100131081a,0x5040302017a0013819,0x5040302017b0013819,0x5040302016900718,0x5040302016a13718,0x50403020100136b819,0x50403020100130e81a,0x504030201001372a,0x14615f03020100727,0x1405605f030201000e918,0x1405605f03020100828,0x14610403020100728,0x14056104030201000e918,0x1405610403020100828,0x14052604030201000e918,0x1405040302010027818],
[0x1405260403020100828,0x14056004030201000e919,0x1405600403020100829,0x5266104030201000e918,0x561040302010027818,0x526610403020100828,0x56104030201000e819,0x5610403020100729,0x56004030201000e81a,0x560040302010072a,0x5040902007c618,0x50409027d00628,0x504030201007c719,0x50403027d0100729,0x504037e0100629,0x1404090201002b728],
[0x145f030201002b728,0x1404030201002b729,0x1405040902012b728,0x1405040302012b729,0x57f5f09020010716,0x57f5f09020100726,0x55f0902002b10717,0x55f090201002b727,0x1405040902002b10818,0x140504090201002b828,0x57f5f0302010010817,0x57f5f03020100727,0x55f030201002b10818,0x55f030201002b728,0x140504030201002b10919,0x140504030201002b829],
[0x5040902002b10719,0x504090201002b729,0x504090302002b10819,0x50409030201002b829,0x160504030201002b829,0x74040a030201002b828,0x504030201002b73818,0x740504030201002b10919,0x740504030201002b829,0x5040302012b27718,0x526040302012b27818,0x526040302012b728,0x5040a030201002b0e919,0x5040a030201002b829,0x504030201002b1081a,0x504030201002b0e81a],
[0x504030201002b72a,0x1405040a09020010818,0x1405040a09020100828,0x55f09020010618,0x55f09020100628,0x5045f09020010718,0x5045f09020100728,0x14050409020010719,0x140504090201000e819,0x14050409020100729,0x5040302010080718,0x5810403020100728,0x1405820403020100829,0x1405040a0302010010919,0x1405040a030201000e919,0x1405040a03020100829],
[0x55f0302010010719,0x55f030201000e719,0x55f03020100629,0x5045f0302010010819,0x5045f030201000e819,0x5045f03020100729,0x1405265f030201000e918,0x14055f0302010027818,0x1405265f03020100828,0x14055f030201000e819,0x14055f03020100729,0x1405045f030201000e919,0x1405045f03020100829,0x140504030201001081a,0x140504030201000e81a,0x1405040302010072a],
[0x5040302010083719,0x5040302840100729,0x50485020010619,0x50485020100629,0x86050403020100729,0x504030201008771a,0x504030288001071a,0x504030201880072a,0x5040302010089729,0x5040924020062718,0x5040924630200728,0x5040925020062718,0x5040925630200728,0x5260409020062717,0x5040963020027717,0x5260409630200727],
[0x5040a09020062718,0x5040a09630200728,0x50409020062619,0x50409630200629,0x504038a020100729,0x526040302010062818,0x504036302010027818,0x526040363020100828,0x5040a0302010062819,0x5040a0363020100829,0x504030201006271a,0x504036302010072a,0x50403028b0100729,0x8c050403020100729,0x5040302018d0072a,0x5640409020010717],
[0x5040902010065717,0x564040902010065817,0x5640409020100727,0x564040a09020010817,0x5040a0902010065817,0x564040a09020100827,0x5260409022c10717,0x5040902012c27717,0x526040902012c27817,0x526040902012c727,0x526040a09022c10817,0x5040a0902012c27817,0x526040a0902012c827,0x5040a0902002c6c817,0x52a040a0902002c827,0x5040a0902002c10818],
[0x5040a090201002c828,0x5040902002c10719,0x504090201002c729,0x5040902008e10718,0x504090201008e728,0x53a0409020010718,0x53a0409020100728,0x53b0409020010719,0x53b0409020100729,0x16040a09020010718,0x16040a09020100728,0x1605040a09020010818,0x1605040a09020100828,0x5046609020010718,0x5046609020100728,0x16050409020010719],
[0x16050409020100729,0x5040902008f618,0x50409900200628,0x5040902330010719,0x504093301000e719,0x5040902330100729,0x504092402009110818,0x504092402010091828,0x5043409020010718,0x5043409020100728,0x5040922020010718,0x5040922020100728,0x504920924020010817,0x504092402010093817,0x504920924020100827,0x504092422020010818],
[0x504092422020100828,0x526040924020010817,0x504092402010027817,0x526040924020100827,0x5040a0924020010818,0x5040a0924020100828,0x5040924020010719,0x50409240201000e819,0x5040924020100729,0x5040925025500718,0x5040925680200718,0x5040925020010719,0x504092502010010819,0x5040925026a00717,0x504092502006b718,0x50409250201000e819],
[0x5040925020100729,0x52926040902000e817,0x5290409020027717,0x52604099400616,0x5260409020028717,0x5292604090200727,0x5040902001095707,0x504099602001095807,0x5040996020010717,0x50409960201000e817,0x5040902010095717,0x504099602010095817,0x5040996020100727,0x526040902001095807,0x526040996020010817,0x526040902010095817],
[0x504099602010027817,0x526040996020100827,0x5260409020010718,0x52604090201000e818,0x5040902010097717,0x5040902010027718,0x526040902010027818,0x5260409020100728,0x52a9809020027716,0x52a0409020027717,0x52a260409020027817,0x526040902006c717,0x52a2604090200727,0x5352904090027716,0x5352604090028716,0x5352926040900726],
[0x529040a09020027817,0x526040a09020028817,0x52926040a090200827,0x5350409001095706,0x5350409960010716,0x5350409010095716,0x5350409960100726,0x5352604090010717,0x5350409010097716,0x5350409010027717,0x535260409010027817,0x5352604090100727,0x5040a0902001095807,0x5040a0996020010817,0x5040a0902010095817,0x5040a0996020100827],
[0x5265f0a09020010817,0x55f0a0902010027817,0x5265f0a09020100827,0x526040a09020010818,0x5040a0902010097817,0x5980a0902010027817,0x5040a0902010027818,0x526040a0902010027918,0x526040a09020100828,0x52a040902000e718,0x5040902006c618,0x52a04090200628,0x5350409006c617,0x5352a040900627,0x5040a0902006c718,0x52a040a090200728],
[0x535040a090010718,0x535040a090100728,0x5040a0902001099818,0x5040a09025500718,0x5040a09680200718,0x5040a090200101a818,0x56d040a090200718,0x40a090200101b718,0x5040a09020010719,0x5040a0902010010819,0x5040a09026a00717,0x56e04090200617,0x5040a0902006b718,0x5040a090201000e819,0x5040a09020100729,0x5040902001099719],
[0x50409025500619,0x50409680200619,0x504090200101a719,0x504090200109a719,0x504090200101b719,0x5040902001061a,0x504090201001071a,0x50409026a00618,0x5040902006b619,0x504090201000e71a,0x5040902010062a,0x504030201002c729,0x504090302330010819,0x50409033301000e819,0x504090302330100829,0x504099b020010718],
[0x504099b020100728,0x5040a096f020010818,0x5040a096f020100828,0x504096f020010719,0x504096f020100729,0x504094e025500718,0x504094e020010719,0x504094e020100729,0x5042403020100729,0x504250302010010819,0x50425030201000e819,0x5042503020100729,0x50496030201000e817,0x5040302010095717,0x5049603020100727,0x526040903020010818],
[0x5260409030201000e918,0x5040302010097717,0x504090302010027818,0x52604090302010027918,0x526040903020100828,0x535260409030010817,0x5350403010097716,0x535040903010027817,0x535260409030100827,0x526040a0903020010918,0x5040a0302010097817,0x5040a090302010027918,0x526040a0903020100928,0x5040a090302006c818,0x52a040a09030200828,0x535040a09030010818],
[0x535040a09030100828,0x5040a0903025500818,0x56d040a09030200818,0x5040a0903020010819,0x5040a090302010010919,0x5040a09030201000e919,0x5040a0903020100829,0x5040903025500719,0x504090302001071a,0x50409030201001081a,0x50409030201000e81a,0x504090302010072a,0x5040a030201009c818,0x5040a03029d0100828,0x504030201009c719,0x50403029d0100729],
[0x5040a9e020100728,0x5049e020100629,0x9f040a03020100728,0x9f050403020100729,0x5040a030201a000829,0x504030201a00072a,0x504030201008e10819,0x504030201008e729,0x50403a10100629,0x53a040302010010819,0x53a04030201000e819,0x53a0403020100729,0x53b04030201001081a,0x53b04030201000e81a,0x53b040302010072a,0x50403020100a2719],
[0x5040302a30100729,0x5040a3c020100728,0x5043c020100629,0x16050403023d00729,0x5047203023d00728,0x504034e02013d00829,0x52a0403023d00728,0x5040a0302013d00829,0x5040302013d0072a,0x50403020100a4729,0x16050403020100a4829,0x16350403010027717,0x1635260403010027817,0x16352604030100727,0x16040a0302010027818,0x1626040a0302010027918],
[0x1626040a03020100828,0x1635040a030100728,0x16040a0302010010819,0x16040a030201000e819,0x16040a03020100729,0x16052604030201000e918,0x1605040302010027818,0x160526040302010027918,0x1605260403020100828,0x1605040a0302010027918,0x160526040a03020100928,0x1605040a0302010010919,0x1605040a030201000e919,0x1605040a03020100829,0x5046603020100a5818,0x5a6046603020100828],
[0x504660302010010819,0x50466030201000e819,0x5046603020100729,0x1605a604030201000e918,0x16050403020100a5818,0x1605a60403020100828,0x16040a03020100728,0x16050466030201000e919,0x1605046603020100829,0x160504030201001081a,0x160504030201000e81a,0x1605040302010072a,0x50403a7020100729,0x5040a030200a8718,0x5040a03a90200728,0x504030200a8619],
[0x50403a90200629,0xaa040a03020100728,0x504ab03020100728,0xaa050403020100729,0x5ac0403020100728,0x5040a0302ad0100829,0x5040302ad010072a,0x50403020100ae729,0x504af03020100729,0x504b00302010072a,0x50403020100b1719,0x50403b2020100729,0x504030201008f719,0x5040390020100729,0x526b30301000e717,0x5b30302010027717],
[0x526b303020100727,0x5260a033301000e818,0x50a030233010027818,0x5260a0302330100828,0x5b30a0301000e718,0x5b30a03020100728,0x50a0333010077718,0x5350a03330100728,0x50a033301000e719,0x50a0302330100729,0x52604033301000e818,0x504030233010027818,0x526040302330100828,0x5040a033301000e819,0x5040a0302330100829,0x50403023301001081a],
[0x504033301000e71a,0x504030233010072a,0x50403020100b4729,0x50403020100b5718,0x5b60403020100728,0x5b70403020100729,0x582040302010072a,0x50403020100b8719,0x50403b9020100729,0xbb050403ba0100729,0x5040302ba010072a,0x504030100bc0e719,0x50403020100bc729,0xbb0526040301000e818,0xbb05040302010027818,0xbb05260403020100828],
[0xbb05040a0301000e819,0xbb05040a03020100829,0x5bdb30301000e718,0x5b303020100be718,0x5bdb303020100728,0x5b303017b00618,0x5b30301000e619,0x5b303020100629,0x504b303017b00718,0x504b30301000e719,0x504b303020100729,0xbb050403017b00719,0xbb05040301000e71a,0xbb05040302010072a,0x5049b0302010010819,0x5049b03020100729],
[0x504bf03020100728,0x5040a7003020010818,0x5040a7003020100828,0x5047003020010719,0x5047003020100729,0x5040a036f02010010919,0x5040a036f020100829,0x504036f0201001081a,0x504036f02010072a,0x50403020100c0729,0x5c1040302010010819,0x5c104030201000e819,0x5c10403020100729,0x5c204030201001081a,0x5c204030201000e81a,0x5c2040302010072a],
[0x504c303020100729,0x5040a7203020010818,0x5040a7203020100828,0x5047203025500718,0x5047203020010719,0x5047203020100729,0x7405044e020100729,0x5040a034e02010010919,0x5040a034e020100829,0x504034e02015500819,0x504034e0201001081a,0x504034e02010072a,0x50403020100c4729,0x35260403010073716,0x7435260403010010817,0x74350403010027717],
[0x74352604030100727,0x26040a0302010073817,0x7426040a0302010010918,0x74040a0302010027818,0x7426040a03020100828,0x35040a03010073717,0x7435040a03010010818,0x7435040a030100728,0x40a0302010073718,0x74040a0302010010819,0x74040a030201000e819,0x74040a03020100729,0x74052604030201000e918,0x7405040302010027818,0x740526040302010027918,0x7405260403020100828],
[0x7405040a0302010027918,0x740526040a03020100928,0x5040a0302010073818,0x7405040a0302010010919,0x7405040a030201000e919,0x7405040a03020100829,0x5047503020100729,0x5040302010073719,0x740504030201001081a,0x7405040302017b00819,0x740504030201000e81a,0x7405040302010072a,0x5292604030201000e918,0x529040302010027818,0x5260403940100717,0x526040302010028818],
[0x529260403020100828,0x5c5040302010027818,0x5260403020100c6818,0x5c5260403020100828,0x5c72604030201000e918,0x5c7040302010027818,0x5c7260403020100828,0x526040302010010819,0x526040302017b00818,0x5c8260403020100818,0x52604030201000e819,0x5040302c9010027818,0x5040302010027ca818,0x504cb0302010027818,0x5040302010027719,0x5260403020100ca818],
[0x526980302010027818,0x526040302010027819,0x5260403020100729,0x52a980302010027817,0x52a040302010027818,0x52a26040302010027918,0x52604030201006c818,0x52a260403020100828,0x535290403010027817,0x535260403010028817,0x535292604030100827,0x529040a0302010027918,0x526040a0302010028918,0x52926040a03020100928,0x5355f03010027717,0x535265f030100727],
[0x535b303010027717,0x526b303010077717,0x53526b3030100727,0x535260403010010818,0x5350403010027ca817,0x5350403010027718,0x5352604030100ca817,0x535260403010027818,0x53526040301cc717,0x535c82604030100817,0x535260403010077818,0x5352604030100728,0x53526040301000e818,0x535040302010027818,0x53526040302010027918,0x526040302010077818],
[0x535260403020100828,0x578040302010027818,0x578260403020100828,0x5265f0a0302010010918,0x5265f0a030201000e918,0x55f0a0302010027818,0x5265f0a03020100828,0x526040a0302010010919,0x526040a0302017b00918,0x526790403020100818,0x5c826040a03020100918,0x526040a030201000e919,0x5040a0302010027ca918,0x50a03cd010027717,0x5980a0302010027818,0x5040a0302010027819],
[0x526040a03020100ca918,0x526040a0302010027919,0x526040a03020100829,0x52a04030201000e819,0x504030201006c719,0x52a0403020100729,0x535040301006c718,0x5352a04030100728,0x5040a030201006c819,0x52a040a03020100829,0x53504030100629,0x5b30a03010077718,0x535b30a030100728,0x535040a03010010819,0x535040a0301cc00818,0x5357904030100718],
[0x535040a03010077819,0x535040a030100729,0x535040a03017b00818,0x535040a0301000e819,0x5040a030201cc00818,0x5040a0302010077819,0x535040a03020100829,0x578040a0302010010919,0x578040a03020100829,0x5040a030201001099919,0x5040a0302015500819,0x5040a0368020100819,0x40a0201001b1a718,0x5040a0201001b1a818,0x5040a020100101a819,0x5040a03020100101a919],
[0x56d040a03020100819,0x40a03020100101b819,0x5040a03020100101b919,0x5040a030201001081a,0x5040a0302017b00819,0x5040a0302016a00818,0x56e0403020100718,0x5040a030201006b819,0x579040a03020100819,0x5040a030201000e81a,0x5040a0302010072a,0x50403020100109981a,0x504030201550071a,0x504036802010071a,0x5040201001b1a719,0x504020100101a71a],
[0x50403020100101a81a,0x50403020100109a81a,0x50403020100101b81a,0x504030201001071b,0x5040302017b0071a,0x5040302016a00719,0x504030201006b71a,0x504030201000e71b,0x5040302010062b]
]
def drops : Blocks Nat := [
[0x1c6088,0xd86088,0xf1c515,0xda68a1,0xcb1455,0xcb38e1,0x8a8e30,0x498430,0x8a88e1,0xcb3e30,0x498e30,0x498420,0xd86,0x88,0x1c6,0x515],
[0x8a1,0x86,8,0x9e5155,0xd96498,0x88020,0xda68a0,0xe08086,0x515146,0x524106,0x9d71c6,0x146,0x106,6,0x9e68a0,0x9e68a1],
[0x8e1,0xe08020,0x4f38e1,0x515061,0xc8020,0x1c6020,0x1c6061,0x20,0x4d71c6,0x455146,0x8e1055,0x146088,0x155,0xd96,0xe20,0x8a69e5],
[0x4d71cc,0x9e6d96,0xe288e1,0x8a6d96,0x8a8e18,0x8f1455,0x8e1455,0x46,0x3ce288,0xf8e288,0xb65146,0xf0c106,0xeb9a61,0xf9e688,0xe28a61,0xf34d86],
[0xf1c506,0xe18420,0xb659d7,0xa61,0xd86008,0xaa8a61,0xaa8e30,0x698430,0xeb9e30,0x698e30,0x698420,0x288,0xf9e698,0x288020,0xa61046,0x146008],
[0xca0008,0xd96008,0x420008,0x248020,0xb659e6,0x8e1048,0x1c6008,0x9e514e,0x8e0008,0x8a0008,0x9e5146,0xbeea88,0x1c60a0,0xf34da6,0x648020,0x679a61],
[0x4f18e1,0x6f38e1,0xb65155,0xb659c6,0xfaea88,0xfae8e1,0x65d34c,0x6df3c6,0xeb1455,0xf1c516,0xbeed96,0x6df1c6,0x8e1046,0x28e34c,0xa68e18,0xa71455],
[0x8a8a61,0x248086,0x460008,0xa68e30,0x34c106,0xd961c6,0x498415,0x4d734c,0x4961c6,0x5161c6,0x679a60,0x658248,0x34c120,0x658420,0xb651c6,0x248006],
[0xb64106,0xf24106,0xbee288,0x6d71c6,0x698415,0xf9e288,0xd96515,0xf1c106,0x1c6124,0x4f38a0,0x6f38a0,0xcb0455,0xe31455,0x164106,0xd971c6,0x4d7d96],
[0x8a61c6,0x1e68a0,0xf0c1c6,0xe39a61,0x498455,0x4d71e5,0x9c6088,0x658430,0x658e30,0xa79658,0x2a8a61,0x1e5155,0xd860a0,0x4f3cb0,0x6f9a61,0x2a8e30],
[0x6f9e30,0xa0,0xa60086,0xe1055,0xa0008,0x35d658,0x698455,0x69ef0c,0x8a0086,0x4f1455,0x65d365,0xfae288,0xeb38e1,0xbce288,0x8f3cb0,0x6f3cb0],
[0x106088,0x51cf8e,0x9e6106,0x1ce288,0x34e288,0x9e68e1,0xeb9248,0xf341c6,0xd96488,0x9e6888,0xd96486,0xf2ce08,0xd96086,0xf171c6,0xd96406,0xd96088],
[0x9e6088,0x498408,0x9e51c6,0xc86088,0xe0c1c6,0xe1c515,0xc86,0xd96420,0xe081c6,0xe18415,0xd9c515,0xc98420,0xf2cd86,0xf0c115,0xf1cd86,0x4551c6],
[0xd8e288,0xbeef0c,0xcb08a0,0xd96506,0xbeee08,0x4d51c6,0xe8e288,0xe0c106,0xe9e688,0xe30c86,0xe1c506,0xe08006,0xe30d86,0xe18406,0x3ce348,0x6571c6],
[0xb65160,0x248,0x8e1164,0x4dd34c,0xc971c6,0x2ce288,0xc6,0xcb30c6,0xc6008,0x34c248,0x9e5164,0xd96524,0x8d70c6,0xdb38e1,0x14c106,0xb6ea88],
[0xa61048,0x3ce1c6,0xf9e1c6,0xa61060,0xf971c6,0xf9ed86,0x3551c6,0x9d51c6,0x9e1,0x3651c6,0xb551c6,0x6551c6,0x3571c6,0xbd71c6,0x45534c,0xb571c6],
[0xb5d248,0x3de288,0x8e1060,0x9e61c6,0xaa8258,0x3de698,0xa60,0x9e68a4,0x3ce28c,0xa70,0x8a8a70,0xb5d1c6,0x9e68b0,0xb6cd86,0x1cc106,0x8d71c6],
[0xf1c1c6,0x3ce088,0x34c506,0x34c1c6,0xa688a0,0x3dd34c,0xb5d34c,0x6f9248,0x658408,0xbeed86,0xf1e688,0xa61248,0xbeeaa8,0x3ce2a0,0x365146,0x3ce8a0],
[0x8e1248,0xcb0248,0x9e6cb0,0xbeeaa0,0x60008,0xa68248,0xf1d248,0xf9f3c6,0xf15,0xa8e288,0xd86288,0x1c6288,0x9e58e1,0xe30,0x8a8e21,0xf1c346],
[0x346,0xb79248,0x9c6,0x8a0,0x8a8a60,0x8a8e20,0x498e20,0x4d8420,0x3c6088,0xaa8a60,0xaa8e20,0x698e20,0xaa88a0,0xf0e288,0xe08,0xaf9248],
[0xa68086,0xa68288,0xcb0086,0xd970e1,0xf1d34c,0xaa8288,0xf0c288,0xe24106,0x34c288,0x1c6108,0xf9e69c,0xc96086,0xc96524,0xd71c6,0x9f38e1,0x8f31c6],
[0x68e288,0xda6886,0x9e6886,0xe9e288,0x886,0x9e5161,0xc961c6,0x458408,0x3d71c6,0x261,0x288261,0x3e68a0,0xe9ec86,0xbe68a0,0x3c6]
]
def priceIndices : List Nat := [0,2,3,6,7,14,15,28,29,31,36,40,69,71,83,85,88,91,92,103,112,115,116,120,121,122,133,137,140,142,144,147,156,164,171,175,190,191,193,196,197,201,234,248,290,301,305,306,307,314,357,359,363,366,372,375,377,378,380,381,382,383,384,385,386,387,388,393,394,395,396,397,398,399,400,401,404,405,408,409,410,413,414,415,416,417,418,419,421,425,428,436,437,438,439,440,441,442,443,447,448,449,452,453,454,455,456]
def prices : List (Nat × Nat) := priceIndices.map domain
def descriptors : Blocks Nat := [
[0x14,0x10,0x3d,0x40fc10,0x1d,0x51841d,0x518414,0,0x23,0x42,0x2f,0x3c,0x38,0x33,0x3b,0x520838],
[0x520833,0x5c,0x47,0x4b,0x49,0x517c49,0x50fc1d,0x517c3c,0x717c42,0x520d0fc1d,0x529117c49,0x529117c4b,0x31,0x39,0x517c4b,0x34],
[0x66,0x528c66,0x520834,0x51fc5c,0x12,0x520847,0x52,15,0x63,1,0x520520849,0x67,0x517c47,0x417c14,0x41fc47,0x41fc4b],
[0x41fc38,0x45,0x48,0x520849,0x52084b,0x64,0x418066,0x410045,0x18,0x68,0x428066,0x69,0x53,0x28,0x61fc38,0x61fc4b],
[0x61fc47,0x617c14,0x6a,0x24,0x50,0x4e,0x20,0x418807c47,4,8,0x2d,0x420807c66,0x517c42,0x720010418066,0x51840f,0x32],
[0x407c66,0x1e,0x520832,0x718007c66,0x3a,0x16,0x26,0x51fc49,0x1f,0x25,0x41804f,0x15,0x3e,0x61803e,0x1a,0x1b],
[0x40,0x40fc1d,0x707c3c,0x17,0x707c08,0x510014,0x52043a,0x528f07c3a,0x40fc1f,0x40fc18,13,0x2c,0x2a,14,0x59,0x41fc3a],
[0x5e,0x420038,0x40fc28,0x40fc1b,5,0x43,0x30,0x5d,0x58,0x40fc66,0x70fc17,0x62,0x418010,0x4f,0x1c,0x417c66],
[0x60,0x520841,0x520846,0x41,0x46,0x417c48,0x40fc1c,0x420449,0x520843,0x518424,0x40fc32,0x418058,0x420020066,0x40fc0e,0x37,0x420066],
[0x520837,0x718020066,0x420820066,0x720028818066,0x428018066,0x51fc62,0x420466,0x5f,0x420866,0x51841a,0x510018,0x518018,0x431418066,0x517c48,0x428c66,0x428517c3a],
[0x420517c48,0x427c66,0x517c3a,0x517c3d,0x51,0x51801b,0x420810066,0x50fc1b,0x410066,0x517c3e,0x517c41,0x2e,0x528d17c3a,0x50fc1f,0x517c46,0x417c10],
[0x420058,0x5a,0x54,0x35,0x55,0x36,9,0x420855,0x5b,0x62005b,0x428866,0x42043b,0x51fc69,0x50fc17,0x41850fc1c,10],
[0x44,0x520836,0x618063,0x41fc62,0x417c1b,0x417c3d,0x56,0x57,0x22,0x51fc48,0x408120845,0x520845,0x418422,0x65,0x51fc3d,0x528017c45],
[6,0x52083d,0x29,0x520438,12,0x520848,0x3f,0x19,3,0x2b,0x410418066,0x508018066,0x50fc3c,11,0x617c64,0x410129020449],
[0x408120849,0x428d20849,0x518419,0x41fc57,0x417c4d,0x41fc68,0x4d,0x61,0x51841f,0x717c22,7,0x27,0x11,0x21,0x13,0x4a],
[0x4c,0x418018,0x420442,2,0x41fc54,0x717c3c,0x408128c6a,0x528c6a]
]
def prepared : Blocks Ticket := prepare prices descriptors

def rb (c w : Nat) := ruleBlock 13 c w
def paidGrammar : Codebook := (4776,12,13,[rb 16 0x5b82dc1b60db05602b01c40e201a00d00720390128094002001000000001800c05482a41500a8001800c02a01500c006005602b,rb 16 0x9574aba5612b001a4ac655b2ad05400025592ac955caac0312a900acaaa5512a806c036003c01e03c81e400800400d806c23a11d,rb 16 0x64aba58810300a82a00572a805480625532a9001caae5552aa0714ad001803906483265672b300182a42bb2b5957cabc0aa02b,rb 16 0x95fcaa80b615d00600f00aa055962caa006802b00180025a92be05402a402a01801400a25832c1956816c2ba15d95f4b200ab2b1,rb 16 0x969cb4e5a12d000f00300d806c02d816e55a10301ccaca5c52d895480000572be0544abc02a0a900180625852c29604aa40a8054,rb 16 0x96982a401800005401e402a00300c05740f607b057857406802500d80325dd2be00180e40572d9054cb581512ac00a81e4030000,rb 16 0x9704bc25632a80bd8574000079054cab415000300f005403000c9564aa65612c60b885c409e17801a032a5872c301c816e58b2be,rb 16 0xc000e5572a996880e40e40729654ab65a52d2967cad003d2bf989cb581532f20004abc00607900a80301500189554b402d0168,rb 16 0xe42240a90544aa403c00300c00565992cc96780ae5572c195d4ac00780390c501e403c09696880000180a900acaa415011d,rb 16 0xc01e65f92a800d808443a21d98a000003c171001818255200c0c382a41512ef00c016c02a06c081840c00c00601b83880180d8,rb 16 0x180325b60a996f005403007201080841b72b602dccf655f2c396a4b665a60b89554aa403c033006006c0060a800002a402a039,rb 16 0x957806002a11d0144b740ab3310a085040692a89574c425c92e406085741b12bf96acb5416f2b7988caa40012c3957cbb41512c0,rb 16 0x8e82a417c15d95f82a00072c1006006002a05b981cc0c03731097e4c200c0060954cb4808604300000da5800a90540574006168,rb 16 0x57cc0e55d2c706d81ee5a32c101c82a415005b006057400603300c030402a00096fcb7e60002b96c4aa000c02a9604b4a5592af,rb 16 0xf00601b0015000cb1a5592c2961caa668f34795f80001b6141054816c0180a8965800e55c01897c80540aa025957cb26557304,rb 16 0x5482b001805b95502a000601e08900601b601500dcae423a079129894e5fd2f09704b8e55800006d82a40180c90544b0a5d6003,rb 16 0x5c02a65572aa0064c6c1920000540004007304956006003601595f4ac65652b20bdcc0e64333995fcb4262b35f06481e40012c9,rb 16 0x200041b600c0540a2e564000001cc481b001800a85741940ca96a4b201fe0ff02c4ace6ff30303d81e41a60d0954836e57e11d,rb 16 0x9634b1a6012a8057cad403c0d8000016c006006955006255201504b02581a13ba96b80e667d2c30c54c726572e1054cb2c0372ae,rb 16 0x9ca82082ca165989cb104113a798bcaa007200000184740312de01080541512d597f4b166cf31a97e4b8e5ff2b998bcaf81b603f,rb 16 0x1400ac1b615d054cbb25e72fb9a1cb2823a0a802acaa003c03901200002d000300600565560189b94bb02f617b00604481f40fa,rb 16 0xc00e41521039a7cb8c03d2a99decaa0069332992cbf65ef3519554c4658000c00d82a0001306068000c02b2ab00c04ce5c12e2,rb 16 0xc02a402a00199b02e000e0b207100ae6c005896e80de5652cd95c02a01b60b709484a655411d03c84cc17c00c00185740a8015,rb 16 0x990cad25f52c202ace7e58f2c796a00d25512c802c00ac0f3305054062a68b2aa02a4ba25ca03900600865f213300005740f6003,rb 16 0xacb025540d895580025872f801e00f255201b95acab40032b001a4acc03c0a801ccd200060ac00c4c680f601501d00e81440a2,rb 16 0x95481ca5f00a800186402f60180b400565a6190970cb841580cd00600041b61681520a900360a900f4af01b00a8001caa4054018,rb 16 0x1863415001506d80626c531600081e421e10f01c857673d2a89564b0007800000f027c09e0c4996025a5ae02a05602a41b60d8,rb 16 0xc3cb7e5a20a800182e255601597c00600ab2b49d6cef25c137b96dccf65552d200f001a5532ae072839658000095bcadc30f2ec,rb 16 0x99f864015013300185c402a02a00c4c1c0f603995c4ab25652fd0c802a45062839f2034e66d2ec06c01e66fd375027cd74000072,rb 16 0x95780301532df05405a00060150b000625592d29ac4bea5eb3f000f4b441a00d09554ba415e0af05902ca55f2ae01400d271e0a9,rb 16 0x544aac018003054805417c0189544ad267933c1580ac25c12be95502dc24000009481e668d2e3984cc265fd2d800dcac80c12ab,rb 16 0x96800625dd2f09d600d25552c000f4d5671930603ccaec0a40521458a2c2e20d80d586ae56d2b697f4b8c1b609900004767052df,rb 16 0x9a34c2272346a961cbbc16e0390c84b7c0192a998583280012e19604c1c08403f988807a6500a802a036e5572bf001caaa558015,rb 16 0x2400566f4018964cb2400e00795f4ebc05400006c03fc15f409985cd9256400c0d5caaa58730a01ccabc16e00303c8054030033,rb 16 0x19827e5532ac00603040e400300a83240020189a580e667d2ed04b50e008407b9b8caa685f2cc98e4c701b00a900605ec0060c1,rb 16 0x99eccf65513c003d82a65ca03c99500325ff2a9001cb7002a0d898800600d933ca01500c23a03606c006c06e034961cbb41512e1,rb 16 0x975cbf40f331c9d1cd3a5812d39a44d202a2151a638116555333006036c0060c900a84f803007f99dccec07407f9554abe8252e4,rb 16 0x30818655d2d598dcc6e6252c196380e65a33040064b7804202a06d800e55a01500c02e25c12c59ac4e669280be95482a003c00f,rb 16 0x96d0056584018957cbe006f30b95501b255a15d03d83241b000fa12caa255c03996bcb1e57400c010800c02a01e96d00602520a8,rb 16 0xa83fc0301899604d9c0b12b1965cb2e8032a9993cca671a05ba004daa66933495580ce64142d97580001b13550d501ec0f2003,rb 16 0x967000269d4739954e0e55931d05b82a260b3f9058d22015200c98900ce58131a9a002ac22a0fa9594aae59752003c8084036003,rb 16 0x9b280ac2772ac99c003257b2bd06c016e60d30697e51526c52b195401540012ed05b81e655e0030d08054036018a114f582bb2ad,rb 16 0x972cb968b144508d046a7461120544b2a55a15c06c4aa401811d00d80e65c200300acaec4b0018019cc965f40a997dcab66180db,rb 16 0x66833655200f9554d9c27c0a900601ca57800300acbd0206018041020a83d3a2a47cb5684f3390b402a65cd2aa06d816c03c07b,rb 16 0x2a00626253129a24d125dd4210004b2a55601e05402c65813dc954801c00609f06f00540312af0544be00bb2c0955ccd0075440,rb 16 0x1824c2f601500c4c925952d19c500ac15332a9764bb260a00002789582533b00064b1e72c0d8058d3465652a900186ac02b2ac,rb 16 0xbd836e55c0d80064d5e556168956047407200300acc440312aa9874e2e6fd37e957036e59b2cd0654d927ca00195584740180af,rb 16 0x2181000120091ec8f6451611d06d895658b2b100d836257e06c98e000c27c0150ae80600560340210108626313979cab40f206c,rb 16 0x10caae680027975cff016537fa7584300860e89e44afe581370012cac6b555a900181e002a0db00c4c30116076044021400e000,rb 16 0x15cb22557327a90ceca7a12c003c83ea5bd2d197ccbe65b72d398acdd80673d202750765fa00300a8a2e5ca018960cb7295d2a9,rb 16 0x9704b625da024a03ccf80e403997d01e6553324019ce62a612db00185066b601500c02a25ee0b805401b266a07296bce9287005d,rb 16 0x34d5420414106c4b566cc0a896a4b880b131697d00000073fb99480540312bf00604e255935a973caba57e1609b94aaa58b316,rb 16 0x601ee6472ab00180aa5aa01500c05e003c05401280ac20010097505c65552ab0b100325712b803cd1da6ef2dfa36cd5a69f2a8,rb 16 0xc4b440012ef955004a6cb41114580e6a4d4b59944ca04b02580d58b680560ca98fcc1657d37c96dcfac2d135695b02de815376,rb 16 0xad981e400d2eb05900001d00e802f043c03d2d00294ac68140bea1802080193109664aa00432aaa0fcc1416e0a900184f830e015,rb 16 0x987cf3003c07999e4e225a20a9a8fcdaa79532b96d4b6a6832ab95500e66652a8001801e62800c9820054164018a75049e5f12a9,rb 16 0x97000d02253079a54bae7b54fb95a4ad25592abab8ce4e5814e2a96d2e27012d1a744aa00073340064fbe5d801500c015279b361,rb 16 0x955cb366152ed97dcfcc43421a049824e6933099a54b8412d639001864c00000c003805403001e04081ca5a53dca0d80e66fb498,rb 16 0x96000e692b35696acb7a554141094caba77f2e3954541c000003974005670e018094806e7192ae9674b3a5ab38e02900ae5ed2f6,rb 16 0x95f836e58015d054cb100720af094800e94d2a80544ab8018141089000002a01b97c80601fe0a903ccbe655f2ab0bdcf0403c0b7,rb 16 0x1488a465514c30bdcad41b12bd0d58c1c0732a902a05066d20a8978800267001503c806257d31603dccf25d92aa99fd7ea7f13f1,rb 16 0xae700c01580d3059030658f3890174aa25a400c00d816c1520799a4800015e01500c05c658f310977cabe5a52bf14582a431e01b,rb 16 0x9a6cd200ab69000600900f32a900002a002a17100c0252825360988cc4655d2a9072d5a28c75b500180865f738bab3cab69432bb,rb 16 0x97d800257801500c02b28bb3d299d4ce807e07b9f605802fd47b001cb6a5d72ab97b82a40a95bd96f4cf2661327974cc8805402a,rb 16 0x523807e01503d8062c9d3a305880da6a957b037d8c4018079954cae40cd3b0add513807203c00182580f730202a0574150171,rb 16 0xa834016e0189fc578a66f34896ad2daae92e39dfcaa257b2aa9594abe6b52ed9974dae88d2d39dbd3d003615d0544bac072079,rb 16 0xa815c08401897ccaac006054a7182e2bd12e39f6cb3a72d2acaf1caf8002004006043e634235027d9280f32ad05401ca55c000,rb 16 0xaab54aa7a73d308e83fe7833c1001cbea6b92b701ccaae5d52eaa46806e55a13e9954e9ac6f2d4a6900040192b29af4ab81512bb,rb 16 0x9734afc1b61710aed1b80780c902ecfea75f2d40bbd1c25572b89f4ccaa75200c06c4ab81512aa00acf2e5a201800003265a2160,rb 16 0x9d2cb542ca0a9a1801e65a8055176057655c03c001dbc65560b7006042015150800a84480312d3996d0680f614196301e66ed303,rb 16 0x6482a41b6201006034a5e20a808e80540b601801ccd502401200714aa04112ad967032442621395487fa58005b01b83281b61a1,rb 16 0x954caa80800409684b0269756502acb92b4e03d007803c5820b7addcade66b40f00d80aa95028b95ccae67613a295581801fe006,rb 16 0xa0450228955b695580328532ad00180365a5370b0900b40860ac05053b277e0340004aa45160c906d88a015017b98f0054031397,rb 16 0xb04510a58332703c4d0686f3d198f03ea5532afb0a4ab41b601e00a81ee5860180aeda825ef45f95a82a40552aa01fd0de59961e,rb 16 0x993cb065c32a90b00056564018000cb025ea01b009597a5a203397a4cf26612dc001868a6dd3800124d328e74afab055825a5322,rb 16 0xc03601514b39a2caae75930b02a8388020010a2bd15c13209fae55ac6b935c8b14589c0732e6ba8cabc00607f00f00000f603f,rb 16 0x976d0825652c3a1a531a5f73439b4cbe2cbf5369b0cf300732e199757526d736b00000f255331a04f82d00073ce95782a002a0b7,rb 16 0x820a5872ab97e57625bd2aab22cad421e0b2960ccd25d74d401b4bb404202497c4d52b7403c04f800c15144209c0056636018,rb 16 0x99984765f200ca26036257f2d19db4e200bc0b2992cbac28b78204b000e6340a805d80542d00189764dca57e05e0158156d83308,rb 16 0x96acd981b131096802a00f200c975cbae56400300a85440301ec01b01e44e22719ebcc1655d34001c800672732809c4ab01bc129,rb 16 0xa555eb271b2ec97d04765aa0ff001caba7a12eba4600326a601507e006003c10595ecab2a055ee1044e365bd35505c53f423a024,rb 16 0x9654bac23b3e10064d0002b6c4007806266c05ba4a5be2b0d5bf9f706b42bb37f9cdce6c0a80b701084fa7a803c9b352181b0093,rb 16 0x9564d1c1f97af979cc7c1932a996780d27ca36111408a00b632b06d81203420a895f59b02dc079054caa81c52d4ab180f01b0003,rb 16 0x544ff65812b607f85740432dea1d825803d30d18381e41c403406d81e02e200308e80e656a00c97d80540cc0180b8cc365ab4c2,rb 16 0x95605a255332806c4ca66300030c3847659400c1370056902018a484b16993381b1a4aa686418906c553031e09f09c0a445173c5,rb 16 0x6c01ec01828800ad10c07201801e80f41474ec9c64b5e94567b9f3ce2e94f2bf0174af809e04c01d006ec094790544c3273d2b1,rb 16 0xdf805403001ba8e4e46b71739a794aea65e04b054cd26c2d2e100002b2552033a1c800eb6373102001e66212f8957cb5e6652b1,rb 16 0xeb805665e01807e83f655b417ab500feb8615d955cb700060bb9774c200d9304b4b4aa2fb404896bcca415942c968caa401800f,rb 16 0xa7c501286f75b960004a89733a049cf4a5a2006a4055882bb36c02e81765f33f996081e40b73e8955cabc0061330594aa4019311,rb 16 0x967cce432618d9a650125737f0987cc8a5592c90064b0266b2af959016c0034169e8004800c0a9a404af255200300acb4a5ce018,rb 16 0x9d8d4ca60b2ab069834c0200039dbcafec600999b0d3400f200096061165592ae0544b480b60a9954849e71a01500c4c126b76ae,rb 16 0x9bd4d525da0390064d3a6e92dc0000092adc0960018302a0150098284cc06609905402b25572ae000caa402a045a7a8060019438,rb 16 0x97dcc5260b47600052cebad2df01c803266f2ed00180da557625a5c84cc1500b7a98826655d2b995fcaa42240159568062ad944e,rb 16 0xa34caaa55778600600da8cf8759574aca55a0a8954d42657a0159ac806282203402c4b5008a01e964cde262f31605953225752aa,rb 16 0x965de2c1512d1a34cafe5532dea3600565740189684ccc46a0799a6cc6e5e32af9af4b5e7954669764b2c2c12e7027cf0c0b7372,rb 16 0xa6908a4000114963d2f27e4120125092ad9f50f9b2d36aa7f37c0e1db3abbb45612080041b001e04402225552ae9ed8032657466,rb 16 0xb5dd17e55a01b09f4d2a5d9349993000e8d60d8bbb800001822c9554b5e5532fa00a89625cc0189d6cdfeda732a9cd4e681b600f,rb 16 0x97ccaa831e0150a080626d33699654ad415207b01cccdc23b2b8b2cd3229c32dc07f81e68772bc98d4abc1b72ce05451be88817b,rb 16 0x4b00e42f738197ed3026fb382054519e67e13eb4905a259b4ee976cb0e5592ea98203268e32b8000062a92f2af07f800c0194b4,rb 16 0x99e55840cd805a57857683200095b00782d0060a2c832655400300a84a400e018a13cad256c099980cc0e74403f9f284005a82d1,rb 16 0xa00639402a16896080625813519e8d20e5dc055014032807e00cb2adde00a80f39aecafe72a21197f4dee62b3039624b101514b6,rb 16 0xae05728b731eaae52fee1f38abf08b6a9cb3eba49cbbaa280e203d85946a42e0a0acb6c2f7431a3951c81b60549b7000e6912aa,rb 16 0xaaecab26cf2af08103f286d2d599ace526a13ef0b881c827c07b9dc85a27ec0db001cc0658001501f80602e20b79a159602100a8,rb 16 0x9574ca016e16806d80e402b2eb00000604a602b0d58a2c52e00101e01e66e74db9a3568812d54cbf3ce3805130b95b53be5f12ef,rb 16 0x955017801a00a01400945480e20540fe87fa3fd03602a656958b006580e59e0379d1d730777364a58ccc6fa80c9b32514431201b,rb 16 0x98e81e67512a901d4ae80433339a5d3a68532b09e44c66acd72400864d856a0b714585a007211409c006c1b628800a815273a018,rb 16 0x9604e5eb5f300a2d4d1ee4d2b0a7550a40360b106d832435601500c4bac0180069574b000ff4ec957801e7fd45a9a6caa801a000,rb 16 0xa62da540360c995700540312b80534ace5dd2e2a534af820600098ecb265a2079010caa664f38ca62d8ac06600f95f82a655a00c,rb 16 0x3355deac0103a3fd6f809d2e8980813ed37849031cd065bd3480b783ea85b37e99000000f3347c05cfa258d65d9604abe55b2a9,rb 16 0x19d88a94f4830564ad67c132601ccbf660532702c58365bd304996e5e25532ab960006e56001500c00eab89924c7ace1e55540b,rb 16 0x9b65a36eb398e9934bf676d2abb4bcaa402b2b801080625d733aba660c400d74b99a4bd43321990ce03ea555392b1251901fa15d,rb 16 0x9764aa402a19000c000406603398d4c6a88d2f8957ccba8e93d0a0f4c800514b105dd31306f3da03fd286e4762d049800e5eb2de,rb 16 0xa7d4dc4067439b1adad280b5ab9734db664f3350c9d8fc15003600182c6c340b2c29d742ec16b29564f365873069d800841272d1,rb 16 0x1557d412d860a15d74416e09f9564e481513cb9cbe6e40f72d100181ca9719ac04982a66492a900a84681f4018007d6c30d92b2,rb 16 0xa6301d4000133967575416e09905482a25592bb00183425852a900a830657e0189595756a6b30905955be83142a9764b7e9af861,rb 16 0x19800c13f2a900acefa57601802dce0804206097cce2283f6b8b2181c8079407a9bcaca65d32e981ddce6133d3b5e4cdea07378,rb 16 0x2dcafe6de04b01580c656008206dcaaa76b31b0004f5710d4d8976519663b39c9b954d28a5790970d906565407cec82a4150039,rb 16 0x9584aea5c1649000cc380017c4997caaa5cf2d095fced65ab2bb0544f100732ce96f000c02b7f100c4b6a80c079aba800443b344,rb 16 0x64ab34152d09c8caaa5dd6490544b4c02b396978806005606195e4af6a8a24708d047658a00c99a88be7db2c7b25d41a5af6ec,rb 16 0x9688054132018064847428e147059535714f9a595d4ee66975169734b4a7660000a0caba57f5e599ad7927332ea95804fabbe11a,rb 16 0x955e15685f3329954b2edb937b9de537e6e60d897cd0325c154097f4b8abb737e9d00476559366003caaa57e00195800300d80a8,rb 16 0x9df5ed25872e1b77d196693349b234c2a5c150f956836257e13e9564e6a55530600604a657a0a89d900566a801897ddb7c17d2b5,rb 16 0x9c0000c15138e00602c802a09f9b7806006e2a4bd582b02cb3e6bd504745662b3aa9cbe80060b79d652fe8db478af503425e730e,rb 16 0x9a44d5c2015f0976d3665ab4deaab4bb2f6f3199e54b46a098cdb73deda717323a494c12597383955cfca87ba520bd836257f31d,rb 16 0xa1f036c28207b9a15562e03a6801ccd5f4c3a60001859663e0a800a824c03028b9c24b730d338f0b4036e5f73a90004bf655f2e1,rb 16 0xb68e3e2b23320a9c868662f2b1c2ce3de5e32aa00f4b9c07803695dcc141520009d557e255b53d02a05a31bb4bfa6ace040f2189,rb 16 0x9d1004a7af38b968d25a7012abb344ac408415d9e3868659400395500780f20b706dd4380f75f7054044802a1380278062cfd2da,rb 16 0x5b81500360db0544baa74a01503f806265b2de99fcbb030f2adac1d66269f3089c1552a7292ea9abcd5e7dc1c89c6cd9a8893aa,rb 16 0x11f505a5f13489c84aa43437080a0810a5a94b197757c65bc16002401200514da994cafe5e9513991cb4655403f0ae82a40b607b,rb 16 0xa2dd0182d1485954857448341601f80000a80489ef4aaa64600398902a01b61aa9ec6aab54609a00acd5803180201cd1cb3c82aa,rb 16 0x9626b1c2ba0a89d1036c0f32aa00a813c0300af9b44d040f76fba11cad01c40ca1b08b8265b3bb054ce0e58835595e4af2a13483,rb 16 0xac2dc46725305a23d7484aa141a0c5b542892cba05d9cc60e0e8a2f51f442c00311ee16acd131695f4e7c4800a90b405700a807b,rb 16 0x97d05c412c0b7015530800625803902a67a1ae212001e42d02130ae816c15158e994caa802a069a3080601fe09606c0326e7402a,rb 16 0xae05a002a07800c06dc1b6276954cb3afd191bc8cdf92fcd404b8d4ec65be00008464567852bd1c10e0ac0577f09f04fa5855eb,rb 16 0xa414ca05173f2a81cc427673b3150063c53a054010806c002151bf50a5c14542800608045100d8a884f0812d4c103c801805405b,rb 16 0x95b0360018100a174f082e207908e85a25740159ed8060312039999832659b3b90b8dbaa64b2e1b010a0aa4d4d0aaf4ec656d551,rb 16 0x9554c0815032e9ae5c7eabb2c2123891ebfb303a52e4b25a60ac05b86547703b89e44e865582490c784f804205ba085bd257b385,rb 16 0x2acb3ee3336e09f63881932cd9a94ad815339b05b83606c23610b884081593a708ecca00f20db00a80926a00181a4902659b4d3,rb 16 0x9804e6040c906dcadc16e2c10ae02a423a0ac00a81765da01895dd3b282d2a9974cbfc0252afad3003c008013af7cb5687943c,rb 16 0x96001e6e5c08b957817a553386b41da4674d3a8988652ad292f99c54b168f52c9b9165140012aea9d006eabf55f0096d3001e009,rb 16 0xad85ca25540d00565cc2b5d3c0b52da966d92a99574ffa7132c90446d8c04bb5f00056a369a00f08e848002b3d500c4cd671200c,rb 16 0x954ee02b5d956ca06de018800f00acaf67c6018ad95a36a79736cadda325f1327970cb02d112bb059000e9414a002783ded0f80c,rb 16 0xa63d3c41fb36c00600aa5572c0974cb4a8834399c64b1e68f9559575172ac00f4959e0229973f9cae5d5ac2a0b200182bc1592d3,rb 16 0xc0a51f67ff31196365ac026151a56cd3409e157b0c849c0912de0064b4e5832a99fccfe400600aa0a02ca945b8700a82e256a018,rb 16 0x895cf01760b2dd6eeb25bd4a4954cc8a6fd34d00182380840159658062810045cb901a70396299f04b442ea0fa00f05be6ab815,rb 16 0xd80054030168ae2e08ec0e081a95669e999981042570b2f5aebba1e08a7093279744aae67e0789aa4d500c001e9924f80091341,rb 16 0xae1caec1521990394d5023015d9774b8e795374a8dcaae7d94839b7caa68fb2e69c0588a64732700f4b040f1629b4e6ed40072c0,rb 16 0xccc4c4699782a9b6665f32198f046e65b319bd797700d01f415d954cc127d8075975ef465a600303c5f6802b2da0c3806264d2d1,rb 16 0xa664ef65a2093df26f8e6092a997751880073e807d01e002b51200c4f1663d61900f01b012c079a66500e5a333497acaf2805524,rb 16 0x1826802a0a207880602c600001c810e59352595e027e5cd322007d0cac0999e95f801f06d83d9b860d412c0210aedcd25d73cf,rb 16 0x9bccd6e62330f0f201d822a0a90ea875439e1cf05f5127089843a27cd6a6b184198d4b0eeb99a2093da4657f4b9cce6ff00eb2a9,rb 16 0xf9d15e55b61a03966faebf52f95700865af2eb0544ba6a4b56b0c9f06a61f2ac954cf6a6ac0150848062ad1846baecbe2a5931e,rb 16 0x974cb4e72752f001cab261f33e954f0081fe015998006003c0999eed6ae5ff54fc2f01ec05b2cbb19d6be7f60d010102b256b42c,rb 16 0xc5a9012d380ce3e71a6a7640c36cf0c16e0b19614b4a68f32d05401be5bf6389604cd68893ada44d45a6f337000f05769f32eb,rb 16 0x9f4e196a032ab960de3eedd337a345db70c577b05ee72388dc4501082a255d2acae9f102791c3be1d4ba41392ebb56f0cc02a0de,rb 16 0xc33cb0e556096bb7f1538a3c5004fcbac02a2529ba00600ab62d003525a6a933e97c4b000074d4961d0d665d2fd95780926832e1,rb 16 0xcf15902efc02101a4b325bf874bbee1a280f775019824eaf52b2954cbce59d33798e80e65e20720544f8800144eced67a66819d8,rb 16 0x977d8eb357c7c9a871ec0e40369594c1a8d000001ce1db8a5c64954cbac02a14100c049e6f188596bcb8665d3549e203265dd3f1,rb 16 0x9aecaaad8404ba10cdf01bd66e97ad4170fb2e39894b729972d1acf84ced272c1957cc2a660079b23e7c2dfb9ef9a2043e8a59ec,rb 16 0x54cb7b3f19f9955cb9e8ac0b2997cccf92c0debc381e6551c9596a724a5552c19e5f23e55fc87977f21002a15900c06366df333,rb 16 0x955858015137e9554bd852e0150198062d092c7d02820b1312e19fd68127b3327c354d3a6332f6db54ab6aed896a11ce281e60a8,rb 16 0xa10cb1713d4bda464c427cf2b0027836e57d89b97ccd9af2f2bd999846aa0d2deb26577c0b73b5114cb025af42495d4aea58f83f,rb 16 0x96a8474002229b29e8702836549774b6674b2d095d4c4015179895801e7981cbf9564bdad852aa0a3805403006c000806eca5329,rb 16 0xaf3cc765a12a9ad8f37274b2bb054036257532995804e26eb2aa00acb2a80a018a26036e745a2ca1fde6e86f2ae08457981b000c,rb 16 0xc01d66213109d94dfaf653049674b56889315963e236d912d79f4e2aa7aa00c0a209ba5653ae9944af657f2ac97c602a895340,rb 16 0x956000ef2f2cd00003066e52bf973850665532a994cc6ea85cf397d803012614406c4b4256130502d82a291b2ba96dcaa802a240,rb 16 0x64f2c23a0d8b62caa802b5469650062a912ceb1b62de8dd2faa28013e7fb3c295581e25e4079a11d60e7be021af4cbb2b040b8,rb 16 0xc5e542a571366d22e7326412b2a9bd23a976108d21ced28ef8b9c52674e9212f005b83265f535e956cc165a0147d1f82a01532bf,rb 16 0x967748c0180b89764afc5180a806c4e866df2aa00a80340312ac9a64cd015f588c5fcf068cb5810c554f40d92aca1d04ee8e340c,rb 16 0xa80fc0312b615200ae6792ab064cca2629314a4ccde00005de0b166ee9222b9075cad6c8f43595c4f841fe150036000c23a05b,rb 16 0xb283266d34c89b4000e557492a31751660811da4cf5040000af02dcf4c2c5d3fa48f4fa5595eb9f180326b20a8015036258f2aa,rb 16 0x9554b366cdd4ed2c02a0561d4db08803034401500c544b1a57b9aa4cfce60b553a5d4fe81ff527a42024e77d2bfc44d4125f6036,rb 16 0x9a505065bf8d498d4ca016e05b99e55e2642037a49d98aa23a64001d7d2558171c5e83fe557576000179c23b49906c0540192162,rb 16 0x1809ec89d7a05469ca5560d0966f59c02a01206080602f730197c69725e33aea7756f28332afb80dba74cc0cdc15d0d6693498,rb 16 0x4fcdceb11381b6ece9a83732a98f86334f12ca95705a2aaf9a106dce927d569fc6c4c067d738d957cf271b33bba5d02de5b605b,rb 16 0x1caca5572e503af61e5da0a8eb4760c02b40400c0da82e575796d4aaa8d80b8d414bc401955ab32cb127373b7aacdef4204079,rb 16 0x2105a2755a929734dca61d9fc99786868e14d3a9ad22e7d9da0be486325872af0cc02de66dd9aec9f64a9fe0dbb3f4c07b19d8b,rb 16 0xed9000e5a3301094836e5574baa4282a002a033be280626ff381019d3de57e0ed9985302c5d59503dcc631cf304de3df031272db,rb 16 0x7fcb425cd3949c200029561b00e2ccac0a93189cece8b1275fbd2fd70acd3baf981cf066d52d2a8cd7166274539c755433d5329,rb 16 0x95dd40ac11aa1968d65400626e06d86025a401506480635333c995f560e6476710dfd9ae67f33f0b44e42e093d696acafe77d2de,rb 16 0x96280ae8452e29ebd9740f21fe0b755366233c6be601225c130808a85ee7a21609548a7a57e11a16d4aaa5a93f11850c1f54541a,rb 16 0x973caa66eb2bf06dd31c0f72aa02df7b65a20ffaa6800e9ec01500c588e56c07b973539e9579740a0cb7ae1745e9584be665e054,rb 16 0xb868596737352b328d8656c04e0a086aa6c73639d1ccd86ab40698102dc48e346054084c2f60be95d84ce62202a958505864a054,rb 16 0xa89caa81c570997a4bd01a140603dccb4354039d6578404260660b44afc1b733302d85ec0061e300acc76570018a8a504e5852ea,rb 16 0x9e38062827904decd10866933db855c2a5bd31ba3bd1168319e1a21aa7451815dbb2518afe931802402a658815cd5001e40a8228,rb 16 0xa86027e55b9069656b969155f3d71cb7b2032d89e488200f15ad0d58c2a55735395fd10e5e956109f000eab616806d85ee6b8015,rb 16 0x8881e75ebe4c0d5f927c82003f1f4afc1b72da05f05ec02a14400c4c1aa4e0d895558028e97d80b8d1d41fe01ea4e81e69932b5,rb 16 0xc4fb027c240b8ccd042d0a34986cc3667f2dfac2581e99554308e861c00c10897accb0150096b72d30655804f0b8824e609600,rb 16 0xbd003483d9912bbe5342586006064816c12c108996036015019008ecd082e203c081000c1ff2bf9eff94e55a17b176036ecd2015,rb 16 0x544d0a65a171d2a4afc2f751706d8d628120150878062ee815da56048260e0d09a584a72274d69b2cb768f354708d003255752b,rb 16 0x95ccab003d4ab13b0a23416394954cc6f677366c8c4b98000282af9cba68b9340a3a4d5427005408ed468193afaa6379da63a003,rb 16 0x9576c0801828b9877a66823e98142fa4e6b3e920544dcfcefe8abf17a1c2e3e6f019836eb0de84acd80540315b49630a2f2353f7,rb 16 0x5400302e20a9a177a7802a0e400c55dc2f12aa01083fe6ca03709c070ef74288ac6e47b23bb0d972caa7b8379c11f00f26212c0,rb 16 0xb6d64aa9a7befd8f03268e933397c4c26cdf2b29afd7e26a40b7bf606265720d89b2d452552039a934dcc51601b06d84766abea2,rb 16 0x972d37f2a210ba0e02a3609ec50037b125f133d9c17b0eb432b906c09605174d200668f01b612995485c65cc01500c5a7700f385,rb 16 0x9dc005424e01898fcfce64e0d0a7ed05e8df3b7b7b568e57d4c314785745460b7b8e006c49229d01082a413f36814b84fafdda79,rb 16 0xaa6084e8894949bfcdfec717f69aa598007815daa502a016f31a00606281b010897c7b465533b114586ac1b7310a06fb302e3355,rb 16 0x9e10a2c1b79280a20054031988a52e4c346d403956510c46a3e800f0326b4b5a5b8064be78ba5b0ae6cf82673f910402a4043353,rb 16 0x982dfdf2652a81fb8fde58171096501caee56e6af652b2b412acd9b0f9766b72c1f10fa26b9efd95782a6d8c0b7a107bea63544f,rb 16 0x8d5cb255e11d05b8a2f2c80db0c500540317fc9a9026656d49c16081e666932ca084acb5317c1168000e7073839a85da657e0c9,rb 16 0x9ae582e879681c97562e8fd6c7b874b2c5b800302de4c6ab930b0c781525d736eacf0a5c27c0f016c83240782b502ad04c5a12ab,rb 16 0x5b806c0f1f40965805733e018976fceafa7f350787cb05a007b97d4abc4500b7145cda002aa6100c4d6e8b53b49c3ccf6e3f966,rb 16 0xa6700602d6015cf5806002a3fa00c5dac02b3b600c4c3e56e28b9fafd3002a12f00c028c517366c81005403003c0b40a2c0182d0,rb 16 0x9f7806003019000c013c030ac11098063bfa01800c01200301a100c224003142600c044a6800180578060030229ae98060030042,rb 11 0x281a01800c66de6ae0189ee806003157f00c4ae6618018f4afda80315559828062f3a018])
def payloads : Blocks Nat := [
[0xdfe806202e9fbe4d402602200fed5e57e013007807003200400b6d2800800f00200400300100024afc008010,0xdc8aff600295d64fc00f3c7da5e0636b2012b90cabb6b0012dac6d2c024009,0x1b91d3a29412a8bfe559657f5de0065814030049b908030092015,0x32fc01a0186ffba89007e4de67b605db659e80192ff,0x32fc01a01daffa06700dd3a40ce01503380540e75de03381c00e001503801b40d406400d81900ce064,0x201e0070062ff600b007802002a04600a801e82d940bff6062c0b2a9,0x1da7d2840f807902374c769d2f59d865065d3605,0x6abfb5a00a81f002a008997caa69d3333ca0caf00192bc,0x1bff802c02a0029584aa664172597f807ad052e7,0x67cf953ca14bd67613679e44eaf6b72d2,0x19f3810297200ecaa650e6673c897b605a55201e,0x201e010006003a01b00d007802e01500a0054022015002ed2f031b590095c8655db58009003eb4d5a6,0x3b5dc9f801fc6e005c004d867133edca26d7255f2c0,0x1ad76dba66780000a802802b8deb1e802800000adb6d6a00152bf010dc9f6bd4a2006010f28d4c4,0x3808999e007c9f2afe98cf4401a015047000329000d95fed8262938c0488060123515a62e52011d947,0x76ba0000160030053333c004d867133ed00f652698b2bf010dc9f6bd2d2],
[0x2055a745282550018004581a9472afa514b265520499b0d21c0932c9,0x1b976dbf2f738c04a65eee5a03a97c4abe7a203ab48e52e8f52c001d00036c556fdb0e4327fd2a9,0x1db35a0c03006700f00380180679b0cd9c0cf2f895780780cf4f0db2e0240cfe4f9d3651812fb64964807ac192c7,0x101c019c06a03a00600c8000046014801e87e018008e0029473a8a514aba7512c0,0xd0bc14d60dd5d4e32e5f38cd51827663b3d1d5e4abc01b2c0ca64ea25933109c96d9f6cf955,0x657603e03f81e40f807902300b32914d200a6007c9f2afa51cea0031b70,0x1dad00000f800c019609802f606a51521e9472af9b0d1e80016c8,0x360fca9e50ad90018a3d4e270513a8b074be26213e0,0x360f00000f8018035c01cb0003b94d9834b4a63bb71db452926fd2c9db0cffa581329,0xd83f016067033e5530152af9886da26673a800c4b5e8f53df,0x1b07d870071b7200f0082cf92af9604c76cf9b6895e53c328d386964cb1c03d60c,0x10280134094047006011000004100600ec05e02600c008ed09684ca70026b4d3a8,0x1dba655a715611063ee12e480beb4282c802a0b2b0802c802a0b205dd1eef1a0bbf33801c1596a505c02d40300b5db982c81580af,0xd29406202e9e0504c1c4025069837c1b93ba96f4f381a1b76b63e55c0040d306ccfec1b20ac06b5a1b6ea01000c00401580d00564afc1580b500c02d4158010,0xd6c81cb7fb02cd10327f8de02b512770bb77002806264d2eb,0x40a54a0dbd02980a537ba506de6acb687ca080b65a20ee00c03b81e9c05e0283ba5520eeb90e0625bd55f],
[0x41fa0faa3e51f001e05f05783ac15fb7b02b505f70b2d1be1803e6f380d,0x67b3b79a74caa7d03370b03d84c21810307a00601e810307880541e21030064cec02a10399d800f8377219b98418206100,0xcfe00aa061bfeea2401f2de087dca0016003b09ccda5812dbb02cab4007b6c99151932b12ff,0x19fc01540ed7fd092019e9d206708c04600ce12108f4e5c01c003033800c0e611808d80602360a9cac819e55a07003800540e12ad08c03e80d406400d81900ce06400c5c84152115,0x406606b00c5fec0d000f032d97416561d976559b287732b9400465a33d0007d9ea790015007d8165bd439,0x1da7edf01d7733976603a697687ad8cc476ee014968cde657e012,0x66775b3a5c819403005fb44caa6acb687ca080b6b61607ab3003f031329,0xda280d1ad2001816655b80e00ada1ee6395700d000f6d968297fcafe5a52ab,0x65f795309382bee680339a580566cf311c064aa66e172800ecc9b6b7322,0x197d83ea97206b9f45d0728790c0186030031370b9400825a397dab300ce5bd95a,0x101981f403007a00d81dc01e07400a81c402a06e00c018800605cdc2eddc047819,0xee1a71561100c015a9457429abd02ab6800cb0a82ec001615b0a82ec0180bbb458062e6b2e1ab7cbe01594fd95482b2a2b42cb0d02b015e000,0x770393fad4020f71005cdcd6dfc04db7ecc8dcd76fb326,0xee1a5b1b8b970cd5e8155b400182ca63bb8aa4380927a5326995ccae5a212adc4e0e815f2d1057ee265c32e9c07d3f65520aca8ad0b305342ca165a968f9b89,0x770d2d8dc5d107d352f898300a76fc00ab0e806000fb9c00184c2c3b61ddce6e70031b9b968e5766e800c995caae8f734009680301594fda16603c0180439d4606b0534c4,0x771b3279574c9f0372ab9d45a30059327006cfb001bbb100184e6e66018006dcce5a3694acf84da639b9ddc64d9e5a395f993803776395e],
[0x77020000478030118000044ee2ea9d81b955edfc05fb7e0034c9a65732b9934dd32bb3740064cae5a5b9e,0x10296de814c0529bdd28003005fb035cda593695c08546c1dc01807a4bbc0060eec0683ba6c347aa43cbae55f55f,0x20fd07d51f001809505783ac15e0b2044820c0012d30316e6b2cf616a20d46c019327977d4570332ab,0x396100c0196e5b367f40d46c031616a208062c2600c086003371c00ccb065832c0103001840e5d7c1b9b0cb240301060064b872c0100,0x396202aedbf2f738c09fe5eee5a03aab650e7d0213c04a04f32f74df01acb027d803ab48cb06ade10f9f4ee7c1ca018072d05c075811db14c1c27956fdb0cdb427813c993cffb2d145b,0x396202a822ed0601803380cc0d600c09200300cf3109b3819ead92e1033cbe023c11e00c04625f130601c518c03c0679f64b8688201802f046274d3a6995019c1532a99954d276c53c908c4aa4177b649c4da380675b79574ab655d2f3,0x1050819c13c03a006026e6860b2046001f73e06ea515d0a5c368c01dd18f021441954cd5c067b8fa3d4e265a32c0,0x34cccb1caa357538c0a753b303607f03fcaa429614b964caa428b2a90505cbe9be03ef33eaf27d81480a2cb032992ab9c4e5fa62134700c050a68f39297481e773bb90,0x65760a703fda201d608fca44b4c0e3b9101556da75168c020806302180d9b3edc25f0003,0x3617006026c000095b4480600e9606b9b4b26c57463a8d806302180d9b0ed7a5f1496,0x663d95309382bee696c897c000e89595bab64c1808f4630036e4a6af310a31caba5a53ec,0xcc780000a7006027b5a545b96001eb29b30696954f3037682013e59e6dbbc89b9812a581b949ba5a0b2953fe9886e4e7312a9,0x6e86079033819e7d1741a6fd4f2b6d96700c56d409b618dc94bae5af80901980026e750b,0xcc7ac380a10006e5b01c07db3e4abf2d335796380ab72b5b6cb3d456d18050a31d1767d9b92a1cce1a5933869a651eb01d5b7,0x82e416c0b3058003015a000055003014800004c024810c0180406e6b6fe05398e801a5a395f,0xcc3b743812dd06e5e5ed2c0],
[0x1ad3e04e9e40bb05d8012574001025ee8298f311a56cb9c09d2c0,0xda5a57c015a78ee8ad1f2e9025813809c015,0x40a80fa024056809c0c500a855002b78d093e694097b97ac8ee8c0a32d2,0x3b7c0aa5e8402a07fa0b4ba003164f022cfff746015,0x396a062caea58d2deb9b8116b234ad9554ba003164f,0x658c01303c85682b5ba496355de57f61295481525532d0,0xee96e4d2c6a045cdc08b3ff9904aa6aef2aa,0x81501a8054068815019c0150658060190015061005417e04bdd06e5f74d320,0xcdbf0975b8093d0de94e160093d64000f2e7015612e6916d7b6beec800f2e99736e4e5bc039,0x373895481feb7007f9694f442d207fac8058e7c12bfcb601fe716057b6bcd1c03016600c059a55216396952925ce079,0x661c01506e80601b532f95482ff74f2dea2f4b9e7c12bf0154aa6c3f6d7b6bcdfa8fb2d2,0x6e4403d95d53c81760bb0024aeb0b60c2dd3eea33274a495f80fe69b2d2,0x1b4b4afa5520c5ba205b2bbd96d9554c8a64403f0214b0257e03f95f815c0af348,0x3b66045caf82f00549f465bc07fbaacb785ca667ba90b780567d196e00ae6ea5cdbb3adc4afed3186b,0x107483ead2203f07300542a8015bc6836803185b0646052e4b319c0ad1f40b5699,0x39e404d52842a97a100a837769c0cbadc00fe5a54a4ce74d56a396979b6d2925ce000],
[0xe5a81cd2ba9634aa419c0159916ed27a3355cb6e64c07e0429604d340b5d4795f815c0af348,0x32c604a0268128094c01cb1a95dbb496f4eac031ba8b4bda6686f2de,0x3ba5b934b1a55203f954d2930732e79f053ce723697974d2bacf573a,0x72d40e99b64ac3d660d4a575ce70d73ffa8e4dfb2e12e9a5759ead312bf,0x20fb07c00601ea03f07900541de01807600541c60150704aa41afba7dda60e3751993,0x197dd866647bc905feeaf2e369aadc81be7312c0,0x35b2a3f51028fdbb60565cef7920c29f04e925a35bea70d81e5b92d2,0x19b7d93f75dad300aee8e5cd2c0,0x19ce812c02b444adfd5dc20f509ddc65ce7013d2968857776fec9,0x1c0ecb92d37607cb8cb0774551d9e94b06c52075b14cf82d3d2e8cba4e12c520c5,0x703b2e8adee0780a9620027d8b28fe0549aa000c30215db5486125b40030c08576d3e054,0x1b10844021b73d96d042815369cb4dccce58397199865d670962903afacf77369e,0x703faec00c60727c1bb8975ee8ab7d3ec08665d81e210399d84272ec04bac2cc9eac12b0,0x655137c025e5df7752db02581ca67a0a9,0x103c03e809015a08c845a5f3820001849c097aec00c6073d660c89f06ee25d7334adf6066aee075b14eeee7c1398,0x1a30013ab8397fba2d46009f3809e94c72583bbcae061280de0a9],
[0x76f817eaf001fc23e0a9b4e6f6f7940cbb03dd16e8d975e1881e360c0789fd57080de003,0x81e37e215a03d84327835e001d013a5bd980ce75d16ad35be99801e360d3faae100540de003,0x1b0b845821b56799dcab6d36018ded81e3757745ba365d78632e803c6ef6649757,0xcb1277611908850c65d15bdc0f65dc0a9620a8f6f2e83a078dde81c80312c1,0x331e0ad01e42b415d9dd4b100a807e02a66000f0066b1483467c1bbe00f60865a564f03c01e2aef2dc,0xeefec292c49744cf3093bca06a4f82b5b341b4d56fa9c32d202a01e281007802a01d4031330,0x40f013103c04b825612809284882381130018410006101de4835f757971b4d65d69c2018,0x339dc25d33b78190b06d5336d43ee6cbccb4405584ba00cb466532da9b6e37b0b351fa7a4bde5d6039,0x3bc299381fed45327c118377cce16903fcb06c0f4f603f800c28531cdc660aa55218dde0cb7a6e8079,0x1a304c9c075982a2f6652e8934db5080ea5b9bc495580ea80337498200da64d7560c98056e8fbc3968cf2659782b,0x65f613d09d04df798101b516f141c19849c26f1266198396880da64db7d,0x35b2a2dd1028fdbb6cc2ef702096a2de2838e7c1bcda914c9a7092d2,0x1de7841f02998698ce05779d748,0x339d954842a99dbc0c85851a99bbd0cbcef3732b881c2cd88e5d3307,0x381d9724c9c21b329b7505b2582033995ef7a5812dedeedd600313849594fb007e0e6,0x703b3270885d6260597e994d2a71ea16c96e007b7a4000def4b4b773bdd03d86040f759d0cb50268132d10c0d0265572b2a04d026607758],
[0x6c4214f0a65cf65b4149dee044ed45521a426066661987def4b03773bdd,0xe07e552116c1c81766f3329de8571a553380995e6565d210c00c6e38031560ba4f06c2072e9cbb01ec0852a999366f25832b29f6040e5532b0,0x1de9846699dbdfab55ad407f2c096f520e5a363ca20ccae9ef2c0a0ae0926a374a03d810a5533ec9924b025a32b2b754bcc0312ad,0xef8411608b95405e00f13e8cb7eea81fbf04df06f532160e9a84e5bc2e5f04dd485bf7e4000a20d3df3f782cb9e5d2a5a54ce960542704b2d1b4c5bab0d32f3,0x215b07d5a442b015597ce080006137954847299d97a02ecde72160ec9604ca7729746954ef3732b37903acde77ab2c0a1b800e5d3398,0xd18264e11fcc1662a8c93cbba260bad4382d968cc9f30f2bb9ba660e7a1747de1e62406d523,0xcaef80f4a10bf5780274161dee048ad45327c1183bc031326ba300ce795522de0d70806d2ab,0x77e72a80bc01e27d019f07d00577c4003996e62e83598b0b94c7274819c0ce6fc800144195dd00667b3e8deb4b4eb8184a01b4f26c0f302aa6ebb3782078040dbaa9fd2f3,0x10b383e800609403d84327835e009ecc9c24b982a2f6652e8934d9934b7264e0339e56f4b3073d00424d3666134d998005406d2c1,0xd85c2aa14cab3ccee55b3270944ca400756a96f4c9ae8c033995d48aeb1607992006258352b,0xcb127761580a7d0c664e12bbac4c0b2fd329a54caaead5758c4a4c9a5b932700f6f48001522b5500fe553330cde4cc25652c1,0x331e04a026812815da2dcb12d4598002e806007e0f59f06efb30f522975d71a581bd8,0x777f6149620062731bf401f83e26672c0e18d1066574019604aac07f42a04201d77892ab,0x331e0b381e42b7830cb456b400613101f80ff3054a49d960be5a403f07dcf8373d69a99a00ce6e94b0995d0065a52c103c00fe6052aa03482100ebc0899801e01032c1,0x10bc85d80061730b805b42d41640af0548006143001850264e13401f816b78a0fecc25a6b30f522,0x3be5008068b76d449dfa800c11598d003711c03d33ab51d6de6752d1046800c1213d2],
[0x3be89cc001ac4183b955ef9e55745d982068ae9b74daf00696e9b733ba6d32e6e8079968d46026dbe6a2ecdfa6232c19555d3776395e,0x77ca0930c1001816539800358830772ab9bf4bd2c4bbe7955d17657f4e1a3f821f065832b45cdd000d384046cb44121832,0x399a9726642e99996ac3d5e43512abcccce5c00c00ca2e800ed473a401cefa674809300f02367a545d,0xe096c420960c45cf7079bf5ac3807aa3bbeacccce5c00c00cb525176d46003,0x1df5dd6a9d96ab9a0800c14775ac18853aeb599800f4c1014175a9964c103621aebad701e58332c9bf007a60807fbad4eda5a34f69934e92b3e142df34c737ed31c,0xefde5692b39c0558812d6a4a25ccd031a0e8ab4801a74806cac3ccb26759a80744bac12c072b13007826d626df60078267bec0c68258049626,0x104b064657618eccd85f83041a2cdeefe331e09697a825b88f44bb174cd000c00399601b0001bedac3ccb2675999,0x65e76170030622d13bf8ba65d6412d74bac3cbd412dc4799d58bb0673a401ccbd6ac532c996001a658003,0xd0a77ddbf9a4050ec000096ba5e63412c018a2ee0d270162cc19800e6596ab9aa547b0672d1,0x1979cc7812618e00305768b7326b55cd06ea183b968825a6fd74fdfb4c137cf8329964afee9d33404b4c9a7492d1a3f824f065330,0x21b40744c783380790b7e0c255bbf89b75202d5775904b0092b0f98d04b4c9c00d834ab4e0ce6e943b03651768972ab,0x40b60e802d80ea5e60930c8801b72d84c9c0558812d34cac3ccd2d4983499a00cf7d5833e3082580e532ca4001b000144b0064e5f7f4096,0x82583460330d006743340960cb824c3280060c586142ffbf5001822b31a006e23807ad4762e99a021e7a4003,0x1ad3864c0758130c9858e9893c796070266dbbfb99981525812aa95c80541334a4,0x3405a265d4aacbbfdaef4e9ac0bb05,0x76e9b6e00c6e12e4999dbc682ec3740150dd58f400f99dbc68152cf53b09d802668fa043c14d3131281ac],
[0x3b8d051808838134b0e04dc00301a20b1858c2a37a1eb106882c60150b186f42c600de98858e5f3b67e054aec132079048806012207f974858c2c72f9,0xeffb26a013011007c0273330a8cb782a2013a794aa82a333300105443874d2dabcac013383e960001002db4a00202640092c000264329e400400accbc02b345,0x6e457fb0daec883640180d7d59b2872a99b84cceb9c0c2cd4cafe641333002cccc0a967a9d84ec013345e,0xdc8e9d12bef9160da55335b062cd165a12e9ba44af37fe09997fd428132015,0x32fc985dff6b5763c0e4807ab8815aec14d6c2b53209b6f00038d2a90ad4bfc0360999b6cae68bd2ff,0x827f37412700d86f81321bb009055035f8deba9f0266b60c8ccfdd20139379,0x3b4fb4405503641630095d4f33936d9b84aa66b60cba0f007a5bc014ba44c465812aa,0xcc3802566d0ddccbe5818369916fefe760ce9a2d29c02e018e00d0c81332ffed10270132015,0xcc3802566d0df06d42a32b096953e003d5c4009760a6da012f9d834664001800d4db657334b04cdd225732aa,0x19876e872854f800f4f6a6aa01b957e0f6e6583500c4c47e8801da1965f6581322,0x198765af2a9c1d954dd6f07b5b0c1acb001a9f440104b480372c0a26807a5d3408,0x827c3a00180e6806c3940990e380483880180e086e03532c0e04cdb77f7f3b06bfd10046018,0x1ad3864f28a1930b1d313c6e1a9e2482973220a2b564abc0732f8,0xec84359800a51cac800f2af9b0e0ff28c1b7,0x35aedb7006035f6adb3d825af1b8deb1e82ec0000bbdb6d6a2f1a0a59a9cf401452b2a19cb26c31c03b0d54569892b297780a40001d9,0x380800c06cad5b2c004b75882c60180b1de840001bd000701001a02c00680602c601505280876c16b801e4cbacda09100002466cf2c9ab670102c7947],
[0x1dae80003be0000ee0060371c499e7e6801c7b70017809a7a00a59a9cf401452b2a19cb26af52af,0x40ab4e895f0060377606a67839aa2b2c0a8adab2c1d9a1,0x372edb7f1f6b74094e3eccd7dcc1cc961825a5bdc0b9a84b038160189734de66b000ca2d4b0014536d,0x76cd683af9827c1f400c0b780f337403c05405d40300fa97c4b0f75202acdd03a76740fa957caa7818039a6b4aba8673789a9807814b742,0x21eb07d07a024e03c0f280002a81dcad453483836adb3dd33c1d92c9b0c6846a2a039,0x6c3dabaadd5cbe58172f04b4b7b57936701f4b4b2980009ac000334796c96059b42cdb90,0x65761f1ccd85503bfc04a690712d5b2c0a6783be63a04197c7036763769,0x32c69a1879704c1c7c204b02e7d4cf0794bb4089f4ab074b0e5e332e,0x19636e872852e598d6d42e7c0960154d6408f5cda6fcd60144018,0xcb180001f100c07a007a19396007365cb2c001e61366b5379c91825a86e0f5d9d012a553c0e9ac4b481452a9,0x774b954fa54be272739307c4d6409b4f9972ed400420a5,0xcb1a6861ebdb9027c3a12aea19fd2b81f2af9695cfa65802aa1c03ee6b2050960613a867842954cd4c03c0a5,0x110188003fa1fa01e07dc0001f400007b83c41d600c074f8934cf07f4ea00a6018,0xf04c3261d2e09510308c007e08e13f821dc2c864ec001f30f,0x3c15c23d2c41c402506f83703bc0180e7cb7839e1dee094b5439e0180e782a40661d80ef076255bc140ec02a43c201806b02b03bc0180ed873e5d81d8,0x1e0983943a401b10651001501c000c525006730fae75abb82ddc2ef14ec001f30f],
[0x1ae3cafa61001807b8062fe18489d8840f767c01b57cab001f437,0x662b3ea9f5003c42417b0f382f817d417c27e112559848988cec4067699,0x73c81eab44079c38018d96fe13e573322c244d6e645c1e,0x211508ad3ac3db66d1095a26581481991612261fc01b57d13c01e015,0x78301d8b3685ec4181cf956e13e903c170334c465593790544ae66db3b0,0x87c03e131e0e907a824e17b0e9074a55b34c00f4ae66353b19564c8a6233b0e0b4b4a6b1322,0x41f41f09f40456a59822e09f052d5f8ae00c520a6456ae988cab264544d00f4b4b348015,0x406622400c088403621e007886c15021800c085441e209c27f043091c16,0x66d936ce0f801f82362f104f066a4a0a89884d5c04334c00c02bac7db50,0xee36c5e1c0b1400603f21f6ba14c4034400c0d1003031b45700f758831bc99b6380003e60000c6800001bc9900653d801813301084cc02b34cdb0000026d6b098a4fe655f39ce06cab25f018d054063655f305,0x77ca000116800017d62f107f066ae1386955caf334005d964e10a8b985cbd84d300673d005751eb0852a9,0x35c795f4c22c5e212e1a5d7a5da103b03040e58156b96759f335556c,0xcc5704b3ea00608cc2f61e705f02fa69362f10add76ebd3599834bbc019c20,0x1959d87be9babaa766ae80301ea9e6ce3029d4ec00c07e43f8018b97cb02b932ded5e4abf72794c0004cfa63596cdced0ae63566d0a14e4a7f3b90,0x195dcaec47399b0f388b431b349b178862c512f8a92dd7a63b56c9ce7036559446,0x32f3b0b8000467689b17886f8692f8a975d7b6a12ceb3e4b0e6cf306],
[0x104a02537dc17bb9a4f3655d30f98d50d00313dcae480ab0ffc1ea6fcd6015c018,0x65e731e00008e403017b072864e5d3373055cb039662219e6edc661f84d9ad5d225ae003988cb000bb350a977086635c0e9ac4b4815d2a9,0x1e0c06730a1b96956d4b679b310e07caa67b9c2202ecd665d384e976d2c806601e,0x40b60fa02d82525e7343c18016e5a603311261465f157000f57226b336dcd5e10b847496,0x1006092c066248122890801823f00008f000023611808aac5e227e0cd5c2ebd87f,0xd6c832603aa3f510308d414dc47097848209c2906a685756e9aa4b4668a00304e000c05b2eb,0x68a144c019cb3b3a1685a4a525272e1ac968d05282a018cd6cbeb84c007,0x1dba56bc068018dc24b3aa2d4fab4282ca9f59aed1306be8f6018cce82ef0401ba00186e800f61dcce82ee64e056dcdd5ba5a52d1a9454a013800398d51ee58012d0565a941700ac96002b00312b502180600876a500c531015801895ada965d6254,0x1df47d341be0330ff81ee64f57b01987030a41b2993868a8afc99af04fec34574dbb0800f84f733e4ccb46d299bf98e4dd29ec00309b6e3006731a03fe6bed66036b194c6aec395e,0x6569c2b02a800c1be07b9674cd669406f97d4b026253b19d88040326193e1561500219b1102864f363854bb1064eadd3270394b06a5150bce04c4805b2ebe14864288a0ac058e6c01580a895adcc264f762056064f851c35,0x6ec976301280601a60df9c003700f79b2001834ea5e20c960026436b42bce8cc9aed59d1968cc4a7f605900c4fec4112cb954e156a5538de164b001580d6a16034c0360ac03d810f0bb6b3b59806c15997e0684fef03542c956caac162060,0x6b640e501d02c44c144012e89684af61a975f0b664f57b99a800c0df5cbe1b083f0a41b8a15ce037b0104cd7cd066e8099a334b440b92a9968827f0740729c254a00432d104e4b4405b326,0xe6d306f634a6b4d6c20f3459ffd20a6459b3,0x785f95acf370ba9f7c38a226baf36e018d13099a99b9b60855d940259b5ae6505f86f623,0x1ccd4b93e4575fae88436a636b9bb5cb4a5ff42b9c0027c13335405880e65fe0a804cf1281321bb,0x7335f229a6027013344dae900781639b8bafcab2ae539808854c78612abb5c81501692d2a714c928573a40c0f0e413959d0cb01c82ba0540c200e43096ba9c0cda786007b0c0d026607c30],
[0xcb6ac4226f1365cf44d32d3e12f092730113c36d8d6ed72d297fd616856003,0x1c9c6de69f72c0e59884b897335cdb045aecb6b902fcb00218018ba483d0031560e02f016e93749e0d840e9afbff01ccbfe61f9bce25040e5532b0,0xd3f009f4b804e003f3cdc4c98967072ae099a970466a160120018270031636b5de0926a3473a6b82737ff2b29e44ec66492c0e254bcc0312ad,0xcb82617683ad5d2e03939e69ac056ad73c3c960567744c1bea66e6d82b4012cdacc1e581623954871a55215ae174c8a5b52d295ccc9b2d12ff,0x1b1b822c05d5f30bc00cc1f52cedd554581fbf04df06f50230018dea4c0e72e09f96d52e37e350bcc460b2d3b4f4a2fd1ce55344f04f80ce581509c12f18f0d32f3,0x89fb37412700d89ec4f0275982895c00f2c0cad679b85d4fbe1c72cc42bc4bd13070787b9b608e5d940256350314ba413e01805a4ba6e652c0deacb026b0003,0xd22ab57c2db59670ed93c3f9614e4b38544f987e15eba211fa98d0630ad78e0c3ddeaecd571cd870fa9f3c2c,0xcaec0e407fb4405f84b418d1424b4f84a03310c61483894b89cc048b0da003038d2e2634072ab8dacc06d2ac04ccec405a003,0xcb828c52a8ad5e1b841c0b79aa670ed9220b105e7081501d8960615eba215aa5d615af1d467954882c417638a7cf0b25521c6956082e5ff4b4ce94ab2d6730f9a2cc9a55b2c2,0x65c146205405e02f00b707d4b38151be203970ff89a0a807d4c6b0be033df88182b3f82cdeb4b4ed920a904fe6c33a75c0016cb4e5f52c095bdb6015134c98d718f1052f3,0x228d07d01c80740b114502dc21936912e864e857c2db59520ad93c3fe20d8ca89f30f9d8cc3eba2125a98d062c6578e019cc3ed932fa058e6c273209996153e405b2ab,0x667761713a89b2d13a3abaf80cc43763098d574425153198901d00319c404ccd529692ffc374c900314ba,0x1956cb12a7a278137cad74740b7019e75256f5d2e2166e2b9553305bce4ec654f8b186752ed801e9cc04aea639d4955cc481380189ae027f3a95d295bcaca573c4e95be6f256f2ab,0x32fb14501e44f615d130034255bbbbc2f02de6a95ca037d4bc43d2c004c872b38a12e04ccf0c0ef2d297d4bfe9692acb59dace9c5765,0x32fbb0cefe70bc0b7abdcc6ac6352f11080629c40990e6d0af3cfc4303d7d465f4072a1581cb8fe072,0x65f60fac115d06d65354b58cc4a5534e204c87436d2003098f10c0fb2c0a27827c133533a6b82d003177b],
[0x197d8a340f227ec186eee6992b79aa4bd6a9f44f03901bc15009f9c9cc4a6992d2a71513685734cae301e013f48899a54be581c41a26cade55934ca6bcaa69af2ab,0x22a214f81c85380b114c8a585262901438a044e4263128cd5337dc24113e1483a79c509a710c100018,0x66d9c1fa0a51266d9c809c04b0417a00305d57d65d7c44e278086971858,0x6b65c1fa0a51240e4251e3288ab8a61d6a5d824c5500720304cdf0c73e2,0x3460c31672a9afe000605bac06761b04b58330de0960d5f1565f34649f671125abc4fcc8caec0675019e786ac06620297651165d8096a4a810e5d947400a82ea59602110100904059c9,0x32fb15754a6647c809e7f15418768b9f6711389e021a5c616012d3cf,0x77ef2b1e3301eea3b3fadfd4c10345457bb0d78384f733a2bce12a30136df35a7ac80033e2b068834403300acb06555761968d4a40492d5,0x3c2ba31589657e010cd8864c1a02050c9e6c70a97620c9ccc00f750205d000f3fb2ce9ef732a621327bb170a43212b5b984c12ec40ac0c9f0a29080c3101005785385d,0x399715b8ad00420b29b671980f7870019cfeb7f52bfb55d38412d2d1061cb4404386405ecb441752d10155a7ac812d503652e38ad3cf,0x1dc1095339b770f4d00627881d9a15801a9ef34a97e8062829c57ce654d27939cb,0x1ad756bc06801812be7569b1494ada0062c2b44e0ee00601640a80594be000c0bbb0e806000f82000002eec3a0a8003e08255e08904180637375879a9caa78b17a2976cbf68f72a99b384b701f4fddb9f00c000043a2302b25f14c4a1600e4159b7300002300002bd,0x1a66549000625ae2d08b696003c0ef80e43041a2bb0e744079c2704780368af58715a54600e559f09b00e69ed9d601b52c265dc590c6d15f0e3314,0x1e15815400625de2d4bb406d2ab9b5f16e625866985024c02163fb1fe744000205b1f82a03260000c9800f0a80100000042c7f58715b8abb37fc5895959078b202497ece7040585da22e17701fc03c2ed75aec542c0c9e06b01f30a,0xee0458c2c31606dec4c7c5a9b5e1c6ca0230a5800f03c54bb0c285fc006081e2e050e8672fda9e00d8124086aa7024c5742b1cdff1625652e101200925fb2af,0xe0778bd754978f19e565c5dcf40844001407,0x215db10da827a6039166717b0cf434a9768465e32b2],
[0xf1826c1f5399f675ee7c21710a54ba55f45c9bc4d038bf361cd555b259d2ae,0x1b1080305a573d9a4d426ed7771cebcd425f163a957f1a2681c5f,0x7642266bbe4f3299e1469a85863818039,0xd3f0030269ceaf1ae8c3c6a16c676e98c149c39593aee5c69,0x1e304b900e426cbb70622c7614c9b580005a4000055cc7656532ecee4cdc0781e5,0xf1800e426fb5671b256576e9f14ac812d63b0a7dab256536b9fe677663b2b20c0d144072196a28d14407332e0c0d1468a36ac,0x1b108b845bd73d16d82a40e4272e32862ec76152b5e80005aa000055ccdc59fc6d,0x816c0e005b01d4d0c2ba0430c9816c207354c2054bb8cf804baa4eb80012f1,0x6ee9323fa9e14401963acebcd640193fecec4aa68f5c5f,0x3bd300c09d7080233bbecbe2eea15597682568c610c0006e38031976054558021203908180e66e7c6e99b8b325f13e200c040e55f2b0,0x65dd2c500c09e30e7c7099f00e73fe00cbbecbe27899dea03d0d299e1589f15ddb3d4018b2fcd3bd9348bcf4cbc69659fe9e24eba5533e2b37f1be7c52ad,0x1df0822005d691e3ecb3803013fe3eccd7dcc1ccb5cceb403013c04a04f2606127ace80f00301e8a66d85b816000cdacb4c1ca127093d05c12951fa7a703b09b2da95484f02780180304b4b2d145b,0xef8411602eaf989f81f400c0b780e41f540705405d40300faa234f881fa00007ecc0c1f559d08c4c0f8d41ebced80182de02acdd056f0e40fd981ccf67d167f96980028e7c69a6b620f0852da954e0966a7c71954cab655f2f3,0x45ec0fa179849c5e02ed98a0b031bc281ceaf1ac46dc730f771c82bd87204c518e55e2eaa3182ae5f13c4173cbe28692b2,0x6bae0721425dbeeef36bcf05afb9039df0b0ccde60b36b9ad6212c85c74,0xf1d6807f4d03901fe65c0180a700e40fe239954dcbc0781f100c063a5d607fe0380f00060a700c00d80014ec00001fe65d92301266fc18d347039050a7253f998e561406d347],
[0x32bb17fe66c2fc2c30c68bf0152072143ddbc479c530fa00e432963b0b24cb815536be414cba55f3ef,0xefced2207201d4cb803013f01c80ea5872d2a14d1a03981cce2dcaa412997b9b3ce4c1272eb01d000c129650e2dcbe030fa1307287303992df01d02a6c852df97780925973b1992677a6f177da31cc480c1354957cab6b9b45b,0x19704fc6569862ce5535fc000c0b7580cec36096b0661be5560fa975f1df40177ee3b540679e00307d4aaef1f9e1019816e5d92ab97602581533eba3a008660f3729c100541752cb,0xf1e256817807d067c1f401edf1030265b98b010d02f7e40180304b3adb0024bbf4dcc03c19ccc5d463059bd6054800e6ac02a983e78c1740a99c0025806754d019cd300433049a6027e9fd2f3,0x77e60720bc0a341f403c0cf80e41f55d4961e6326280faa104daf3c00000ce02a01f553ee4080cc33809307d01c82cf337982cdae6b582c96f866415346896fd90b8e932495650ce5659d295780cc06d2af9560c2c611c71957cab65592f3,0x230e07d0c140740c9086506458c1930390a42edf2edbbf80da5872b2b5f00e66159df0b561c806d35abbf81ca5da03c95953640492c3,0xd85e5e6000166559f8bd754b37d4bb8cfa11,0x36171768b7ad12072149ddb847f46898e865ec7616d9b582b666f32ecee0c5266e000,0x19624ea45e02e195a81c852d6ace364f127680c99f1720c0e533701e5afc12d63b0b85ab38f32f195900f25e203c97880f2cdf66f,0x3beedfcdaf666e242bb687ea97619a040daf416000006301ca65d46805580000c0072,0xcc7860a2ff17985741ca193ac28a738f53c4e4dd94048b44797c00f03fb4630cede002e603caa702ce6a80c6ac2e77a55fa3a055cbe2683354,0xdd0eb87538ba0800c17b86104b4aac0559c6975f1df451c76c2c4aaef1e0c3b45d47412c03303600cea0151d,0x3743b656f82e8380a9c9f21a55336799a81d790b4b2c2752d4042033,0x1ddfdd06ba936b99b81caeda200a5d81c82ed6bd05b51a018d6bd1930000646093,0x197d8c22a535389b672031ebc77d1471db0b13cfe2a830c00750b,0xcc78617529a9c4db25574d799651340060bd9a6672266934cb4c57d403d860e30e78a5ea02101ce8a2efc033c2c4af279f781061d8ba69932c9a64bd2698033a8000aa55734c],
[0x1c3bcab6ae7f53bb8cba790d63eb1d675f90b373,0x663d314956d0676e54d7b3e703e6dbc869fe0032c7401e9bd50e00ebc85c20cab258f378ba100cc04334c,0x198f0c380f22f6c184c9054429fa19cac80e54bb01b00da6d7337019892255e072bb6880e9760330d00206c76179b5e82e4001324019831a8676bf01980d866a3329578cbc659c71,0x23381948c8063a31a18b8c446042f91720b24556072152f19449dc5310352ec34d63b0be5af4178000,0x3644a2908681dc10fbc84ad664f2aecd94f0e55d327bbb0032b8d2c1,0x110d5912c880cd9f9806019977c99f5362ae0096975e7ac67c018,0x33f49f9e03819f4b8067e0ec03008de0f4bbe625c9c99655ca7d9f55,0xf2279112b5a3e4c9e5659b297ecd5f3fb7760124fb266194fa7b800c67d94f,0x6f0601806783480735d5a6c55c30213c39578d1c000344e398d0680f434,0x6f0b2aab6052f01ab2e702f6d94150220000542a5bd78499bcabe5a0000cf6cab012f2c2,0xf1d72c760d9554af663331d98ccc76a155c19554c5263b646a6c80567392f9,0xcf9c00035000a8d36575878b6052f01ab2d0cf74eaf3dd50a96f5e1266f2af,0x1c3d722c151879970ced069b5e19ba017a5a2220968de4a7017a3995de479152cb9a4e7b67920b295582ee5572ac,0xd00814d60db23d1900bbc9e9d402a028b32b9da0d439222230a2ce03921c9de477236739c8c,0x1b538d6402a356cf8cad6c8f8869896d4793d87bd9dcd6a6573b41a9d7869c3504019de8e657791,0x35c79eb61f01bc0db],
[0x3787a298d7e78f87c,0x1e4fd5b40bd75502f03633e4015,0x6f1035f02f5d540bdc93aec8d9760b2c0,0x6c1f2b09c58da265e36296867cf926015,0x7941c94,0x35391afe0a06dc0db,0x73e94531b8cf1c6c5828,0x39f5bc4cd8a5540de,0x387e018cfdf0b40e4,0x400237ae508ddc00385a,0x353f9eb011672c0e4,0x4002380e50cf1c08a0d8,0xf28a55556d07381780bd887,0x73ec35f00a8ddc02a0e102f017b12a05b9550e1b60b2c0,0x1bff8e2702436200a8e0e57e37d00a838674bc97,0x1e660e1808436e9550d9796a160bc564ded872aa],
[0x1e4c0e240843719998da26538380b05e2b26e015a8e4dd6ffd9f71c7cca436f2d2,0x1bff8e4b94638c0210dd266636b994cb9eb212f6954cbdaa39ce0,0x353902583867056b5,0x39f8a298e6015821d025800c1c20a8,0x696e398b42810beaf5da00ade4b26f311cb75f13949888aecdad436f2c0,0x794d38b1cf4ad668839b0757d63eaf2d0e52d6400072bf988e5baf89456,0x39f595400d27e20151130dde5d80de,0xcad29b4031065504c02a0f3a3f03cc6f40e4,0x82a474f9fa1d202bf94e0f300a83d81e637d,0x41520afcfd7044007ca8,0x79532a81c003ce72c0e4,0x20a91d867e815f44907b0e0c1e60d8,0x36c503dcafe854386ab683e40bd895,0x67b204b95502c817c39800a8e24748003078017af25889c4b4cd802bcf91db70981772c0,0x1b450ee795604bd76005476793996803da5543ad1cd80547183aa00183c2731caa,0x3d151db4c0b95942a1c7cc6711405e9bad2db4032d5],
[0x1e570ee699d5c596f56d266639e00a8e4a7c16a19ba017a5d77929c062328033d0e56e25e57e3bfc45e0a41772d2,0x6d143c2e55cc9c7794ceae2ed4669b46401fceac1db2de96f4bac02a3a100a8e57309330954d477119522,0x7a652bcd0152f42c1bfdbff00e66eb37e96f4c673ee10295f86de57e0ff,0x37ff1e4680e5792d0b244c825ed5de01ccdd66fd2de,0x696f68595e4b432a0160a0a4afe66603900ad1ef409cb600c02cb1115d9a1506de5540ff,0x3ca69c58f3a56b34499a4af25cfca5990000e57f33301cf2bf96c018,0x67b351d06c5e4e555879a420f3802a3c895fd5e796f2dca0a4baf9614f7975d1ef91589795f840b1160b2955801e8c80ff,0x1b450f5395751d06c5e4fb85c9e00a8416756093bca00547a20151e5cafe70186400c72c29ef69e,0xf2c65f205e003e1e278c01ea74d0da55d2e7,0xcf9e62805e003d4307b5cb2959521e6412af,0x6f0b3edb4200540bc015b1ed8f40bc039b09edb40bc0159905642a7dcb8059657c00f2c9,0x33e7b0e0f839733ede594eba63b3ed00f4c665e32c900acc82b2153e,0xe81a5c7795b3755f25a005e9684e9a584097,0x1e5880547cd2f995d50da6714e09574afeaf92e7,0x74292e30060f9a58f6d9b6c817a5552c70004e9a712097,0xcf9c0183ec08581e6a183e9e5d5b6711b2aa],
[0x713210eb424c8311d2c798482caa7d407,0x661d61c1f9543021dcb29ad4c8311d2f1,0x6ae9540b605b2ef14015,0xd5071016cbbc54aaa74d2aa1fc08a65521b7,0x37ff1fde81e57b4e00064dd6c952e7,0x3574aa04fb47f157d973e822a855069d5cab80bdce0,0x6a833331fdf2f7a91a09a53e2680bda159c608a658fcbc200cdcf9761b7,0x67cf796202681e6663fee5ecb1f6c9d48d04d29f15fa15,0x3541d0b4b5eb212cee5f576c00fa15c584e1b97811195708b32ca1b7,0x33e7bcb102b40fa16a86d092b212cee5f4b9e5afa15,0x3346962d032d8011a98ce7dc45f3b895573340312d0,0x1aa0f33b416232961847711f366a78652e5db31999980033db2bf2084c6e5521b7,0x3c75cb1d83799d2aa9a3f3069e131d9554aef12331dc638002d995dc00c6242d7d2d5,0x33e7000105b2f841395d733a6b139c08be23c02a114a7867ba57f2aec48cc765db2d0,0x798402ba10e83024d31b0918030476000afa05802c12aa,0x3cc2ae3cb8e8373109e303070094560b0058339d309955107002a238],
[0x658d803bc3ce2c83f2baa0dcc4278d348ae6d87c0313ab,0x6919cc3b26cec46be0079efd50c03761f094d0340361b7,0xf31291a0d8212cae803d44800dcec7139489dc18d8803d3df,0x32a89f8cdf33e60de,0x73e9ccf21580101b731b,0x677f37cd0b806e5540de,0xd83e8a6431002685c03731b,0x32eec3ecb1655c0de96b88ee55dcd0a704aa825f50606f04be6bc36595704b08392d0,0x798a4319574dfe5ae42b212e862a0da0da518da255c00706d907e5a1b9102dcf3401812f00610de9641b7,0x65dc0529d7803048938e094d53655411abd25080235366a874aba5773b595552e713a23e00a88fb45223e00a88f80020a89584fb425f416,0xf31087b7a421d734486968e96b90b8851a18a83683671938601cce1a94636b96b836c8452d0,0x32eec3ecb1741d57d06c04a6a892aed1e551026a36eb66cce31012bd,0xdec65ea247963d8f084ba0f95750ba72f2bc0990dc6d9a00c003d0ef70738602d82ca79b545221cab81a41b7,0xf3128d600c223543003d386b1e10a341f2aea17007a62142401cce1a5781321ba4b1e877b83,0x1b28cb5398f2bfaa373181ce015,0xd947991799e630386555340aec913002a238],
[0x37faa83d51c0272e7dab805713e013e70e0fa7c1cc9,0x3a19229583e71644fe715e6713c0219c64eac1c2015,0xe8431414561bb86ae666129,0x1c5081867ee0150108de802b892,0x400245bcfa01e48b0004a2b4d146fa015,0x3405027d38269757ea6d8e027be05e9af016edfd2b9,0xcac01b04619f3f3ea72d2bd05bcd2f9c757ea6d8e0e7be0d8,0x1c5151301512bd00d817a57e25097d4b9f9f624d,0x1e7e4f9c02a467c51cbea57b3fd9554ec01b1cd2,0x1970731c15157fa884e5af3000ca06e86a6bc38609491325556d0,0xcb828432e3bcae8f67332bf12e5382ca92d0b298056a66259,0xcd3e58b319b60016e633ccd00c4b9c4bf2aa,0x3cd3962813c4c4015007816c1b13b09564b9ebbc25f,0x3405027d1225a026895509979a9b05,0xf37a8994f89cb90c6ea4425d0d919ef354a31c4916089f3ff003dbb278447995511d802a47397fd3800b72ac23811b66521b7,0xe81aa8157f06c68f6733cfd1fc735400378a],
[0x1d034b16f2b3389554b0ec797841fddbb657e01e96acaa87cd78a116735802a229000e8a80192b002dd1588ff753,0x32e00294aa256204f0117362a112bbe6bfd66577713b29f3925cf4b9c4e88f815023e000e2900020a89584ece5f5416,0xf2c490a07924111f2575728a7c4e5c869752214686c8d579aa518ff81b04649574ffc21d4a81f4d28c71845e22acffc7b5456,0xd5d341846d006110c018437a5e736471f350,0xdb08018470c52cd7a55e25c96180301ff2d7d0ed1ea558259,0xd0165800dbb374ec77fa22c9685982ca9b05,0x34059601246552479db8cd0307332995752939b5a2b9dafd684cb2c798d85069641b7,0x680b3739555b474aba55963cb566332ae96f4eae55da2bc5809ae7db2d7e5e03ff2ca1b7,0x1c4c91f001844600610ead6e413c5304207900fc1c900307c15a81a6925c018494b6d016e55e48e245803255e1b7,0x742954000611ff14b2d7088cb5c803389000cd7b6cb2c3,0x3a14d06120a58f6b79bf4b1c8152d72024b1e90e10b0060fb2db205e0004c6c45943f00608a79b7309a43927687f2c9,0x1977014a5512b10061216a8a43dc58905ab001149daf86f3a4000085cd7a63b5801a80000483a1e11f68780032ed000d3640493b3,0x19f3928c0f24a024d543091000c22480308816b720ce29801840d006101e55c3f5957842c7de1081e583f072a00c1f18f74000353,0x354106dce5ad972d096962b0452018,0x19874be6560018254caea89135d9c74f46785891,0xd5065524a9bce50df411a09b92cb5e555379e5de87c45336d],
[0x330e97ccac00304af95d4aa495979ca1be8234132aa9bcdf1680f2a9a524b5e8fb373,0x740d454aa46882b9c4a9e72cb404596db114dd4edb605bfadcac25a4001,0x32fea2a73774419c1a974afec7b8de116735beb4001d15003256005b97d4ac25bc007,0x379d00a92e00304b5d10e882b9c4ace72e706a5dce6,0xe8528a801825addc79d04afc3dda579cf73e1160003445309057cbe276779b01ccbe25f179b,0xcb828a801825c6144019ce9a1a579f2972ed9b9d6a316143ffad736e613534000de6c07356f,0x330eb0e13040004bec4912eeee3ce825961eec5600ce74d0d39cf4b5,0xcd128a5c89cf65f725eb63ca12521f41f2bca86d09257813e075558a5af2bd,0x35e896282c80b76c0979f3aa7a3a2b,0xcb6660000f02d803e7fa015,0xdb4b9bb685b084af3151397c4e4aba913d16b9f4ca073159ea0a4c441b04cd00a932b4ab888aa1f38ed8c1b7,0x443b575cfce2c89a12b59cb836e72e01e9574af3151397c4e4aba913d16b9f73ae55d768ab902de5aa0d81cdd67a669311,0x1bd8934255da23b25d2fa78948e9da677403c3ce07e0e7a565414c39f1e6a060b2984cf8a9172af9cd003255e1b7,0xf29addc4d6bee134e55c4c7a4b592e97d3c4a474ed33bb2c7e764b3a56547a00f0f441f83a1978cbf4019c79,0x668947c087f22256b2a9c06ce1a64f31a99acf0eafb32796bd9866e9757,0xcab41ca0af98f73b69ab2b599393732b93ecbab4fb2a9d38c955dd525572d7dae4fb25a3757],
[0x668945210e83b821f790bcf73deee33619a80032947350,0xf2279100af9eaf3de6717679e60032bcf3500120062b6a4e2a15d79e6b3327,0x198fe8b67ab366a70003eaf814ad1ee89657f2b80a5047421740ccc94f7823ba1795c4f7a6bc147d124aa801f7a5,0x197dde7c049cee27462a406d4dc08ed542a8562b98304239fc0ed9cd009023b306,0x3549bcb4f567da14aa86caaaa852aed174aaa70d424b30e8ba5a12ae,0x6a937969eacfb670da3e95768bb15f424b30e8ba5a12ae,0x745e05298b5e56734015abe4aa821f4e095702a272c3e695fd84e82a015cd6d52a5aa0bb,0x331f00a93d27173d5a1b4e6b9fa14ab76cafc1b12aaabe4b42dda0a89cb0fa66ea015,0x33f80294c580184f4e78800021fcf01f64ff2db3a3eb09f3be6933a6964d38e55e0bb,0x79fe4fa085de939dc4f7a8693c65ae4eee78e18f9e03ef9fe5b669d2024,0x3a3006dce5ad972aae795e982bb3c2254cb6a66615d96f4c042252d3b9e505c171307,0xd22a57b5c1996db2f46201513b89d28352aa03ccaaf7792db0c8669b0d32ec,0x65f6503b65140259551006c015257b35503c612687414ad83695b27214a9dc5442ece078d1912b00313550a55d9eb5a060b6a4eca7f52de,0xe8c2552500bce00567fd357b7674027a38abd1992be6e32c09b980e66e33049ff4eca5d364ea7adbf28012c09a753f68e736a,0x1a454ccca0733899983633152aae8bce3b47d37e9a468027714b213d09d26212deb584fe67db2b2e7a525adab2d5b9acccee8f2ec9954dcb34d9a6ce4ccaae4f2cb,0x32fb2865b28a13d130a5141adfe0180840423a037b3a3a4c1804e0009a45e9e96535798812cb9ec027abd04225d60279abf3d6557373],
[0x6db9524b605b2e57e0d813ece587f12bf,0x1d1a6202d972bf0595bb672c3fbc705e4a8d800ce7c94481520b800c4edec340bb,0x6d14515a7f4f5710157c95753825a014a9ef4e3a5a16ed9cb0ffa555398,0xdb72a493ed28955f65cfa08aa1541b15e23b13ecb1c803424054576e6eb89a,0x3a349999456c99d01bd9caaba012aa9b9d6d29aa01896b90129bf883e7a00339eb2ab9b9de4b8afd02b6eced4a37865a7ecb2f0520bb,0x32fbbcb147b2b13d59999462c99d01001e06c01942498d93ba55d2aae804aaa6e79fdc00901e9bf883e7a00339eb8b3,0x65f6111b6500aafe407599c4ce29c12aaaa2cccc0553069a4595655d505015659659d2de019842257e00c96800026093ed,0x7469a1696bd64260d2ceb2acb5f4472c7205540c0199aeaedce466092aea0a5bbf1556dd9da84466553e9b7782ca7da007,0xcbeef2c527cac4f5742c00ca120056a1b31b278cdcf47d2ceb2acb5c02b386206d40ea02000aedce46609965,0x19fa042ef493d59b9cab81560ab00600ce79b57db30dea01fe03307f842e58e006a86cd3029a05d95703fc0bb2ae,0x673d40c9b1cafc22562a05c5607a0822f973cab25d9d0300a90425553f5e5a80625d92e7,0xe8d3a0c01896acaa445e232989623e86be9a97c4ed082601899f0307a0b7b2aa74b0e95343500c5052dfa0159a762d33dbd182984bb346b9cb,0x746d963954741abbd347b758054217949964caaa5773b8c91851403151b9da105a5f12f91404fe724954e97ccfb04461450005b327396cc03cf23667d304,0x1b5394da9fc533cf8f4180312d5960741f11f464085e5270f7366c4d4ee0001463a8dced083201899f4df80197b2aa74b0e9538b3,0xd9472c5524d2074666360a8a15113297a0f9,0x3651b3150e716b2cee520032c35685acf113c3572ab07806e8165336994f4228cbcf929e4ab76f61ba],
[0x694b5079e04cc67bfa3709f746a60959e22968dc16a003e84806e5a72de05481d660e01b,0x36de2a14c7a71653fdb550e716b2cea2b742a55d329a32018027dd1a98dcca400759e22acb441e12ab,0xe843a17ca405f11607481aba0b82e25d8129,0x659f4da030832a827b069ef851c27045b1d3800e56b307,0x1054952fa1854805782b28ad53a03c4f7c28e01809c1178754003,0x716c0af97dd2341b1a38a9455441b175208ef43a9b7d0d06c01e269765e95ed4a075b779,0xf43e9c134babf036257210f9f6d36c8c23b09efd0541b18539c7dbfb4832b9,0x3a412aa68e67ab39706c4b781b12ac06c503a697ce395c55fba673eda6d91907673df,0x6847a42a2602a257b3fd1430a3fa69d34a1d119c0bd2bf1280a1a66d54a1448054513d18b2b0a18150250,0xf46efb655a05402bfa212bd00dce5a95014a95f81e276135e9cb52a27fb43aa1d11a8151cea,0x197f5503a252c2a5c577ca01ce5c5c02bf5a5370057eb4a7844b5a3e56425d747ce88806304936a,0xe8bea480a8abff8e256e00ce8ed09adc1533236f47076c12929e523c02b2c2,0x3a2faf15e567353941490a6052a0a814a82a287447095f89705254e0b2a4b42ca6015a998a4815025c,0x339eb7ef4d41712ec95ede2e6332ac9764eac16558195f932802a47398c80625d92f6,0x1e8f4cda899b999db803e71e00f9d84ab01533190594ab65544cd00a91da82f2bf,0xf43e8913d1a3dd3ea78447995589a0165b99dccf4d8171cd405c02e2c34268],
[0x68a0018a26656a785510a68e86cab5c36be1d6d302d61095483609a04b823e671477254829fcaac01f3c396f5052dfa0d89a715bc17162a2b60054ad343c9954bb2a872ac2b3158f1179cb,0x32fe01a4b52c2357f06c4e6a733cfd289735710410f00ad42271d43a23fcafc53610f,0x745f611bcacb3a5552c3a5c5e10a2b6edd0e4aa89e8015087800c1b138c9cb120b1c1613a0a805735b4562bacab65972c0,0x3490b08cc301b12ceb6c735f89a033bc2140f9ab2bb054579021e003a844dce874485a05caaab3e223087f483a3f35696fcbea5a72ec,0x198f95ec0f25782b915827ab4b8a5c003e785510a68e86cabbc3601980540eb3d00a51460a0c0d82abe596761d4904cdda34584f727400cef86075ca7806caa368e06c134c976488ce28ef0a9c545955803e78783a,0x1d180060ac19d5cf473a0a132af9594de2c57444057d37c15f3fc25f6b481500af97c579e66f393a3e0062ee59da97c4b7e70603996980025f1383,0xcfe2a4800c2b1e2a7a4248b97d736477fd4a,0x1b628030acd2c7b2302a052400014c66a891dd1cea5097052400c07fcb5f43b47a9578a4a55825c,0x1a284b0317401598782ca9f537f9e112465a3414c354cda57fd08956f35384c007,0x68a12c02c54aa4adf2aeb2bcd0307332900650e6c359ae96003066fff5c24a4b03729bc8dcf505276b7a9e9b74da5af31b0a08032f539cb,0xd1426e72aa9f6cc1a7db2b2963cb566332d79abe6ba5afa23963925e5af980aede26a8293e99f4ced42253e99d34ed41ff3e99f482ca7da007,0x1ea595cba6e53399bcc1b44763e26b1304935d221ea03f07855371ab4c1a8285900894ca8b1a0b8995590a55e5872c254d416594b,0x1b6e758caeb8a596b84465ae51b9c4cab6d2610fb1f66a893bd1c9a802a053610f,0xcfe3ac6578e9b805666f2d7293cb5ca3d883a43842c0184fa983043f9e04a0a5dcd7aa6f37eb09f3bec854872cb54d67072c9,0x32feeb195eec978b129b678001810b00a8446ac60152864abe5659d2957842c06d69308780002892c39da128f90335e99bd6006b20a8111843c001884b216912615c74,0x197d96700f25992c996079dc57ee9b94e666e00c29694a8a49563290943e5cb6bf08580d89fa4eb98313940184dfb1f13649884a6e910f5c1f83c5a9b8d7255e347],
[0x33dbaa86294019d24003cb0f97131a14f0002634039,0x67cf61c2d1543023b8a5abecbc673800c9904bc65872f1,0x33e39f0d1c348d77005461e73fe5a201ccde2a9734aade02cba4b8bb9e482ca6352cb,0x197dd870b519f19f0d1c348d59296be53eaa13ae9bc5a566b52abcff9694073378aa5cf0ea576e1,0x687b3db96f74a25ebd2796af4985432bf95c691c02a2a1dd303fe7a211d9f6cae28192e6cc9054e818015,0x6e712f9e94589ba4f3a000a8aaa5712bfc5eded002a2a79ffda3e7412f995c4ee2a4f2aa95c054e6cc015,0x3a4808e96c423a5ae95d4b7ba512f5e93cb565719929dc4ae2a032b896804766cda479685a3c1ff3ff,0x34dd968855acb013be948ab65a2159a078528276003,0x3a4b00185580d813b09d851eed4003d2504742b3a49,0xd548b7531e09d96dc2775840ab5963a552f409df4a428f374,0x1df5cbeadc52ea99a16df4993c3bdad09823a003,0x65f60a82e06936dc5394b71cbaa6685bd001d2ea5593c3,0xd3765561789e1e0b66b92d195bf4ae5f52d1ea64bea7080799984ab25a32ac9d0615a5f52d1,0x74e05c6aa9cb06a080189ae4b4656f8c89564b465d56e3968d45a7298be,0x343da7e4bae8e3589a4074bebcbd26150d2a67c3d2e9e0cc0c23a17b08ef4b423a01e08e96badc999201b4efa5578c9150d5a6a4f484a600056aa93779955bf66ef377e9674e3a719920a9cbb26cd2cb,0xd3766399a42e31702a3a01e0c5589ba5e0d8b13047426734cbe30078b6211db1355a454f569cf3ce800d807995c74e41ff6e595c054e9b8003],
[0xcfd006c5cf2e65f1f3485c92e1d476901d2fa6082a25700ffe9de3265ea11d00c4d32f8c01e2da630006d32cab95e07a75a57,0xefdf49dd3ca4bdda65b809300acb04001497,0xd3300b12ccd2774f3195c910a84b7391d39c9558ada86a5d5,0x1eb20000bb0000e9ed2479178caaf0d3842a12dc,0x6f0bd66a5e04742c5d6515e5264b5da4f964d3665cd5d69564d42ad8039,0x1b9c759a6b40a80b14afe59235099416c6b8336698a651e7400a81554d6a6153789f784767393a0,0x330e0001787a81cb9eb352f023b35aaee02974b13781a9cca0b69a4f9c48474b4b31a,0xcd1abb136606c69642bb9cf08d0577b4730a9b4f5466bdd50957cb6a5920a815e526403da4f99bd1f255f2da9d463069b32e69ce753e5da0c99564d42ad8039,0xcacee71366eb483602c5304aaaf68e6b52ac0aa02a26bd2c9955cea3a8601eae0cd9ba852afa1a862b197314ea14e828ed6be9854abe5852af9da04767393a0,0xd6280005eaeb5cad656b366eb483602c5304aaaf68e61539ceb554d258739caee4d7a5932abc3df50c03da4f99bccdecb53a8c60ccdefbb31a,0x34dd968d4602f12ab03ccf86695a500b1062a7776f09b361bede0015caf5386e272b8b2dcdd28192d1,0x454943dd2d00d0549d5300185e34e220e0b2caafa8820bea907627f52b89dc4b042b52d11584b074a220b965858b18405b97657b394f523,0x655a1682f9cc7823a5f008ed61003174608ecd2b4a15eda3975525592f4ac4cc13a4d501b784ee25b92dc,0x3402cc0800e6193e605bd650235d1da07caae8e340fba7059792011deaa97c2996003e4ecfca5a32b8a38caaeb27c8c,0x198f8474bf211dc61cb467cc0b7aca046ba3b5cbd2d81b25872f4989503e5578ccbdad6e41512c10b2de8e5a211deaa97da5d73980664b4423b2eb,0x69f92b19f0f55e9dda46a6c05efaad369eb5f5031895d60b2ccae6942bc957d30023a5cc975ce6023b2af97ecabe8f92eb96d6a2e6934659a4cb7edcd874961cb2e869a5c],
[0x1de1000cbf3d57a7705969605ea2f080002cb2d10af800c6b3a712e7d32f0e20369e5ce8305411da58047663a024bd44b86f50079,0xf560c045ffc61800cbf9d57001ced2f8d6500b2d2c0bda5e498e809335015f001cabcbb635cc389748006120e2e00d806c03c97e8474b572e1,0x19ec85065a016e00185ac440003eacccfc2dd356965cc9e7f7e50,0xdf6cc11a5e0a0e97707016e00185afad9504,0x33d995598226c77b7973dba26e8220960f6168c9a5f96f76128c8144,0xdf6cc1d38bafb182e6c74aa0364bae76da62ac86193b0b2ab,0x32b49f1caaef5a003aa2032657a003af283fc1b17a8cf2f56e609a47b0df56aaf22bf95583627642209d903fefe745896f83fc30e0ffd31d9726e57b6a9380542ca010,0xcfd01fe614eb6cb2a5577ad001d5101932bd001ce581ff2ac07fd3042419e5a60824e8c8171a93caaef680d8bd46797ab7304d23d86e77d2aaeae63801ff2d106c4aac1ff3b2,0xd00a77ba4eb7102a058a2c29ca4c1319d7c8b31f5766252fa094cbe8006235001cec66502b6,0x3d64054186a9220a8e9edb8a72934a9754c1319dd30be4598fabb312,0xd00a77ba4eae7986b1a00150a85c4e5c3312c6782a012732b001cfea96131211acb0e624235e1acbe023a2b6,0x3d640001882922000e9ed73cc3b8d0961d46e6240150a85c4e5c3312976cbea88c093995800e7f5650,0xd527abd6e2064ea96609426001cbaabdf368030000fabb576,0x1eafcda0c4d2cd001cb371a20b198dcaae586003961cc4aa694d8976cbb6635d6e95585065c34840a0caae9b0003,0x3d5f036027e59a06c06481b003009f0588326734003a5e5918031350976cbb66352acbdc01b25e92af06c0483a73da4,0x1eb8cb4716bd70eb786ae55616bc2a75803214459ab4b2e608010],
[0x3d72b19d62e679a379824c1257fa37164000fa134ed9bbd6065be129,0x1b6f18cae5262f9c5d61316b511eb981b25bd4640304c134c800396ade502d72ab,0x19cf634e5f54b39ae02a7ae97689ccd21a5581419ca02a66354269cb04a423b2eca47d5e02e92ac,0x68a0003027837e6b8003c70cbebaee0a830d509adc6003c6703625a260809498bee013c31104f0f1a7445bb35bf8c71d769c6cb7faea010,0xe9c0c77d5e9e1cd700078e197d718fb866269cccff416363297d75dc15061da135b8edc72eae9803625a260b09498d6e01d6c,0x33e30a098eeb198cf31069965f4614af3183a6a02202ec4d6b109d780004b7ebac010,0x6d4e6419f98504c7d58c97698b25da629c33633cc47a65aee4ab0c2f5e6308cb24bb7693,0xf6182017a4165cad70b9d79bd9caaf11d2dc,0xd3f3af6003d33d02b0f3a55a5f0fc8073b8a9cd552c01954ebd102c80182ce00608768ca00c10e80e443b48ba438876a7821d,0x8876aea1039d499281652b5ebdd3bb4e7da501c8fd67c40c9aa5991e5c35bc,0x67c7a74d39e35a991381b5fd147af954b168cb871aa000167000043b465000087407221da45cc7443a00310e8576a7821d,0x33e3d3a5dc017c000c3c80001653c41f900e77152afaa5d2c00077a2059749407335a9e4d8540312cb,0xcbeec38653000194256ba74ac9512a5d600c013dafe56535aa43d96a55f3c41facaca59354ba58000ea5752b,0x33f49d485eaf8e1710bbd1d42efd7e97e8324151a25064e342b252f507fd8f31920ff01ce35e59b342ab94b04073d7d,0x1ec304000f22d1165cad6be1da6ebc800ecb588ec5f5940c8e003,0x19b7803021d5579c4825a57f664a5d80e412da11b8a4aca59375c9d44bc65f12b2],
[0x19874d0ccbf32f006043aaaf3a8a62825a57f88e9d7025b423714978ccdc7eb804,0x19cee9d2ee017ba0cd3228333c432fd147af80d8992e3600018d501c85ea5fb3989594c4a5653373284bae5b40000894d268cb3499c1d22e63a0a9957cb2e565d7f,0x3a6a332e30faf74eeac90422960039331748a5a32b232e69a65fa659ade5352789da732b00e4c9b2fd,0x195457c66f9d8002a05f416fd88,0x7b1466b991d0774d72e8c0f65de5d00030bef713b132d1,0x6de52e3335ce1664e2d19d94eaacfd8dbc6d545c5ae003ec6807a5c344197ed6f25b5415d364dca71fda8,0x3d8a338d7d8cdd3d89815a7a7219c099e5e4ede73d896f4f6257f86400f588a8032ab,0x1b794b8c2e35b7168ceca755da99e0cc4420b51716e8b6bb1b4350018b445a34b097ef63a82b2ad976622271fda8,0x7b14677afb69d65832bcce04cf2f27311ab904165557ae95fce934da0009ba52c264b2ab,0x1ec369980f22d1165df703014e4a0e4bf659b6f4972d2f81a57159d74b3a735558d3b5e8a59b2b2,0x331f0c301e43072ca06d82a34efa560b4638e87c00c0b469debe531898c036e557d8f0c050fa6a58dc9c2836e6698e2001836e5574ff0a0800c01e003,0xf6ae6d0680ec882c65cb2abec801ec23536808d00f292f595ed5046a59d455972d63412d2ab066000c1b76e1a4b05066ae003,0x67ba00cecb81ee5fe2e0963800259d7ba03dd0bad6b2d7c6b69e6992039c6b4c0e5ae03c9c0ce0683601e16d008670b3f0a85d6580f7d969f4db4e9c7554a9af657b29d94,0x663fd983435fcbb2e07b058dc0a5cb306997513407807ba175ad65cb41ba0dcb3b3232e5e11ccb2d553f0a0c4b9660541b,0x74f413eadb81ec0c007b9d9567831f76a102800e8db8b69c781ef09813ea3c53966920d0,0x36de34659942013bb0c9561027da4c09f5eef84752b03d81835192b2970e07a60d59e0c7cb442fb2ab],
[0x1d3e63640256f50365da02e2054c374cf34f72e80ca806c0a801b95b8056f7819506480481b0000a1d0152e9e015,0x65516f2962d52013fd460c1836e55daa6d530b44007a8ddac857e625597d3ed06415e0dbc6de3725b40db3358648007d8ded6036e55f530d36556671fd99,0x65516f296c4c302e36b50b401ec30c180957006c0f7dc5080000c13350e05bcaec0f60b7ed6cabf51da7f968ccb43013069e1004a8173020018b50201518a3b82de8dfdad0afe9fa55b377cf1d1e270a0a9,0xf66c20069803c9a5659562cb7b51365d743e0c01a03bc72ae02a006c0f60b1afc86025578dc95752d354e00303df6b4d252af02a057c1b7497ec786029ff8a8a778003bc7455a4d50381b747f3370570d1f2d1a5d52e801e003,0x6de5a0c34acb5cd0d60e0c4cb385a350e9d476ba7c417bc7203071c80afea850666073fc9970577af809633b836cce2039c6c4c7415f8e408959fc17167f983d22ec853d398e82a655f383,0xdbca5b000c34c5390205daf96704028399479a1857e62958001e4daf1976b8cafe19a68613304b5aa80722d40804d0c2bf31d0c3d9fc321349d224f4e7056429a4cc742bf349,0x71b26a103c9a7afe469ba721a26f9268396719f65cb3e20af80002bf2afd404cdea852e5957d07255e09633d0330ce92b232e00002bf306,0xcb82bc400c0a273c6db32aaa1203242fd2ae,0x3cff353f3b6fb8144e5d62366bdd48,0x1a028b981880db97aea075022e395ff670024015,0xcf5f3f86adc3c036e5eba8100f50da55d2f6,0x1c4c9ab6afb4d3c57cc83505503973550a55d337,0x661c0c91370030d6750c35855f69a72aaa126d72641d9d,0x67ba2e606200ce59d4a7ac34eaa7835f89e0cc44d5bd9f0a2771bb3c003cd6d764337307,0x331fe769ae659594f9a6007a64f2f50b400e6653368a496f7e6999fd98c003351e6b095f85127d95b9,0x3a84a2e4f427fd7b3bdf0062a852c700c6a0fb61666],
[0x1a7e000cd73dc7d33e35a991381a5f1ace8a33819cd0030d4f54ba42635748bdb1c54d38cd7f2cb,0x32fb06489b8d85a9035e51c31a1a73ed280e4d6c0399cd1aaaa97d7d,0x35d7c2e52a84ddde4b9a89bb0b92ab9674ab84dd2ae9c209ba582015b73ccaa55d624,0x65f66c8137003259585c955f51292d2ae955cb3a58f821,0x793e0de02dd76a55535e,0x37880d0eec2eab320aad1b3a57e189,0xf6d0da3db3021599e555320,0x1e5003780b7880,0x1d42da98dae0db,0x32c61371b6b5236a6,0x32a81748ba40574219b103ce6e4015,0x79452bf02d8056ada6e09550b9b425396,0x1cfb54ec34f53b0d200545cda86aad1b8e5542e3,0x1eda1b9b02553b0d380543432aaa9d86927ff68f,0x79986e30211b5e5546ce98c816e5a016097b4d780012aa,0x1e991b980846da9551b4663219eaed4eae6412f6b7b9bb2756000],
[0x7b686efd019ba40846dd9551b5263219e98cd92003d319,0x1a9cdc0c096144079857403daa8,0xcc4c00226e37ad1240d216802585101e73a4,0x34b737af6da99d2aa0aeeec01db2aabaaea227ffa87edad7640f7391,0x358acfe1bee8626f802103aa667db7a674aff7600ede5ad2aa623a87,0x1d49ce885de01505f4ee05cd2c0a894fb808baa9,0x36c503dcb9e8546e397655b43660151730056af92aa,0x673bdb937a8054dcdd9f0a3defe6022e69b46a53b715d938202a7094701,0x1a3050aafe226e17909ba5557f1bdf89b80062e69b4695c4dd2d1f3461282880a9,0x65f670a1371c1e6460690d876efb74069c731be0dd32bf0a3cb46f7f2dca3f85a2701384,0x3a939549c0670b5c4b0dd96677958eb724ee0031a83b50caa72f336a,0x3d153824c0a7572f6a151bb32b35dad014d7a76b319,0x339d9559c1ea3379300ae2ffd046fb00a9bbedc9dbeb7476f7b792d19fd722b12fd04389cbb3312710,0xd18255670a98152a84ddde4a320bcbbc95ee96809ba5556e896089ba6e8033d4a9b2344e26e1374b0402b6e7b356624289523,0xcbece3226e38b57d8e1b519c385bccdfc6f2edf56e4067a95365cb441932ab,0x3405e6e849c01801ebff58f45eb3de0064b9a7bc018],
[0x752c71fd10cbd403d4a79d2ce3a6eb838,0xec84e3f361093d77e55d4a395968ae6c32b29734e3a60d841,0x19875bb8e4b89239172f6cf93ae9c74aba947d9d,0x68a1d12a53d61a7553c1afc4f0752f2daa06771ac6c0b800c62dfac3417,0x1a2851331754a7d4c049ef8339738fd427b8dd9e09382a67bd5d09b94f7aa25417,0xcc7e71672e00c1cae56b3b9967529e7bd5df0b4695a57fa9796ad03272e03396905a26219573914f830332eb,0x1dc11cafb91a67c6b77039074519c0d54310bdbfa426357eba00ca9b522c0300c9d1ad674d7f2cb,0x770472eee4699e8c34be392cc0e702018064f6fe9092fd9c3f15fb6338e98368d42bb36a,0x32fbb771cdc018734dcc1cc7b91348001dcdb9072b2ee4e216718075ca7809e97c728a03ce30193dbf9d954ae565327,0x793e0deaed50db3e4015,0x6f1153b0b0542824f3ed093ced424e12700ad568e7b84b,0x6b1e740ed9cb9c1b73ff0064aaa76b2bf,0x7941c94,0x1d42e0a0e8c0db,0x1b7c9d27523828,0x79452d0ab686e6555887],
[0x39f6a9dd4ec36dad3ac8cc4424f2bfaad1d3e5522f5,0xd63cea58120d0caa83432d0a9d86db74d320,0x1e661d3c0847469551cf657f2f60b04bdb1d12aa,0x3c983a90108e933333a04ca70701609d5d4725ed5deb7b9d6002b379,0x1ac79d6f9467550211d32666743994cb9ebbd2f6b93cbdaa39319,0x1a9cdc0c0960f30ae80780b6141,0x3dca3b0d1240d2168025800c1e73a4,0x696e761edb533a66615daed00575113ffa16ef6b50e15dedad7642832d2,0x6b1538b3b3d0c4ec80420754ccfb6ff579d5f296bbd4aa988d0b67f5a87,0x336f06dd022c9e1bc00a8bbf50d6f7,0x6b1e76d997836ee6f7370de4ffe95b2aa,0x3d323b6eaf663203faed4eaf2db3ab9734bda55f348,0x1ac79dcf406770d5ecc6407f2e7b2465b657f96e,0x33d9edcd020edbd9f0a3deff2e7368d4a76e26e5bf0965cbace020a9,0x6d8a141e818054e9e015ab686cc02b895,0x67b3db93b08054ea5517bdfe5ce6d162e0938577b715d93be544adf8127],
[0xda28efe0153bcd0c778f817c735020ee1d1a03480571cc76400a9d5657f7bfbc085a27015c6,0x1e571de7b96015b2ccdffd056b63b9db93b7d6a1edef6f344f3ecc3554da6e5372ac84f26b3b2ab969cbace21523,0x7a2a77c9b1ceae5ec14100a9d6275788abd2d2db4032d5,0x3cae3bff72c02b46100a9d9c02a75bee6ccced433309c3f6f344f522a8bf2b712fd043c4622c2bbdcc,0x1b451e2c02a785a18cc9cf05dcbda8cd368c96b63bb4eac1dbb519f04e6002a76a00a9d7abbd333dec4b7003151def2e89e64d2ab,0x33d90a0cb427dc1c2001f567b9da99,0xdf6cf23a5e0a0e9770713ee0e14b46aed504,0x67b32ab3c8cd8ef6f2e7b745387b0b464ee782a6557366,0x6fb67979c5d7d8f29363a5501b25d73b6d31564317c0a89e54e1319b2ab,0x364500183325ca00301e54f2a7953c9c4825a79554e,0x7ba37c0a041db6a2fa9a9808be26d16ab9558577ba1523,0x68c007b9c5caee95207917dea6aa302f89b45aac0f32c1f3461283960a9,0x197d9e8c0f27a09918150361dd2edd019b1cc0543b85e535352dca3fcfb812d384,0xce765567a09c2de4c02b8bff415ad8ee76e49555ba3b7a003ee9f79655751708967bf12f372cacd893057523,0x68c12ab3d1cc0a9554f6955cbe73292d0a5c8beedd182d9ba774e577374a4b1b228c96e7b356624235523,0x32fb3d601e4f535f63d354670e16f301f9dda57f5b9ee9ea54d972ab],
[0x35fc95b05eed536a90e4007a6ac05b,0x1c74ceecf65323eea774bba9dd2c0f4c132ef408d4d4b06a3dbcb,0x349b3d94e1664f3859c44c127558da0aecc0f1b415d00ad45c2c13ec955cc07796000d4dda7e82ba6c9b94fd40b7da8,0x38e99dd9ee2bec7b5d5f4c0ad3dabed3b4b066793b6cca5bce7b12de9ec4b430432dc00f7757bcb2ab,0x1a02cc6a72804f0546fa6d4d2bc97d4babbb1dd7a56cbebebddd6,0x1bce82a0f7d2ba98d4bab7d36a695e6a73ebddd8eebd2b65f542e,0x6bfb553975cd2816f40e955cadec65394b71caae84d74e,0x19eecbae58534a02782a25eb4b400f762684dc359a505eee55369981dcabaad670a171efb1892ac9df4bac1ff781d5fd3001515549beea2e5bf465c6a6a765592cb,0x331f04981e4f8f7c7986e3e661a7c497ad2d003dd8995651c6f8d31297acc6803dabf00f1f065f5342ab95e06a5e003,0xea1403c1ce,0x1b7c9f375232bc,0xea16d4c1d1,0x36f93e9ea4657950a,0x336f9d10687bb36f7,0x672a1579c59f6665f9f3a9d868674b2aa,0x3dda0ea02a05de2fe],
[0x6df27df9e387501512bc,0x3dda00a875002b42e,0xdbe4fcb3c700a875002b2bc,0x3a9e00c1f9780c7df00a9f641b67d33e6e2471154ad96acd56def4a8,0x3a963f5e098fd1c063f10054fb80db3eb1f4294f3d197b52b7bb342e,0x1a9c8bb27ec05b,0x3dca3f8d12656c003,0x19dfcf583ae7f10bdcb6a72015da850576623cfb,0x1962514cfef4490eb9fd01b60eaeedd2126694ad,0x1ee8df00fe20153ecd45c2d1301a4b8577ba1523,0x1a304eec0d92f9cbf85a00f33c303ccaafcd1523,0x32fb40001e4ffb3230df86c3b77dba0dfe398fe87dcbca05a25b9c91,0x35fc98acc54fbe1da0540be009e15d99b5f0860204f,0xcafb53f2f90ed02a05f1518173777023a04f,0x663e80903ca01bbbddddab086fc0318173f14b067dc1daeb6547a62551e,0x6bf800398a9f943b400395e0576f852df],
[0x7bbf31c03600543b53a403cce93541377,0x198fa0480f280fd55f77402b8173f44b467dc1da968d47a62551e,0x1a4d806101f341403000cffb39095fd61b1d53aa3fb8054fd75179cc058321bbea0e2cf0e608033b4fce8e8d9415afdce365593c9,0x71d60184094d050120034005beacb74de95fcaec007de8b744c72f021c59a5779f3cfde6d508643839de0,0xcc7d03607940c4c8e730815b1020300068030d554642835199db6ab271182f96f5bccff47ee95fe1925b93340e2d19aea1a94,0xcad2927dea0f1cd07bd3598f00dbee6392abeee0c138392cb,0x1acc8c4061b40641081e43bb538955878ec40078b0481eea33d549c4017402b6f30f0077657f821,0x1a3001eeb8397fef4dd140f382d955eef2b81523,0x197da09c0f21e69918150360141b38e5cb7b7bca0f34f82b5b2d1ba2da6ab72018,0x349396a4dee64e827b7d4c9f3154649e5dd1305c003410e0b6dd5c8c960cccec112d31826f0ec49624,0x32ad1880c4280c82d03c879b79882a0d50506b8b56a0f3079a7c00034125a6a5b8018,0x1189d4fe7ad87c,0x205bb82a0ce78f87c,0x6b35a53c1382890660db0eb875e55430aef58776a4fa86999cb9a5a1c32,0x65e758f41ce09b04e0a241b036c3ae1d7ce74b9c3bb2aae1952b65cf311,0x231396a4df260217b419e1f02252db],
[0x6f95a9f0f1ccd267e165,0xcfd108407941ff77837f5610df806037e836e86f872a3d47f,0xdf2b53e1e3b134e9267f706,0xcfd10900790f4eb03bbb8170ebcaac3c7e1c99a547afbd51e,0x1acd64e03d334141fce4255567ec6dceab04e839a8b8c285b52ab0eecc041ff62c04b4eca608033b4fce8e8d9415afdce36a4f3c9,0xcad28c00184244d050856fab2dd37bc03de8ef4caad04351807fd8b012d484ef3e79fbcd477e0e61282cb3c9,0xcfd10a20794274c8e73084bb1021143555190a0d46676d2f4b12e0be5bd6f30eba0f257f3304124e128ff33404b780aea1a94,0xde201bc31600a85829c19f29b9006053ddec,0x3430108e5f10af2f99978378012042ad650db3e52bf,0xd4e79281ef,0x32b010880050ba0799e3837a67131b,0xe7daada316ab687c802b88706f5c4853d3b8,0x71d8015431cbe702556d00480543eb56d0f94e966bb2d0,0x1e4c218c08485d999a15f55a316ef74eaf1d17fef01cc6423b2d5,0xe3b002a86997cf28d0cc0424304ccd0b5aad004eab433d94997b63a25abce0,0x19ecf81285486300a8c66ada1f8c4accd81bd2db9fcdf2ef97377],
[0x1beda1bf4bc07bbd5050655542a4334b7aada1f898202a31db3b6,0x33d9999a1be6040189a6dc9402b42a43480626aa319ef74c640316c3d00cf4395b5819b94aa42672ec96802a67719c9,0x37db43ae97a666872981577a5a5d03994dc9402b42a436625269b319001e73ad872d5af74b574032a9,0x32a818e0c72b8e03495f015257f55a,0x3aae18e00a01e6015,0x32b043f0c7e56138b43dcac31dd2d0,0x354106dd02009fa86a0421eeb216f7,0x1ac7a21340f8fa95550226234ad96850211032de,0x1aa0caa9109abd9d5807ac3f2f6c45501c0313199734c640732bf,0xd63d1152b0c3c221f57bcac00f587e63342da53cbda80f333,0x1ef878140913a5955616fbdf2c0,0x1a9665a912132ff02d31c091e06,0x195f4f581e73b3,0x205bb82a25a78fca8,0x1d2981082c12aa1916b04453a1f,0x330eb2ea27304de9b02473aa5ab4f0],
[0x197f4c200316d644e225bebe0db021566ef094839aecdd6b1d2d5da7735bc3b36d,0x749165d451609adac89f44c80611260db0217a6ecf52a9b83cdd6b1d8ef,0xde201b741d022811409e05400f068403c16202a4b9b585aaf,0x661ddf14544cbf1f404802a037a5d00450228d8abe401e0d080782c41a1,0x37889ec5c21151355b5b068704f8da06d85801452bf3e6f7cad6d3c6c7877b3eb00dbc5651543fd2de0ff4b783fd31b,0x1be6f7cc07e079a9dcaec5540150b0631f927ad408d4ed448397c11f4ac26661fea0b4aa8234001,0xcc39163df44574cbe7b1708455cd56d6c1a1b6b78790b4018c13e36a56c0a29680dac0307d0ef95ada78d8f0ef64c6ce87373,0x696ff60ec0dc22bbd483baadd542c15919dad417c0fc00,0x1efaa2df04c1a19dc8686bbd2d2a1b80575ab3ff9dad417071778,0x1eed0686a14201,0x36f945ecf1ea772bc,0x3df6af88122e2c015,0x1a1177dc09166e,0x342295457c409005b98dce581b61ef,0x696e0540bdcf63ec00544546ac04080af01f875ea1405400663c007e01e45ed7ca86c16202162b02828c9463230ee2c00c,0x1afe0122b37310988d3bc00205b11600041b6001],
[0xf7d804b4c7,0x1a114df00912aa,0xd4e409131b9cb07bd1aa8d2,0x7563df3006007a5f35edc4ea3602c4001,0x19eba36c0f28cf46677e007f3d8fb001511572deacd80610c00db10200fc07f8271ba57c80198f001f80791815f2a1b57b4e994ef,0x38f1a6d00a2b3c0e4,0x1a73571c0692bef044dc802a048,0xcac01e68e447085465617ccd0cd93c1e6054,0x347901880de7ee0e4,0x1ace00c67e3eb4,0x3453476a3a8104001,0x4050031d574fdd1d40e4,0x73eb7899b123b78900e4,0x40028f6479f2840028f0,0x756578995f4ba2633eca,0x3479b8480a11d5eb4],
[0x7bf28ff0a8e5f11f92b09744aa91e12d0,0xd39ae5d2bea0ed93d1f80540d0d4ee5d0048dd701525cdaaf,0x341198580a11fe8f347080100900e4,0xcac121015196377c520b2b0a0ed93d205ac247ce3b91cfc480d0d4ec0a81a1,0x71e34da96e80ac27c0e4,0x1aff01567ac13e,0x4002911487514e78e13e,0xd7faf133d695504ee666048,0x1a08cc2e5ba02b00aa43808a1511bd04ec0300e4,0x8005235ccf48bcf1c02a38348a00546fa13b,0x336f02a7823c10911472015009f7cebe7015023b2a9194016c02baaf,0x32b0024248258d7cc997812283a015abb8e0c0a891447381501501a1be75f380a811d,0xd08e5a942595f507402a8fcd69dc1e5a155a,0x3df9963005524d8a39584ba255564f4814e96e0f2aa,0x1aa0df3e6538aca78cb785fdc97,0x1bc2df3e6537d000c53c402b887],
[0x71e566cbe7dc2ab214f1aefd1a665340c,0xd4fe6012d4b8183cf5ad4ab,0x3cde9fb016c0a93e0dd76b4e5bdac1,0x6ca52bea0401525ab3d1b54cb4b3e62fe,0xcdbed388a89aaa49a6661f5419805522e905a1400568108849551f7c09e7d900adf3814545602a1db677162949d806127005449ae2b12652de497cb79258015,0x339df02a25bebff619f053c67a389500c08b29a56db9a880629a56db,0x32fcaa05f3c65dcd2,0x33dbbe7caaa9e3319,0x33db0244be69e32e7,0xcdbef9f2aaa78caaa8d33b8fb0806129545396f251e5bc944,0xdf3409c16e9c5caec3ea015ef98aa82ddc06c63d1a7462015c4e87d7c133334a6d05a818001,0x661c95003ca50527d32fb4e22ae6aa92999987d5132893fb0a48e66686600c20d802a91d485d0a002b408443cafc7180183f102a0fb8015be7028a8ac0543b87b9ceaa018,0x336f02a0c9464b48396ad416be832802dd6425720a8,0x32b0021255a58d2f9efc010b56786b96acd76a0b5f4,0x753d5f3a2aead0031986a9d828ae0f8edd4bd7d26f39b3,0x1efaa57265f3b900c6ad00312d0969068403095900c4ca6a760a29bacb571dba9796acd54e44018],
[0x6a832a9496036d18770ba1bef3a5818f3973cb02d872aa,0x1bc2caa525e0db4635c2e86f47dbe84b027a233100c4c671d12aa,0xe3cacd92a9499036d19370b9b6dc4a8bd98695fcb4af4b391dd94b4a5ab3b8,0x67b72be49acea81b7517a41ea201514f3ded02a26e404299ed39f1e9ab5973cabc02b2b2,0x67b72beabba4eeb3748396ad63abe822c135ea4a64539095fd77a9512ce,0xe94d2b893e01fa3300308b74576bb43f6839d58079ad6c88a9551facf7d474d619dcc0016d7bd380612dd2a94b5e2b12d12de4b2cb792c5ab6,0x339d954a5041b68cfb85dd11145379994e3cf071329b61e23e5d222c00c688a9cf2c0ba980065d36db,0x32fcaa04aa52880db46977eb9cd2e7000f39a6332c0,0x33db954a51c1b68d5efd5c979596ec,0x1de7a5341b68d8efd661a7578e89dc4db68a73e04bd62512ef2a9,0x6f9b3334a800fd1b7333458e62b8141fba1bcaab5713d1c4501e694f6c395dcee26374d39e86b10031ab7a0b68aa7a097dd154ee282d3b3,0xcc393000794ba25c704c95f4a980fd1bc01845d22d35da1fb452e4310d801841e4ca43cd6b6446cafc72a0183f71f068e9ac33bb0002daf7a798d9d78e512a9,0x696e1a1060cad82835da9998cc402a331bb453ce63601596763e0651c00,0x3df54c376cfa8c14195fcb02bbfad5a47d3ce6360159674d229e1804,0xd2dc0a817bc858507560141057cc0aed0054d5c81eeab13f09a403240f78ac0a0daaae2c039,0x67af3bb103a633bf003fc85f7eedac07b9c85aaae7faa7d5c81eeab13f09a403271f60db],
[0x32fb10577d26460db98c4e434ef355a218506dad4559ec4f8304f2b603056b294e168ef905a27db3c6f0f85a263778c,0xd7f2f1817b0a0857407f3349576aa6f8539b,0x3ddfbc64be66696b0af6ccfc2c40a9,0x663e99803ca6566475770b469ec0f17df954f7ec1698c501fdf7c3ae00301f83aabe401e07557cae6b8f095ed7b41d54ef,0x7bed5f1b81d56408bad6,0x3422efbd56427dad6,0xd2deb2f7039bb5aa7bf92e80aefc14012054a1402bc0a92daa04013cfe20a80eb82a2d520549b34ba25cd33d49aeaa134299e,0x35fcd3b812c0300f3001cb7c0b738f,0xeac409c16802701e428818a95d8288007328a4a8cd355011d,0xd6293540794d3a692863dfc0b469efbf964ff82802409767100c01ec0a9428dded0207360a83fa02a03ae0a802a5b526cc764,0xcefe7ac2ec19b85766ed4550d0ce4380c15da54643a5bd712,0x65894534d851268aa168a1f515434339000a8108144003a5453fe74401e,0x3346a2a267a7553f69c2eb1657ff62a41ea227a3aeeded00028d4015,0x3346aec26842ba0c1eff5c9fec4331999d45c6752d59bf563a8d4015,0xd2dc0309b04d278e407f7be9fb00fc2bb3d80a0a632772986d76857407e0edb2a00243afab00f3036ecfc03f96d4f625a07f7f05649407e039b6bcb681b6000d61d3cef4ff589dccb9a77205b4b5dc480f72de4dccb7936dab6,0x1a4da69c1b69959dc87f81b6207954cb4008536d96f520e5554aaae6d3cf95e0a8cb84b0266d3b79a8cc1e6a374a],
[0x32a8be6a6a807e99899980fc4156a2ac84aeeb836b6076fc8e65b2f919ecccfc1616095fced80f33a5a79f2bedb140ca1680628ef2ade9ad254669888969dcfecd55ea,0xd6293840794dfa6f28620184d9a6b67b003f4cde43c07e9929ec050531f3b94c4eab407e0edb2a00240852d20a0ccced6a1d7994879a7b1d47955cf625ce3a100c1febc1592501f80e6daf2ab06d80035874f3bd3cd20ed5672,0x1ee8f944097f5f9f50060427e0ceec85ee5ef2ad08a806022bec9,0x1be6813a8172f9b7d884c0f33a5d18d8a84272ad08acb4ecd5377,0x1e0c272c0f29c8c7e06fc09c04b10981e26aa2139998837ec604b449cf8302f70c00a819a94e1bf0330054421456033019bdcf7da,0x6bf817b44b03ce5bf7c2,0x1d58d02e5f20ae994525667e11d,0xcfd13a80794e8e3f2ce21bf03c4b7a5bc078abba26437e003c0b81e00cc0ae109cd284272d5109f83423a213,0x1c9c56fedac89ca84dd566023019ef4f4663615da0ad17edf969d,0xd182909e0bb7d85827163439ef68c4680015a3bd702cd5377,0x65f69dd03ca76a6477f4021037a6317aa06f7d8ef1804244fcf8302f31803000542b94a70b4515b58d45698c4ee263778c,0xeac68343409940d00153366,0x67e89e303c810b1f8078b8601081bd2defb1fa6fc41e0da2b4ab0427e0d08e803042600c,0xd26c0316d64ed27440309c89c84b7b171e51b6b228a7d5849a41f8327bd3fad7763be7d53079d1d0568bf74a,0xcaa2f9a0184f180553ba9d400aa72c07e14103cd06a7f354d00accb7c1d41a98205825f335d9fd6bbb40140c9da80627eb2bfa3bd702cd55ea,0x19fa27b00f29e9c7e4aa44269e60b427800302134eb884d39d4ae0216acc40e018103cd375da20d00c55a80848a59f060be60805d994e0be94e05d00601767da02a9558177c1405d00001740014e0bd3cc6c0bb4b2],
[0xd2dc2d13aa9fb0d26ccd3c100ad20e6020b7a79ef6ada32aa9d1d44a6a336d,0xeb5ecba9f2a1885a2fbf90f974cafc4272d2994d86c16f4f39fd5b469e1804,0x1a4d85a069234ca1f6382755303a2aa6182bb4554f956775902d70018b5f21a0b7d4dea6f44f4f7cfdd0569fb45fbd4cb4ed3b4af,0x1aa4ceed3f1bcceede0eb57d318994cda26095ee109cb034d698900c036d3eb8949934b069fe0cc9ba4c9c16fa9501e4b4407800301e4dd0193522,0xcc7e7762229654af2ac52f59cb80782d18bc95e4aae7e12bc9b1d0ba669ac99b1cfc272f43b9814af26c73f09cbd0ef4ed2bc,0x34b703c76d86a4042c40858028330116882df1f607b96d57dee1b4e51a782a75de14102ddaaae2c039,0x7c433bb021280686207800c01e378ddb7acdcaa7bf6078d59e9da721418f07e3ec0f72abafbdc371f60db,0x6936078c7f6f1a5bd3aa0a0881d31815dd59a806b3b2da03d85802822d1a0c4c0416fa8c96755604456e10648597573e52c7e85040b7e110a082a69cb4e503d836c1a5acb,0x35499dda81e64736303c784fc240180a085a2604141f09005718a20703c05066c698f9b1a81318b30298178480f7363b7d573e605e0f9810506bee03c0a080e42835584ff0506dc2141064e3ff1f7302,0x396111582fbc280db1158d6c2e20db0b288aef7be69,0xce74451e69b81cddbc292dab958d6c2bb40e06d8594451aa995b28341b72ad1ac7a0e7377bd,0x68c1acc996813809d40b11401e7c1f3bb0b2e3fe9ca07b1144ab46bc0a99c2e30a7cc0a9,0x7c2aa1303ca84264739006d81380f622802a4e401b604eb95f85270bdfebe8d2ae6c607b0d84ad836007b06f02dfba9363c7f86c03600db,0x79532a80bde3b803d7c2,0x1afe4c5662a05411758294337c2,0x1eefeb3045c0b70b2d25667e165],
[0x37d250f81e5439ddef2801ee83a0180df836e5d00030dfcba036022e02a69304517bc1146a9c2ca228,0xcbec415df4991836e7dd390eff07d687d390109d27007f38506d86fc0f72b603069ae6c616802150fa90a0dba42d21678d31898c04766300db,0xcf654320db5068d482f72b601f836c2c00db057807846200c9e35bd82ca00c02153bf1fb55900af9abc2d582,0x1a4df5183fca1c06da8431fde50acbe3aa7552b601fcb6a56c0030b0036e60200c9e3036eae41aaa77f85c073e22f294c1e56ca28c7ef6666a5acb,0xe3ac03003f0b4082943e07b509eb37e47acc03dcaefc4790b01fd02e8301609ddea32bef700d465c36576165c7feae67374e5f0251de6ad385c614f98153717,0x37d251701e5457323a2acf602d0a25b95a888450a16f0985066a5d470a201ec44b3859c84f628aa042a4e00fe70b2b60d55062a332b60d5036e6c607b0d54ad80181aaafb86aa5561aaaac06aa78c1aab3000e42820c9c7ff88bc452b6,0x6bfba4db715167c30003d4e4cd02d1594a4402de787312,0xeb3b20013ea3f23867ea0e4,0x34e6af1815657d2dac77239263133600acb6f7e155b,0x195683cd474a37f125f301e622695681e2c136d4a15051c0a815cc77239e7dd318,0xdf80063709a0983411d40e4,0x6b38031015cfc51dbeb4,0x1b40290d48010305782a42948f0,0x107100c41c5e1906829011e60e4,0x1cfacaa00693f1521a3db8900e4,0x20a952629273f40af054851d48c8f9],
[0x3ab295f08a3d39301a0423f02bb2d00aed1b2c555fb,0x1be9f89a8c40d00365b1c4500d003d884d4800d047ff896e1c168a3c4cf02b8234,0x3acfef501b3c093f5,0x1a49f7aaa9a06cd684aa80f3e27b34cafd4b00a9,0xcab54b607952af8914a553899e5d3fc5140803deb600f021395fa91b272902ab0d683558015,0x1d67dc1257de01d684aaa9733b6f14d7ea5540a9,0x195a4ce6ec76c7b63cb2fc74237,0x3493af1815657c20eaa681b265a1d8a0d076318f66903cdf2c4160a9,0x1a7f299d4c9e24f9e4f0655b30498250a80f7492b9fe80a5572d0,0x3e2a06802a46c823d03c88eaa70054b6a5b52ada0dea0401527dd318,0x69cd2ee9b108a047531800aa9482d017b109cc5660222607988982bb3c1d6124165b414af16057666c078054f8ae88604505485a25b604802d88f415355b,0x39019f888a047a16803c4aee631f3c03c85a00f332d10985b802a16ea05cc626d00799b44cffc74240120595847b55b,0x3e2d06878a01a00ded8388f41a016853229575e0a4906828dc2d0908f164f92859478aad81235b2234,0xcab54ec0d098f29cc0f2a70a9c01e25d022897403782d0a6d98c01e00a816e0b44c614d4a5e98c0152b5a21302a293c0ea16851ecc600a890b06f0378295e2c955cc63aab7f4,0x3acea8a4ad005690e09f03401e60e4,0xd7fab3938a954244415f564],
[0x4152a7f53e040c0f20bedc42453c760f3,0x35fe9544df002bd809bb245f21a060983cbb00b7e2b,0x80aee1fa9f97ccc72683368054eb6aab6159,0xdd900ab32101588a01a6168a6f034c426a7c069a4681a1ad19e74fec47a0d01d383400f1ad1069cb47494168983cfec2b8234,0x1aa92a2e63ca8803caa16bec228b388572887e3c1098ecc030a8200aa4740f12c102a000c47a0031d556b75a32c1,0x19ec88a02d0325109cb6864bac249005a14fea3a057813f58d485d91844a5ee15a9c7efc3c5755b,0x32ad0242a4663ddf105f50c40f170c00188a2ce32debc6084f4f7629024248c76736854128f475a0a898c4d2b58db23,0xd08f5b72a81147a73c5d4084930576886a52cb9dc1e55415da3658aabf72ec,0x38a219701efc7aa5802782a66ba0a9,0x38a2b6501e67772f99c5813e5f3c97,0x3a4297ceb4271744352d813e5f3513d60ccffc5f4789555f2d5340a9,0x655aaa003ccc7952f6f5956ccf3c51408edd81e0427e3d02a24a66795a00b401b14bd33cad0572e57f2f4ae5d15b558015,0x6d9f42595f4be75a12f99b47cf009f38b955eb07c53e2f9ab4aaaf97377,0xcf8c28232ef1e813e5bf2ec,0x33d903dd7046cf97fa21a99e97346997cd44c02b33f0b4056a8f0079969d9a95520a9,0x1a7f2ab2e52aa600acc8e60942a0a0d58655407b9e8cb426d00155354e9657f2ab9ef4b400d8015],
[0xd7f3c7337602a08e816fd88,0x71d223d03caaca6474ab114000f1f5318e246bc2aef2e89b405714db7bcbfa649b24d318,0x1d6e4e8a8895bf4cf0061259509ddbf5867dc045980d05c6033c3a4bcc9ce0215d,0x387a06dcb782ba0be4d0806125fbb7eb081200060459758577113896,0xd2426f60db0894b4ee793d1b5aa4ca82f2a9d6ecaa69fd469994cab6818015,0x196a4bc25512be00ad2500900af05453c022b58618080068100db,0x381f00af3c817d509a78cc0710faef1237d929cf4e7a2aa4d420e015,0x32d49eb78e526a15de54012c6d58fa,0x68a163606dcb4e5e6168a0bcb7a5b52d30aed5dd271417a21811415e04f96f02a67bd2bf,0x381f00acddaaee93ba8481e26020a895fd67655a04bfb25bf25ee0db96f4fa802a301,0x673aa1c50801e15641689aaaa5f0929d10bda72275a04805f4c0d34e9a44a0a4fbb9b7a041f800d50aa70c7c99af477387403013cffb36805401826247b23d04ecae26779981fd740f00a9566cb4d594168983ab1c0b6ac4b892af802b2d355deebd5712cb,0x75b807b968773a7dc24095582a423b5899f0800e8301cba425408288003,0x1c3d01ee5a1dce9f70903477d59,0x75260db1974b7b18a944fb2cb565d9959,0xcf8c1b73d1c62a51f5bb319,0x19f182a65f36b54a501e75bb2e7],
[0x19ec836e7a36b54a6d9b75ba015a34fb9f7b333f11e80615bf86919a016ed012de56e729d5b20a9,0x1a284cfc45138f0b401e25760a9f1781e665a21396987d43eb40bf1d09035e2168027eb1a5bf485a4281e7647b23,0x68c0a1f50981ec47b4431218872972aa60b452e67969d44e580542dc0154d525400e538b099a108006a88539e3e7c60809027a0026d00a80304c480f67a3001cbe67c33e100a9c28006144a2c05115cb2ecfa5ab8802aad6fa2ab4e5712cb,0xcbed5d00795684c8d444a1603c2ad42d024310e2abd546168d6f275d39c07554a05a135a95303921c83d8845001aa394f38f9337000cc160031de000d018171401cda14698f93da9e980067949f09e08e1a003,0xcf642d032596d0c96dac956a4182bc151505c77d0542b52dbeb0d8aa573486,0x32ad0212bba63d65d05f50c655378cbc6776e6ab2c0b6b25677e92d59aecfea76b8ef,0x349baf9d1542d143e00c529f9e5d819afcc0ef829b000c25735901689a0e436625caaa7f8332695398395e7eec6d7a9983d3d28bf74a,0x71d60030bc01ee6d007ba21caee639484f0fe5b265b3049e8d0682c1ad198e4f0f9554180664d2bbce14400c78c67eb44310e5256b81de0,0x663eaf703cabd264794fbe8e31655731801fcc62653594a496f7ee19c7f98c2bc65529b34afe612b29341ddf5f78f892d10b44d066e80cc00183328cd2d1398800cd792a9,0x1d6e4aa5571385de026d80309629b8cb03507bd0cbccdaa69588cc599c425532da,0x1c3d4aa5577385ae26fd2f7d2a94dc80612cb2d2d41f6c2ccd34ac4662ccd7f2a9,0x692137b954aafa70b2c0a7adbf2801adfb5aa5a3b998f3a2f4ab70d72d59c8eeca5a52ad96acee27a17d4,0xd98a57c246fb205ee553483057cf7bc652a9cfbcbcc2f7372abc016e74c0db000eec290f559,0xe07e552ac4c1ce2ae99b8f39e8ce1e5ab375cc9cb6a67a0185835c2bc672e99a8ead669a96b0a34b4255f348,0x3df0563ce42e4f3aaa2aa5aeb3bac89554c0796d7c405465c33f605b0214cf46d5da1a73e3d27217b29ec586e55f5bc,0xf7c00f0018566e3aa6bf6d64b76b22603aeec77cb6aaa80b8956db5960d74a954ce430d73ea98255e26ae003],
[0xe4e15e8ad0515a81c0309f8994e3813d34614dfa6f12e8971ee6de8109d2eb0b00798ce3a3b9c3a060f8f5f53dc0000f53a6996acf8663678539a6204224b0fa9b2c300b6b09b892c0c02b2d35806ebd5fbd7f,0xeb72556ad3b7d698bb9e160968cb701533e1968d060235502960cc102892ab,0x70f52ab56b5beb4c5dcf0b94dd002b2d19fd04774e52ab,0x75272a956cead75bf8c54bbf78ae8e0189fa80546693eb9764b7a7eb2a99a6cb9e5d20a9,0x19f1caa55b9ab5d6fe3152f52c0ef74aa7c0f3ab0544f465bc223,0x67b32a95714e16553adfb5aa5f6553694c79f81ed873b89e80326581e35fb300625efe34a0b81e67c0b1eb7e4b79637473,0xd180006af757428bb39421f10e78004336eb4f6586d3849800394e2c266851e5ba0b7c6081bccc84080f60003d669a74013e1c38d34ce320c99a505134c7f4b5908055631f4558ad3725972df,0x65f6b2403cac4b580afa575a8c54140034fd887c43800310ceb793dfda54e2a60c0e48780f6215255607241819d00066110018f1400681e3e5000c1027bb01e1ebcf3b2fd3cd594006c78e39d1c70d8b2e1,0x3ae097de40e59405403604f808b2ab,0x7c6d341183d6600f224c001ccfc6080a9,0x1acc8c4062131e59681e449f58409f4d06b5a00359504fa8300d899e000c49813e982001831f374,0x3ae097de40e5953985954aac27d3850ae01ee5578e79c45ec3cd75b9,0x41c52be9c501e2b302a7b2df8ffbb99bd,0x6faab36a94f44fc812c19c809240f73d4c73d5873233df9cb00865b8078,0x1f1b0c1f775598acc078e67f9bd,0x3905b04cd0427d66b9efd6de79de54af4824e7ea0d0],
[0x1acc84f967f31e59e54a65952c109f4d06c133a4c884f529253df9cb00865821e3,0x32b4f2150e5679341001acd860e30700c2cb6683390001d1ae5f34deaa6cc73ab7518d5152a75c32ab410d463bcde319fa86438392cb,0xd66720cb4503c85365958b35a14d065a2b39001acce730b30b1004fa70a141124e7001b13b6ba7efda71013e0a6cb78492015f014aac31e14d95fccc1049330,0x1015df2a71430703c56625f21ab03c0510153ada,0xe4141bf2abc8381ec0d9561bd800865b8078104795041181a9ab051260e021,0xd54969d2fb5a5d4a65958f5f204aac2b93900ae50abc7935300c742a708078,0x1f2201ca88e0a812aeb904ab660b88f18a68fc62bebce4a6496ebbeb03f00192d2beb60b966c307001ad2e911327413f90c43945810e0872e212ecbbd6bcf205af2,0xcc7d6a807907e79144abae412ad982e2225200c09484a52c396001cb5bd7d607e00325a57d6bd7ace56660035a8d22264e82a066573c0077af,0xf90ab0ab549aa6b935cfc62d734c929b93479925bac1f9447db4df5b05cb45e5ba0b7c8621cba381c8321af3bbd6bcf205af2,0xf9196b407907e4b2ab0ab579aa6b935ce252e4dcd535bc0fca23d862fad7af5a44aac0e4830066573c0077af,0xe26413f2c7a69e26ba492aae5c4e3a718039,0x661d6ee5b0791e58f4d39554e1a5e338e00674925552f1,0x67c7af4ee3cd22f6615da64003297cb6001ccabaa9748497ed027a4b38ed1a85766e72cb,0x65f76ee5b379235e9dc79a4000e60db95975ee5675d38e9b9cab8055735a5f2d8c0732aeaa5cecaa576e1,0x3645001894b1a1a46a6c4c4a5db2fa0a84cae69554e,0x1183810286036dc818b6b40625b95e4aaac91648],
[0x75c131ec81cc8e6852bc06c6976685a1200f096e57f8be,0x75c131ec81d7d96e417103de1c02e33fa12dadbe57f8be,0x1979cac061430af2ad27693a015b5362f2b23d5c95fcefaa4f2d0f365a3c1ff3ff,0xd66461430af2a86ac2bb49d001cc368eb2bcab153042e20fff2583fe749e4ac64f9296f00ff9df55a7a75a57,0xdc126f80a8,0x1b7cadf80080d8,0x336fa8557ff2a0b7ea8563b6def4a8,0x1ac7ae1265f5919cb4c440a92aa5c0d42b1db42e,0x1acd4dbeb22b8400a8b6a877deb1508b6bc7f9500d58dc2555320f360b6802b55a11c08e297bc32,0xcbceb1eb8a997d64570f2aad64cafe5eda819904c83cd9311,0x657d30098aadfa5be05b,0xcc7c4bc0795c8561003d53303650e97032d1,0x673b475be04c45709517aff86ae602b90b1655d802bd8eee84e365593c9,0xcbec4c20795cb6aae6852bc06c6976685a1200f2e1e57f3a4e86cb717272d1a3feafeea12ab,0x359a9ced1d4006b960018b6a93c171ef58a845b5da99e0d61a62a2da0aecd7e622b8aa8bf8fc5bb49d1b806ae8f837396d55a66080ffa42763b0d546c0890b6bb3d5fb0018dcc6e60a9a4ed2101ff3c9,0x19fa024c0f2b9cd55df797332c1d3ae9d676d2f49554bd27113429554d0a5555725c6cafe6e947f07fdd4270947fc648542ea12ab],
[0x19b7e2b420a09fc56fa14222b8aaffcaa820b891f2b4d575d12e6a3a4aab5d1ab6,0x1987795c054ba2997e2b420a09fc56fa1422202a968040802ab8d5bc2dbe5541059680f2e9e1e56f1900a96c72de,0xd2df15a01e0bdf0e739e2580aedeba89be4d00acd782bb7b8a1b040803d5ffd4782be7837ae973ccced300399f551d25b54c2a6153cefb1355d74556b611b08a3a4aab5d1ab6,0x1ac57660054ba8a18e2b668544df2c5eba89be4da704b42f7143608100aa5a173aa154af04b7a8f0c04c12f5d2e71e8d3c2d3003901500e68e92aba61530a9e77d8cb800a80732de,0x67e9e5701563f3cb0015b0069d6d4c2589557966d2411195fce580552bfb4c4afe68530495e05c751f319999f95bc652de,0xdf4a776264d600362fb20540b8cba00f60db974036e9574ab95bdef02cbe9d,0xcf644c83520bdcf5020a0d80d585c415e0db1188032a881650064fa81b78fdaa18057cd426a05488c656d582,0x349b001899c4c98fea7005ec2e33159e0ceaa7a810596d03602e35790b8cc0757d70dd7485940733eaf294fd693cbb4c7ed50e9941aa05486aa56dacb,0x6fa5d985dbcc8e668171133cd0976334203dcf52623e599a14c367a97e200acd081b0231bd759d2fc400395e05c660401e95e859734807bc7d06aa5ea0d801ceba43540c99f300cc073e9d,0xd29405d364955cba30e1e6bec24b704112ab069db5285426d010cc104100d0,0x34a51bcd18a5a3e4002a59ae7bf5b710406af0341ab1bb52746e61ab1b988202b8208,0x32ad5e02ef655be550d5857693b38403c50740f7d549c44f7fcd7821,0x38eb9864c0a72d2bba42098657f65b996cb435c3579abccc725d604f027f1700e52d103dcf0e6352bb96f78c415209fd37d95802bde0,0x198faf180f2258d5585c5762054955815020a054b35caac4c349297a79627f5600f26cafe8eb374bbdaf0e9c33270394b469a80729ba03325a33121294e604b12eb,0x673baf45db840b5e9a6fa54d7d7a5a02a5d400a97456e4a3a2e72bff2ab33be8ee981398d7acbf6fb12eb98dcfaa5d751708900a8153d2cd846c228e92eca3a4b2e8e9d7f,0xd180006bc60816728204093a7b69bedd6111b0d84082232aac37824ece72abd71cfea9a810203de9a65aa102b2804825774d39a5024f4c79bd9f5d1d34df2cbd37d3725972df],
[0xcbed79e0795e66b01792bbaf368408204093ac3f9b575d9c75d5ae940541020152e7d6f6b7595599e8007e6d1ebcaae9a808108100f25fa10200002056d800309000a96d32e1,0x6b35405b1e796ab59ac9e75f93abfe8339efce5e57a09ff274b981b0201,0x1979cf5f164bd595d58f255931106deb279d7e4e9cbcf5257b4e0988a0da7bf2bc,0x67b72acbf1ce5003cb84a14512e5d5dd6,0x19874c14150bdb95d4ab2fc7aa50844b0803cb87a14512e5f5908,0xd01684c018b53512e5eb3cff0c007a5540a200ad0a2fc931104b633b15ddd6,0x6f3a0a85f0caea84c018b53512e5eb3cf97d5b8321000c98d4be803d2aa05100568517e4988825a5f5908,0x6b353db9cbcf3d7c2bdb00f2f57cbb7e307ff973cb60a5d752e2abfe14d41cd12c1fe16207f806012c00cb8c5c6012d2e6b8c4ef800c01e,0xcb769872de9e7d2a01b1e5db53025a5f3305d754ae33ca0799c582965f3aea07fd407bae0ff95d8054554015b39cffc12d38b0b168481fe24108eeb127660ffd62005756e0ff000d49e82d9e50030054121416,0xe9217d5b095f3caea72f3cf5f22f7803cbd8f2edf8c1ffe5cf2d82975d52f507fd8f2e313be08403fd71ab785b7853507944b07f858bcbc0ff,0x8a9287ba5a01a0a93aa72ab986d1906f806c9558d9faa53fa95c5e525b9a51105cb2fcc12ecf2fcdde5bd523,0x1d20afc263da2df30cc9c23b34a9868362670039a324bd25ab2f4ac4f54a6cd501b784aff8c32dc,0x1acce41badb2ca99351d4006bf396885c67301719a54aafcdc171064cc365a20d8955cb57c792ab07fcc13bb1c32f014aafab5a6d,0x1acd4f76cfbe5a001d0382e33d49944c36a4e17105785c71b617b0b8cea817c0d89bb4f067a8bd596d0362bfe83fa85cc07c234ca99b532a76e273a9382a41b12dbaa1d3284e60a9,0x656948ab3ef96a8ea0b70b8cf5284017195c007a577e63a9381e7649e86b3ed5f35c284259e567efe7e62a3b83628de261bdc59581b1706,0x37d55fe01e57f37c7986f992c599099a14cd01b1a0ff5a800fcc60ffbecccd2fc563c986800c4e72bd03af9297b1674a3acb4508a2705a155a41b1a57],
[0xd3f255990ad7b50982f767005f59c012c0a85ede313adcb969b76bda5f40afb38044a5bf2faa434e0b53b54a,0x35d795651665f5420994582e5d55eb0b889866dd2b7982cca25f546799458e2f6b2df,0x65f6c0503cb00a59417151a642b5ed328b0085c415190804b2f7b5eeb999b76bda651908,0xcf74007394b3ed2e812d2b704b6323a0f2ea9a505efaac0a8060cda6ce00be05402fa6d3303f2e02a17c38c4eb779940c0021975825a7860a8a606a2e5bf46505402e26fb30febb6a765592cb,0x6914003a134adc007459c644bea9ed305b00cc1660b328a564f2fa0f39400c6be02e3e659b777130ad312c69d117ce137db00f0faf6b2cb,0x198fb0380f2c0b96551d7cc930d0b401c82e34ba04b4adc12d8c89944d2b1993120b8cc482112ac08400326340965f26bdfccb36ee334f0c210003,0xf8dafc3af1138078e67f564,0x720a13ed7c890027c0750c781e2ed5e54d2555930780d0,0x359909f305e63cc1403c893e59407809f2cab5f33d4f3303604e013e03a836000c18f03c000c4e1e1c,0x32b4aebcd0b2137e300f508261b2b895e6c9364930d00f062b7d9e9f99d512c00db0909985c6ce6c144244cb28d73e699d007afe61870b8d21803c187f5b03604c3eb600f02a412c05bc1e4ceb4a00a9,0x19fa30776132ca9a16426fc7eb5986ccb3d3f33ac1a4c356e4c1a425f9c42cb33a,0x32b4a454cd02e334207fcc3416f32c99650802e32b800f4aef6497d9b2ddf67d0c0a80034ce802a096d70acb5090b3cacfdfcfcc547706c51bfd6c261bdc595800d706,0x6faac23d84cb2ac581719d24c3657930dc84d58a8972bc9e7fad4007e6307fcc36669e9f001ccead460ffc1a51d6556b30001a12c4e0b42ab483627a4003,0x359aa7e05c403133a605b0082e2bf90b880331af49ed8502a000de5b04983fc1b0171e975f966061710bddf9400c0c1bf2cf3c00cbe7bf2df96e30b9caff853509db0a0b2801815f7e507fd55000d58207f844b0780ff05c60f2cb800602d80180b7718b2e03fe6740a9,0xcad2baf911611b07581cc050b8aff3cdd8d7a4f6c2a8417b8a6e03fc2e346bc5ed90c1fe18aa3585c42160ffb5403fe9820965f54ef80f20ff099824ece6b45428ec280f33e6a6085c6fe618707fd2182e2187b2e024c32165c04b02a41fe05bb2e5c62c8765c,0x67e8c2c03cb0a65959116133081822c080b8afffcdd8d70b88423ce4171000024c06de595fb024fce41712968018000171f2f001812cbedf2f001973eb7b5baad210a9e7230b8594210006],
[0x19f1de8259bafaab8579e6a0220fb3d8f430e0d8a2162d3ce72df957e0465a4007,0x70ee10b61967c6f412cdb0100dbce8171cd0009fd113780124fbf841672af3cd667df2a9,0xf1e262d7a0bbe4f3299e1ec9a871768339a2,0x11c16bef5f610cc65800187037f1bfde83ceb525b9f533c3d987f,0x19fa6758001675f6587b2cfa1ecc1dd49a61f3589ad727268402a001cd0ab9187f,0x67c7ea0a92cda6cdbe89954861c001442a39db9a5be07997c0576ad80a9,0x38ebf5051878d4c38981fa2670fc5da8ad0d02bb2f8,0x6d4e1330003110000c4195afa82a4bdae61f71cd877407f44cbe186b2f8,0xde0fcf1786bb8525f18339c96e525edc2171bd1cc968cd791,0xf3141bd38c13d4abb9a1a189570c5a5aa0def45a15eb1a2769686e440b72d799a8a78019e79,0x71d9a2962684680f3cd106f6e3f9a14b29c359874312d796a837bd1685aac689db15f2aa,0x6919a0e963dd9c2535449570c5a875afc13b2176d9b338c404af670c05b006048271d33814f00304f200c,0x71d9a29629d1ae5753389c35d9c253424f50d5125af43ad7e09d90c12d7b3a00565af2bd,0x34e6e64551b13c316a5e87ca9db3669c1005453c015,0x3e7b02acf03cf40090acde877492aac4f804f9c2001a76847707c151,0xcac04f8c5ca18084402ac5997cf38aa8d5dd00ad2a00134560accafc3e52aa],
[0x7369b0bbcc79f7cf8316a8d218c252c599554e5aa2d2fac524b0bc074ac,0xe8144220a86314c1657542bd85de63cfbe7c08ef9f3d16866094b17f2292c2,0x389963100318a600c626d2f062dafd434cd666153829618a7b0c60a8,0x71d80006344c52a18c650063158018c50a5e0452978114d7ea1b26b32c3,0x1eafe592734018966ee3efbb33598554d25de018c8b4aa666bee8957f1fa609b50,0x34e6b314ca44f9d19bbc50a98b201518cd2f43f133609f5ee41712db00a84cef960a9,0x7ae53c007152fe6794a998100558b83859554f3a609d09a76cddc02be7e,0x32ad13e31d2e52c719c5cb2a65227cd1ff5ce9bd4a903d82a2ef142a62fcb9c3f1304,0x3450ad5cd700312b79a583272272a99614b0261e0a8a99b18a8560a818cd4690de129638d576763a8b0544d381500b896ff9ffaed2a9099cb7eb272df,0x3a7063d757a85735c00c4ade6960c9a4158078837b5c89caa65852c098782a2a66c65bb654690e412963be45edc6018,0x7a96c7ac54f4858d15e118cebf50eb359961844b5fc0b896fcd267052c3099cb7f8b32df,0xda9d9013f300631f71532ed0904bb58dd866e90b1ae6f1afd43c4d65895da4,0x1c3bcdb2ae7354ce6caca8955d29d74e736fb3c4a15d5e800d2de0394bc6587672,0x33f49f9d74ab0bd7ea03f0d2d7f2ef9694f8a8575c90154d52eed804,0x3e80979cad66a99cd9e24b0278931a01cb22680fa3a9e2501f0cf77601cd01d90d407,0x32a81c40e23991eb70c782a2c3f2aa43d82be653d9c],
[0x6ff43881c4551e55401318fcaab13f2b00c7e0fa7c12b0,0x70fc38801404e10fc015,0x195832559252c69c5b23f9c5eb70c7d15827138cb0fcaa91032aa,0x4056388c504aa80a9333,0xe2847113f7d450152d9c018,0x800593d70564d801286de8c,0x6550379017594802b8c697a805697bd9c,0x1bfd00b805d547955054402a1c31c5f82682c151,0xe1f86f20280c784e0009416,0x195832a994f2c69c5b2936458c697aea2a55d2d0,0x202b0176282623950,0x714202e9fbea282a2004,0x1000b2cee0acb00024c441b1779,0x1b8277df27213806c04e26fc01b,0x200165cdc165754e002a04e257b779,0x334faec4c3278c099a74d42a55488465800559495ac057d6444ff35564d805591fe06a43cb9a5a13d0],
[0x1d4b32fe5758789e302669d32aa65e5b22a152aa443b2d802acadad64b407b531113fcd5594201564c781821c018,0x378500632feaaf3899e7cafd1152af057cc7679fe8d02bd4fa59375c9d44acaa2b2b2,0x19874d0d98b2baa86330aaaf3a8a62cf3e57e88da628f8c7ba0009e7fa340af693964815c7eb923,0x32fc9628e447232a8f47736a7a238e00c4bc66eb45ee764b5779d699,0x661d65d665f2e7d1dcda974cdce9492f19a6e0125ab45ee764b5669b57a,0x1a02fa3ea1b76ca414ab272d5a19a6caba76222c96008b26db9b3,0x7ed0cd195d4de6a1b76ca414ab26213fe9884ba6635396ad0cd3789d4df,0x69372c0668d1727fd340e10fa42553e74a1bb32e553b3a1164aa40032d2000ccf418336d,0x32b0c01cb1a62801866bcaea580cd4a2e4ffa681c21f484aa6587310974e48c00d4376674aa66a14df,0xd26ebe7d46a024e86fe12ac9ada2435ff85b114cde7bdf36d,0xd4b261df6966ecaeb6013a1bf8520803752e9ada24f5ff7c3,0x69212e3954ea26e800dbba9668ea2d68f44b4f7f0b76db114cb4bc3b2a9,0x1979fda19c72ba9695d001b7752cd1cb0ae655cdb47a2667be01e,0x1e6f0c8a5d368e963d2069ad35b44e507a55d44fe5d88a65a59b3,0x1fb433a6575379b474b1e9034d69bcd83aa5d35b44fd07b89d4df,0x349b9a033a4030ce366ed436621627a25007a8708a29ac8006c0d8a797c78765f18bb],
[0x3a489a1b3be57534067600619ccce0a86cc42c4f2f8fae5cfa89401ea1c22966b3373,0x764211d9b0849e7993389aacd43d43661f01cc4023a00c,0x198700319eb314c4904770032efa874f3001939c99c4d570132c3,0x1aa0e593ed7e94961dc4fd472b81447ae3d2346314155ae5f1916,0xdce32c9f6b00a8a1668f2f995c00028b411dd5c0a226ab2afe60800082d2f8b66577003189099f0a080013f2,0x661c00067f4ac0000cfbc494ae3ed73589ce5c4fd472b80004b0296a11d00033e25520a5f5c0000832018,0xd2df39f5ac0d0cb42eaa160b094b9a5cf340,0xea59a0932fb3386865ed3a29d14c8276a018,0x1e61571e5c6015d80cf1a78d2b6ce7cad8073e1e13b4dd7d735ac0c7d768145ad5b33e73b24a0db97356b25553a2,0x1963600e560276d9e342b645b019e34f1a56d2aa95b00e7c3c2769ba836ee272b6b3380e66aa27600a863ecce0a2d6acafc844015,0x348c06d813c0378e3c71f717dd3e97a9d7a583428a8a4d4d1676140d95cdc6e5cd2b9a1900e657371b,0xcf5edbed1095d5d000378e3c71f717dd3e97a9d4e86e372b2dadd937d2c1a1455d26a68b3b0a06806c85001b,0x1954032a59137ca568684342018,0xfa930274d2,0x32b068cf33da2c004988cbd43421a1,0x197e4afa5c72b6060d27051193aa9d84bc031ab468b005656d2e600dcada6812b6],
[0x1f52ecf1a3f2ba9a9527051193aa9d84bc03135200d86867180ded5a347002a42e,0xd7fab8f37c145836e93f2de,0xfa930274d2,0x4002d28b82b49400828b06d8a2fd4c015,0x36d2af9836c183a6ef53806fd7549ffa76fbc516d25ad64ca65a5a1f,0x1f52d9b5a5da219548a2fd4e01bf5d527fe9dbef9548a2fd5149f6958056744434,0x798ad2e972cdfe5aed1f68804be553555a7202a341b91c45ba2ba5ca0db68534100ae0d208d4c428b92e6d81faec31200c,0x36769880a2eb742449574f14253f4e9c966eeaab6b014580f25f3305145846a571eaa08d6ae012d355458cfb7609c0af3c90f74ddac400c7aa756f43f00a80f0517ea9d5bcece87f2a90c48627377416,0xcf5da6fa7869a7345a63eab96bb489a2612f954d5569c80a8d06faa98a0018c8e22e91692e506db435a0e05706979e4880018,0x7d5800c123d6366e620100dcaf7275ecd9e15c58511352be85154402288a246c304020db4635b344020d801088069c0288,0x1e3c4ebf41dead06dcaf66a405baa1d1541b1544a240a226717add7e036d1936cdaa256b2a88288,0xdec413f4c9b814dcc13ed10f574b9764b44d0992332b1003c996027fa9216200f4ab85112ae9734e5e59c0d86a06019a7a00c,0x33ddaa28d4a58e018a6ddeeaddb42ebd34b1c1b12d714455f6aa32d706c4f501b68cf0060b4401932c9cb4af65ae201c5850fe87e00c114d0fe74d3a6c580060459cdb99c50ff00d43f,0xe47448f455ad0ec3276210f95ed05b6188d5087d9d286c288,0xd23341deadb3a5120511338bd6ebf01b68d8b66d51370628895ecd4a57beeaa298361a920db,0x3676aa28d86e05a32094caf28d791f06c0a22d6143395e4ab28d7347acb4ce2b2d31006c4aec1b02aa9ea09d91b7b2601e4cb272d8b2af6caf403c24106c0004079ea9000d0fe86601e12084804820d8000cece87f6746a60363618001],
[0x67aed4f03cb519a87e47972dc0a6e609f689faba5cbb25acb601ab2d31062b036289a13246f539265809fea4d7b4892201,0x65513f702900941b12bb0ac8a3a9da001,0x196ed41fd61e7a09f04e29da02114704f851deaf000cf4400813ed0c800427dcc9,0x1b28cb5398fa4095673181ce015,0xd946ca40d89ef84fa57b5dde4d06ac1c213e07084e27a213e02dd3b5ab73a1,0x3a196af04f9ab160f6aa81e65740d8bddd3b657a138aeed3b793402114704f851c138,0x10c78a46cee0521cd01545282941cb80aebe231314b80ac5492a81c880ac27002b,0x11488a5062602b,0x38f26b3b5900572e3c635156fd0291b3b82bea9f2e614a7af0528294,0x65a93f701281e6c060791488a2c002294,0x37fa14a3592a8e18fbf4d9dc52feaf000cf1c52f920f670a500312b0,0x70fcd670145fa452e294,0x661cd736b835b40f22946b54aeb18d455bf404e2ea97e9b3b863ea9e138,0x218f0290a445292d4,0x6bfd7896bccdf031e0af1488054528015,0xe285af33f70c78a5efd383e],
[0x7d497e900a8013240294,0x1000b60a560d7f03cb5f000818f14b84e2fd2015,0xd39aca5eb1ca2006e5bd4289566c3c018d7c6b50055a4ba5496a856423b2bf14bcf7e97bb0ee5a329257f3dfcae80840192aa010fb2ac193df,0x19544b765513af994d518018d6daa6cc142b3366b2d8a5daab2ae999caec5554bd051631f13a2979b3000676623ef04caaa7be001,0x1f3dcb7406959aaa38a684f839d1d00e7427c1c31d1db387412b0f6704fb34a39d,0xeffaa8f65ebf50055a51e8514b80865a0c5c00acf7ec18151dd272d194f2bf2294aa838741600aed2b24018f0008a5db1d41614b847404200196f008702db10,0x3bfe96edec052f42814bb60b93413e010b56002a27c010828852e0a265504fb13e2970024ac324192000acd4f992001,0x32b06ca364658cd8ba94b622575eb1ca2006e5bd4289566c3c018d856bb0055a57a5496a856423b2bf0acf429ac32ae96f4afd8be0159efd83361d8c6656cafc8aa015,0x1c78eabb26a151,0xcb76781eb0f3d4ec00a8021a7924382a3eaf9584f80008d9ae708004517b10,0x1c78eab805002109c238402b3c7,0x69cd652aa8de66bbb3c5c90a4451c8138994ce9802b3a1,0x32b000db68db40d9d96373eaf4c021a595e665fe13896a8a2c0a9b11145a4511ce138,0xd1e40c202801bcfdd1d40a8,0x1ace0186f1392206c23b65aa01b,0xd14db58da9bc389281b08f0],
[0x101401870fd3f76d4a3cea752ba,0x1d0862801b0dac47b06ae66764d,0x4002db56d967d00f200406c36bd1f201b,0x762402b,0x1015cb880aadbbc910a772720a8,0xd1e40500376ddcfdf6240a8,0x1a29cac1b82dbe1250a769a6054,0xeaca5a950fd527acaa8c29d06c36f855b2bf47e4b42951eca,0x68f32dd189cfdc73a0a8,0x336501a7ac2781547011005453b2bfa795e865541c3cbe092802b2b06e500067bdb10,0x34790145c2405013b6d4a3fc495416,0xf7e5ba0dcd9630055b8f8a3e69551853a0d86e24aa9b5e015a1d4b412052aa,0xec4db7605414a00ac04b2a8,0x6e08dd69be6c4e55401b6df0150528018,0x1c50b75a7efb136e0fa30003e37,0xcb19bb80796ec80136272aa00db710271aa7],
[0x6bfd8a009dfbac150297,0x7d7b3f709d84e30260a8,0x20016f2dc15bc400409d836027149f,0x69cd3db9cbfdb1bc52ac150036dbb36789e2d5f9b8e01bc90a45d20b9500d5b2c25736af00aec465cd2b9,0x65bb2dd01a0c4e7eedca09c0e74387892,0xfaf726a15900ab66a9e4018,0x3e7ba08e67aa8e09f0110a82cf157e6e6dc6db3b8df02a05452341510108546f42cb322de27dbe33c7002005678edee000fb3aa75b10,0xfaf4050de56e836c9b4090800dcae8036001,0x6560df76fa4c3adbedeb95d4e5c13f2de6f44ab05400db6efd9e278b57e6e9cae5b7001b2327db5b4d8df02a0a2d23a90b9d8006d96c45e,0x34c39d8de3b62b7d7982fda45553479944c1415166e96bccce55d305a56090762951611f6c52f6b3b3,0xcf6f02d36199acfca67154c4ab649e58166102de13804200c,0x7452e0096337f40f32ba9c64dc362b31a987cfca67025896b80612b3927,0x68472d4a87d09a57b71cb6850da6bb2c295c816e572015,0x3cfc00db81a58d8a3d4e5eb67435bbb68006e6bd396,0x1cda6c2c5173da99aec5a7fae06954cf16fd628b490006db47ebe65ccf165a584d95c816e55971b,0x656001b7064c3b9f53a1bb3d0caa21d33d374f6a63530fd8b4ff5c132a99e2fb3c036464a9d0a2d24601b6d37af99793c5],
[0x71452fa9864be81b02a306c5c73da16d09552498036dc7c8a6a725cd2fa,0xf3f261c0a8709628e5d40d81518362e39ed0d52cff5c132acb684aa925201b6e9e4508d40a8,0x753d548d104b425d32e69548cea6b73b09efcaca7452ac,0x334fad17d9474d2b6100caa6c694d6b4cdf42580201994a4beabd2ac,0x1970015675ff6ed8c4f6ad33712d8bcb0a9ad7f5499557a581593,0xea7a619597b81fb06d752c298182a126b3df980816e78400f99ee3d29cfec0f5fd2265593a2,0x3cd3962cb4a6192a995b015260605bbf64ae666b2d29ccd35813e015974a4e2abd2ac,0x779f3a1c577d4527771aa4109aeacc15d9bc85e05fd36dd93cec413e015,0x7368099bb00061a5c0999a5b442e3ce12bcd2f56a9895c49f37adb1171d04cb2fe65001804fb89e580e2497c4bfdc438ac70f4c69c36e18,0x1e17ec62fdb3b167180619bbc4b99adfd5283b1925acb00458018a69688a5d36dba73cb02ea6001,0x669f5a2abffc1baeb2fa999cec2c18001a78251e5cf456,0x19a7cb166db4489d0fbb260a0019694ab272d345994a52a745593,0xf37aaffb189ed6c5e5854d6bfaa536abd5939bcd4e9c672c0a298061c60018,0xd9dbeca02206c0267e0e129f3ee70ec032c2d734ca289f6fe6fed35b57151a4a804a5b1791403cd2b090b5cd120cecc03023e05408fa767e7f9d9ec525f4001a7cb8da6513b3,0x19ebb8e40f2e2d715624854c01804cdd80030d3104ccd2da2771e70ade699ccce0cbeb83c018e03a7cb194030bd8aa6257d2a6dfa6cbdc74132cc299412ec910018,0xe94dc31771a51cbc68692a9e060ce8072006abd59bee292b2],
[0x65f95a200c386c1a4d3da934f332317d0a2353192cb350,0x71e53af00c38781a4d40a9364600b735a9778a0a5874c64b44d9e6a0024,0x1d29b886fdddc099f4da655f4cf4b5e4a658733db1f7b4bdda03906955eae29ec2,0x19b7fa3a6b1e74994cd4258022917a80625cd2e9b41595e8b5657,0xe94c13ee2796bcc427994c64b76ce845826b977ce065f18bbe344d0000d2ce,0x19ed8a15c5403c6a180f1a696b767de2997ceba207e25c4078cc5ea00001c9c000725b9225cc000722cabdc84e3f,0xd3f0030e2d006351b634cefa31b35e5f17754ba4d6497d46311600034456e697c4ecead8001,0xcbf2b440187180349a93b1b961f39e767863f69a5eb3dc024,0x7642e3606935336372c3a6325f72252c09d9e141cae018,0x34c3142b8e4078d4f01e34df162cfeac004526b539c95d82a0554bea08883f13012afac017840004a3961890743c23ed0f00065873b3976b96b0c73b3,0x198739740f2e54728cae850ae3c01e3548078d3ab5bb40714ccf2000336a55ec6b0002fb574a0fc4c180f19900002f2131094c000,0x6f07e78b2d564acb58c1a9e025a6e803999800e65a3b1dd8e519a8032eb,0x19a35153e49a59bdf4fd823415df6a7a526d3d51ed14c6c1820c195c4b6aa0b7ddbeed46baa1419964cbb78fd366f48cbbfa9f463064d5ae5f1916,0xcacee71f24a4f0a2321f555f6a542a68f5c1af60057e4618a9d04e800012d20aa4be023b2bb9fcd46bd112c9e60dba65f16cc9bc4c2a55f3b1c484cfa7693f2,0x1ac50001cd32ad000399a56bf24a4f0a2321f555f6a5207aa3da2a82d7b2a0b7dd08ecf8a5a5923a5a84740014b2a8d7a225932ede3f4d9add2018,0x32ee96c00ae5c60159a9673f6038ba9596c7eccf2d5f5ccd786632f1b33d87e5cd2de95956b2555925],
[0xcc3a5753a906db9bf6453529826c071752b2d8fd99e5abeb906dcafe5e3b1f00acd781b7d9d,0x36d2aa40306c21b02a44d27fd8c28bbbcce8a5d3a1f,0xfa96cdae75d10e9bbd4f489a4ffb1b4ddea8a4fdde67440d8,0x348c00c39d65cb37f9977b1fdab2b2c8e261a5e2e6fa084c4255375c954cacbd77b20,0x19ebcea4312e7bc4939e3d5732ef63fb5697d657be2f787238989978b9ca821754,0xfab26714efc8f6ca3d9b3c2b8b4d4afa1455f777b5bd916ff0840086af807b,0x37b104fd32407941c00c6ca7dab804a268505319664959025a8212f50a0cb3a5cd804a085bfdd02039,0x19ebcea4210e84f23d392838018d94d0733d131006c5bff3fd310966d13428298f9d7025a8212f1,0x3dab98805a3b220b1f55f6403192a90b4046807948508ecb97b832ce954fb5f2381684c9036c0c13ee97285042d1373,0x19eecce34652ff1a94e1b6077ba06c6c965ae17bf6c620e70330396b80f270338199c4f501b6995f38cd5c5a200c95ef65addf6d3a71d552a6bd9599c538c51132a,0x1a454ce34641290060d865cb5579564cba57946bc8f83605112bc95651ae68feefc8fd65a6712ce9e14b9655c07906c04ce7a80b44cc79c66ae10001e62cabda10fc4e061e99403c0c800f015201e0c3848030e0d8a434ca807805b99559d05114ca,0x331f74801e5d1b7f2ecb827c163557ec87abb64b2e5acb601a59d3c2972d65a89a0b44cdccb2ef74e406c57b498e201,0xcaa282738a9a3d80c523679,0x1a528a526c82700c7e41c523ed99f24b6c52e0a9145cb4c27d2ad,0x1f153a6680ce9603c8a5352145514589c02b9ebc9e28572ea818fc838a46a51ed9,0x69cd6c197183fe55218f9564c5415e00c980863c2bb35fd87cab82712b2d454ca02bbccb14b86af61c0af0c7cb6b9680219a076d7655353],
[0x40560e295f0097d6ee9696701e6740147996dac01453e1a7f0cd00b6021,0x199080a2fc159a99884f852e3ac1d78eb04103b29d38ebedbc3a9c260a2e60e3ac,0x1a1380a01c592b124fb6afd4015bbcf32c52e3b5b9f808679c13e0c7caac52f4eda36d548153b2b75282a431e3a902d8a5f09811d969808682e0d0,0xcb3f2340e2d95857052e13809f028a8580a909f0ea40b7edb,0xcab5d56ea8b328005d4552974fcad41ff2a90c7ecb013e13e957057031ee9c9b46c3e55c1389596a2a650015e65fb667193df03d808761c13e0c7caac52f4ed,0x80ae6175c7c9102a05d9301d890326d53382,0xdf801c4028189d04c7583a9,0x6fc12b4c78d04fdb80d09763ad0753cfb,0x6d00eb79568005d6228305409241b015cd8903241b1408,0xd7fa84537c0540bb2603376150503acf0eb102a06aeb3bb2a,0x32cfa3c8c4e826eb41d6082256a3a9,0xd8cf235413154d9e054167875b84e01a13fbb9dbb00753712,0x20a9761f729d7a0ac0540aa41b615cb3c0a8281d67875d0363d19528,0xdb4aa912da9c0dae81b18a8f83ecb423bd0e9e281532760af02a03625a5aefb40da0415001b,0x38b6764d62a91bb2e00dcf0a8913a1145cd2fd7d8a8e99e9bb65b328e874f141b005409c56840a80d8,0xdb3e7e339f9544c32e540d81764b68151edf1460363c5d6ba06c02dfdbdeddd97ce840a8eb100acc068113949734e0a7040a8],
[0x3d1bac502a1d9fd10a4f527bdbb2bd9d0836016fedef6eecbe7432ac9fe83625f405475d684a8100d8,0xd7a2b4530c9fb0306c2001b9a90806553b2da8b4c3e5a5f624d080867833a2,0x79a72a89628062a912da97306242bb6ba9a901538dfebf9d08062a2d3b102a4f7c15f3a2,0x6da4018aa4565c5d801ebdf643ac216ba04c857693549ace24ee5ceb49acdc5c79d9f3939b4e33003d54c4d82691d7ae9fb8e836c15e0990aed26816e10e9940062a212c076c4be25fe0db9734ee40b6e21b897bc1daa01e,0x1bf7cc326a5551d96cd4aaa3c4c96167066db31a4d3cf7e9ff3a29e158da76f4af9a8cc1e6a3473,0x3ee098605c6b47f07b29806e81a0d8a4d5b18517653a44db6367bf59d3fecf43140a8996cc16dfd37319ed737c169aa751538000628897cf45ba41d1f956cb7fde2334cf1cb4f0dd377,0xf66c002ee103cbb79db72b5b947b8689b90fad1e1b01320b1a4d526b3893b973c526b37171e7694e4e5598cca7c65f5d9994d05bd73416f63caa626cd35aec67575c77bc6099001d26816e10e99403609a6018,0x1c8e8061dabb0dbdf0626e2a108740caa43121899e64de3d232efea7d11a98c9b995785765932c3,0x1bd8bb6e993ef2a6afbca838e84a0e39eed6ee66a0cea0255f93c04b2ea01f89bcac47bca83865feb5cff259d2e6957cc25c9005bb74cabddce039,0x1fb7bb7a5aee8d9a00626a1c108f5e062667d37895600e690fce9a03cbe28694cf4dfce267c52ed006518ecbf34ea0bd22e8e7c69,0x36760063b869c8e90ed7d07019341c064e2c5cd3305ac000f26d741fcf04d0e5879e819ece7257747604b64553853899f15600bd56e9961e2134894d9d3f0cd2613498976ced00492df,0x358a77801e5ddaeeabee3b929c8e93be4ba2a838e87a0e39fad6ee6c957ea0255f93caa15afe7680965d583f138b4e4731d070cc40002f680309b2000,0x355c01a64b00300c4f8367401823b800c0ee2ade0d0955801c0074c49f25a9674e015a24eaefdc4007,0xd7f402aef600c4b2a773928a8b57382d19a995fce8a61f53a157cb4a5d7c61,0x3b3100c3bd81a42aca934cfa9b12a9ec0cf7000d61df720002c82018b1e8820043b30c5a009c0b7afe0c84b2fdc6007,0x3877013bbf2ae601877c834855952699f4c4800d3ed0154f4004fc6da9a71fe6cf56bb39001abeb3270138002c832a9],
[0x766579ed805fb661f732e0b85a2abd30f,0x3e80bcf0061e05e75ab8533c04f87f,0x35fd00c4b2a5815f9b57dfc25596999ad85a2e3530f,0x1f72d4b6cfaf08baef272ebd87f,0xecca55b2b5bf305065537ed9894de6a740ab99105c4030f0896054e81572e9d133c0b87a288a1c85a2eca0db9e1cb01df32a9,0x1bba54e3730f0e0690acb63544798e8062ad6f0bc343c178e40279accbe1dff2f8,0xd3f25632a995957100732eb05f4c0e77940700c332e99bdb095482be70f34a955cb4a5fb2e1a336657103859a8fd2be5d3307,0x1d353c5318732795954865fb357b2bb33a9bf3269c200e67301719936c728cd522,0x65f779f141030656bef39aa094a88f5959ff0a0a9be108975cd5eb9ff70,0x33ddf47ce1ace531aa415ae7879f71d19b34699b7c8ad0cc980199b597bce8f25bdff,0xf91266b84ed0ed53e6a97d79614d1e7256c9ce14ec6905857be404a41b15c6a4b615815010fae6d19c150187c69ddebde92cb,0x198fbc800f2f1df22cabb43b54f9aa7c200e5312b265a099a942bbe47bbab8c00c9e180309b8018,0x19eecb01e3b45cb2bd3e65d3e90e1c02fa6ffef5a6fb35fdeb2a90036f21e292efb1acdcfb033a3969d7329fbdff,0x1b3b5615e41ef3d73cb0f5cd4689b5cd1e8d19c2b9689e877d367a990362f01de1aa74c1686a14497c061c1513079a4cc280314b3ebc4bbc0492cb,0x7c8cf2903cbc981832b5ac2bc8fde7ae7b034c9006cf1a9aa00026af447b1f336a8c6108bc03c5e64e00c970cd5c9be018,0x3b31e7b80ce784189a6855c000c015003cccf0ff63d10403636618b4aa1ebf830e000969ce8c152007],
[0x1c3b8421e5f573e7b80ce7841899e600182e39a003af1b6a69c20b397b4e6b32a9,0xeccaf3db00bf6cc3ee65c1703aec640ea018,0xfa02f3c01879af9d6ae14cf03acd649c4018,0x1123d4e048fb33d9987e67d5b2eb3ed9f65af3970c4cc6a67d3939b382a2620171015007ab9187f,0x1d65057680c3c41e0cab765c00c97a80639752bca244e181b73cdd74836e5797df9c34af65780db,0x1aa4e2caa712b5aa285c7d5b3d4a244ce285d7a600f56366712ae97abcfbdd40dbac6827eb2c03cc9280780780d801e036ece5ae9a244f52fbe00c0c0627004357c0b2cce01b7b28,0xcab670331e0540f1e55bb2e9bccb1eed9358a41583a58139696bd1727633c2,0x3b32956cad6fcd551bf6cec42e32d2a9d3d137660729606f565d3a2679af0f42e332903aec67811c08,0x1bba54e3730f470693d07634f3bb96cd9eb9586879c71c80eb359272cbe1e652f8,0x1d3500ab187e78ea269ce7f403901561ce60817196e00e686b6ea992d19a9ef2eb,0x19fa795fc912b5aca89600196009e6d434127692955512a58f42495e4afe55d2aaa250003d1a02a98372fa5ae018,0xf056fc192e9e04cc41be015124caab8240150e7cafe90c1cf,0x81d8069e260715c305060a9,0x352c97cbd59ea77290bdd1ba5a0213d9602a25ce213,0xf05675992b06f8aa6afcf530ed806c5761cf109873c794015d98019b67d2ece0a047660e1cf,0x81da569900109bd5842773b],
[0x352c7afbd734736759cbcbac4272ac154d12265157e7ac806e66601b15d884ee193b0,0x6a5930597ddcaa8dd5ef986d2a01b1e97af7d5e255421300dbd67b05578,0x19eed7cc031b18c224ec6929ef6a225112f86cdd00c62e3d973294e46bffded5cca0bcba65ee11500c04566d536a,0xd9dabe76a812acf081b164da994d1ec037d7b05ddb068d857f74272c2520150c04b540f332898d4b7e762190bb34ca26fa0a808acb7efed2df,0x6a592fb7b581e5ed1675a1905c44ab7c3109803c03771e7b28062651432ab33382856171f7ba739ec401b0c00ae26517c3,0xcaa2f94025a59617e5f211d1e682ba7eb377,0x8e687353acc95800e572249a15732c7a01dbf7c4aae7bf3ce9e4cf804112ecb434d5823be7e,0x8e6a569900a8580844920030575254411449,0x35997bbbdd263cf71a94d9d683737397583fc030021993cae4030249d9601eecdc147e6b8086ef1ef8955cf7fc400ae,0x239a967f86449356ea3f4b4fdf32b5,0x1c263df7a1817b0564e5e72e0a8124d5b80f001b,0x6fdf2a9d44d03a89134bcd1d45b171e51a7d62e272ece39f559f68ea0154e8cf7fc19307aaa4c1f16f473,0x7dc15cd027d9f416f49ed1efc27eb32bbd9ef13448f42bc2ff92c02a9d47b8cbe6bd52fa0c382a3cc4190c5cf47eb81377,0x37d57c301e5f07675b57dca321334200f0ae2ecf2f5ad0cc3e89f40f0b8de6acfb63000f339a85734212c000e684258f7ba75df00f7ab8ecf52651cb3,0x355c01a02226c8123d8885700374439d0d9782b80d00b403400420d0b63cf93df601505651e3dc40d0,0xd549f19a399654dcc247bc695600865fe0b70ae006e78b44397ffdb6cbc15c145cc6276001b],
[0x7ede301974da3a79b481f7662ae779f71a6fb3a699a171994a76a68b3049574ec6c9d859ae653f6df9623,0x1a4500606873990065b185172aeaa7e70ec03305a994fe6c173351a07d470afee84ee84a40c13040064b540f3328bc7061eef5766f385d9bde92df,0x198fbe540f2f929654c425fe00000d81c8019f0a957553e66b2b8987cca3d54ceca1585c6a981684f03e3c0c001b9ab82de651373,0x65517ca012d2cb0be07908e8f3692b46f,0x1c4dd29713733100acae424759e1200f403b6021bd84d4c1a00d39fa82e373220800ad7a7dc40d0,0xd66457cf9e98f3e6ea53675a0dcdcc0434dfca24ae4030123956048c27d66e1204ca0043778010dec26a7e20,0x6a592fbfb4d9d7601c109ad884ee3530f,0x1f700d000303401a1ce6658ff09b6c6cf7e1332df070d0263585f9f6a78df372f9af54beba40190c5c82a2b81377,0xdf55f4e079f244c439ed2b9983006c2e201b7d24e1a6212c7987ccd657130ff5085c7eb968e9c64c6a5ae25800f7bdd3cc2be7d0dc7724f373,0x19eecd01f240187c1bda2eba018a227bd82f73fc67780602f772a97c51282e34384f4cd668880beb3fcb4eaa8000a9b5b9ad79f0b,0x1b3b558df4ef950063e19ed72e59674ce2671305ac004cf3ad8b115ad07e6280a8f0754fba9800c085844419217108883f13d92afac005966b5811a6ce213af1874,0x19fa3ec00f2fadb3ad58df54f980063e25edd2e59675bfedff2af090523a91c2b50000420000f3b9fe00319e531d00614b5ea0f4d0b8aeb81f89efb7f80002cb306,0x65f736c9f9caae5652d1d8ecc9655765ab70d25ecb58c197ecbae55f5b9,0x102acd82c5a003bfe7c33df83d60540f5ab492acba76302de028b0064b085172ab,0x8f66b4befe0818475f733a01e98f4e5a3f0cc605627d4d5ecf7e02de5875a49564d28517a6d,0x1ccd000df73470a4ccf867c40030846c727c34969674f12aa0003],
[0x47b3efe0818451f7f3a91e98f4c006fbca3855427c393c9f15f1a7c52e108e842280354e,0x46bc07097de8b659539805bd03ae0160308e8a2eb1228bf92f4ee571589145d7b051774e,0xd7f6aa7c3195bcb4416f92fb194ba800763297d0062733a6d,0x67e93a908a5f1c2e2fc8a3abf17afd2fdea1dbd3a7759297a8476c797c6c9e00e6571342955cd0a64bd7d,0x1ec44c7b45be6100c4aae6b992fac4d27c16f2ac1458032de00b79f0cae3d4c018955d7b051774e,0xcc7e7412f308ed613e19efc05bcb0f62c0b79895f79f8b7a39688b04006fcebd1d03eb13a1795c4beab12fbc975cb465b92dc,0x1d354bcc229a907e8d1c29333e19594cddf975bc0394bf42114b0c9e52ee5641147e14bf4211b1c955bed80077a2,0xda9c31557395af69b3e18ca97d7756557504d8eccae64b791,0x7dca00c1294dcc4a4252b814b9401812099757738d6018d32e2ee5f5bed97a4cb3a73d4a,0x67ca3dcc65d5cc018216976bf6a5da216b25cc2a565350aee4abc0732ac04b040842c216976bf5f0e40a8,0x1d98d73e6c75cf9b352a4006024b0d85040492bfcd403402833b20084c1028220897650b25d8141054cdca71a1909764b7a5d8010,0x197d8505fc179f0124b2ab9f363ae7da48282252975cdfa6372ab9b352a7ade072012586c28202495554065559a89b1cec823b304,0x770411dc28d99a7f8cf500c55ac7bf51a9ac82beb9a112c32cb7edbb2d2c088576aa132a,0x3cff7f34d0c183b9808ee0065a52af9e6cf3273930603900032d330667c57368c751ac04800e5db373,0x69bb2aa1f2cc1262407bf7fea9055b3fa0b457907c52aa,0x1d25dcfe5cf3ce00ad7a71eda49],
[0x35527f7dca5fd9cdf9684f0c0f7effabc5e965a1464,0x1f81644445025505b8cb85858f6f80bfb3ee4129a4ed5e66d1b16a21fc00252168,0xfc0c4501681f5892700afef094d0342b93ceb31e92b27bb5203602b30480d0,0x6aa4ff898f04a5feb2ad094cb2b22222812a82dc2532ac145d10c4932aa0b47c05fe5f72a068573e7b663,0x34ddf87fc3bc313209b43fb3669f0dac9cca25d53f2,0x74e0ffed26fc3b4356e09904da1fe5b34,0xd3768b228bd9b0b0a7295bb95657bf00a0b7ad04e6423a3ee97d7c02763dc3,0xe20a00931e956cda68dd2ac9ae4ab3e4baa5addce67ebc17196afc0416ff10,0x69ba171c9f5c8023a32e1614ae1ffdf26f88cae295817115abfd42d028805bfc468e33f20397c02b2740f,0x65f611d8054ab423b2ca0b8e4fae414ac803d2b2570171c604007e4df1195c4bea81e17115abfec2d0288a99987718140f,0x7e052ebbc605a269595100a8b087cb2bb97cf4abbd01abaca01e66d15e411a8057121304,0x3f030b40fc47d75a09824b42ed52d1af4e3db6a4015a2485a30480d0,0x1aa9404ee53010a7f5f1ef181689a56546af13faad07c426092de9684b442d12d1,0x7e053540bc05c7e7d585c937c9ed242c21f2cd1f1ed2af9c95bae571447ae6cae2553e1ac1705c6f013188084aafc8628bb6601c846b2acad251c45176cc03cccd66cc003,0x663e11d80ccab423b2ca9aa59f7e7d585c937c9e6b17f79c9cc4ad25c629e805a255fde210b5bc288f5cd95c4aa6571b699b37b2ef0131880b4aac0f7d77a4205065572de,0x1d18659056bde1064fa52586015f5184767c54610003998000cfb981cda68c6036e82f4166e2093f5c0002c9df12a318a0b426000ab669fa5a7f0b],
[0x69ba07280cc02856a0c9039032406c2859d000d83153a015af209cd2cfe0004e833ad9df10c857c19379fa6e14da93346811afc9a8d18909578a0a9b8000,0xf5620452ad80ffc4e03900d15a83240e53b408ed1a255f4dc142edac06c03cbee8ad7904e6c680cc7406c11d7f4cabf3be2190afced0c474dc7f1d370a72000,0x1bc1cc9e8679b2b20d5c264d37405450d664e171993626264b2a9,0x74972ab95ed1906f806c9c403fe7f5d5aadcdeaed0d2cbf304bb01fe187b2e4b7a5960d0,0x3a41815cc7badbe61993836269567499c00e68c92f496acbd2711d5ce2b4efaf292dc,0x7dcbae5a19d0ce839354961cc6a615969989645ac757de06c40ba7d9f55,0x3e469f9d5b2063354a19d5b2e2343403900029b12efb0c4f717ed51b001c0a0031f55,0xecc403021c95e806298237c954db976d7f1400c0482ece06c049f3282be06c07f81b0440120e6508200d9b30a657983263e5f09002a66d4010,0xcbec589037bcf8483a2621c95e806257b49eb9688704380d899c000fa752a9b72db941512b80907c500317109548482ece06c049f3282be06c07f81b36d6018,0x11fbdb2be2bf159568fdc2ba3f41fa4bb40d8171961cb340d80c997a047744b5dcc67d7877db2f4957f5a40d9693,0x3d58b650483a2621c163f78676903dc91f5ab475710cef0483e296180904be2c8601810e057e769b6b81d0062e20018,0x7785d3cc654c486e1dd595585c7921c9de474e726614f6,0xda9e08757395af22f1955e1a3ace1015132b955ec77961791,0x4057362c9963cbe2d6d8fa96b51fd83e500a8b2a55932d03d807a7521339d2ce2e5562ad955090ed012ec16557907f52aa,0x6ab83fdac5d2a5fdfb371be10025ed4649e7622e9da144af48054595a49,0x1acc8b2a099729824f37e7bdf52a54bfca55413ba544c0bdfe06c9554ab26320a896852a8486015],
[0x1015cb8a57d2be02afc5be2effef87d82fc718e1c3b68680f3312990090c253049c8bda02a959331970cba55950801b4ba82ca0a8,0x37d5054414aaa731abfbc00672945900ae386d516e0e985b8000732012184a609fb34,0x1a6ecafc4a5b37f8c4eac1512f6201cbd87c40151f157d07c5a02,0x1a5282226c9b379d5d9201a00d397b0822c556869764faf34df549764b565d80d0,0x1a7f416ee53058e6fcafc4a5b37f8c4c665592d097b02a25a1648,0x34cca924ace6cdb38b5f4ca25543e2f0dcab02cbd65,0x1df585c5ffd58cb5f5aa020505810fcc766143e2961fcfe0c20a8,0x36a783255cc2e3001ac653674cb5e1d9fc17843ff19,0x3be8959cee257f2cdf8c4aaaa7d39ced24afc7c40151f14afc7c52aa98ef3365c3769,0x34ddc68bffb1a2079d9c4b3402a18a9d4d4fa559314a3b4abed512aa129005443f38b970f2347c40001f14e707c54200007cfe0d40a8,0xcc7c00106dab9e3460038d10396ce259b31b06480e7487359976cde31775e10b8caa84a401510ff1fa609f19,0x359caebe4ca5db06a83080542cb2c3d9c577319e0a90360476c543faf0dd7874e3d65,0xd6725c0055f8b4c1655f06d83205c60a541f98a56330ed6be9566142087b3f129087e63b2acb404abf5fc3fa961fcfe0e60a8,0xcfd0001076ab9f6ba0e10670b8c1570cd58c00040f6a7d646a6ccbeaa7d046d9f894843ff19,0x36f2962800f232021975cf1af444069d76c7c0073a5955d6481b7d2db3264a66072b206db9be8a33c100ad1225a22d7ac90b7402b8d5b7ece6e8cb62abd4ce0fe3548bad64bb2b592cb,0x1d6bcea60f9a900664f180f6102975836c07952b978d0429dc0dba4bd648211daa978d01dce4039064836c2112d1066660c1935bc],
[0xcc7e91a00cbf94bffedb50dd81fba67fb53a9c34b1e97d310963caf6fbe01ba6ddece81b2d7,0x36d2986565f4fb90e1a4ea36ccd2b7a69cc0f27b779980ce8c1532d205485766a32a9,0xcab75af53d00c421656b4f906d82a00374f99c76a98037455d46cb4a56fec69e1084f78dea8c935de69fe0d8,0x348c00c4216fdddc0baa0d26565c6e0aee4aa7035509595fad3e5929a087d76965acbaced22fd77b20,0x3ad7b77422f73108896bc20a5532e5e386777255dc9959653764137301cce32fd69f5978800e821754,0x1bf7d523673a8d054036f23748995bd34c031312f8e5155cea15da2ac216b3b5090b47c6e9ff301e88dea65a769d,0x198fe9f21232cad1d57e688f43e972d80fdc3ebac9ed0cc51748905bd11fe4a0b7d8f000c51749706c084e5801680064ee5cf001806dc2225536c606c4e62631f28ed50333b893c2,0x7edf091baa6ce4073ec7b8a52fa8c32b20c4b9ee6074be845cdc6703526bf5a7e25e307ca0800e6c9c11200654da9174fda7ece0c0732d30c4ee7c313383,0x35499d4c25fe27094e364ac859b4100390327d841080c481cb640e7e959423a5640c90c484202040724fdcbc60fff1d,0xde0e64f5babab51072d346399350d66612a9a3acc9b119522,0x19eefa3e70d67296f4b56d052ebe1e7dc746603ca66fc7a64c00c168d2125d76b497bce8f25bdff,0x7c88072a23d9840792aee3d5da268f768bebce4a649d17b264b4a5cb31003ccfe7e3d5c6d93000edab37305bd16016e1870905162ef4072ac14dca655af2,0x198fc28c0f30a0f22dc0a55dc7af854d600e5496b264b4bdaff1eae34b97499f70,0x67bb2c08506c0c031b39c1c84766812ebc55cdfe6e3a3301e5336f1f45aa2e52125d76b4969d0029fbdff,0x348aac2c28e6a96dad9cd34f5cd324a6e4d1e649d17006511f6d32e598801e67f209697581ca5c3327972800edab373064d82260faf3039678fecc072ac14c26655af2,0x1c74c2b00f30a9965561614d354b6d5750193c9b9aa565688f618f6b825af0109d993cb969ddf70],
[0xcb126d94069d485ea59401e0c04d0803c03c9cb82580c13ae9d70326b180a8064f69c03c0210a080865e3407c6bcb36ab15e603dcbc659b2b2,0x1b694c302f601ed3ef0e46a5740a8750102bb2b796682deb3bf469808b441534ca1a7827f27532ad77f5d016e201,0x655be21a9e836216b2b505bd15672f3979b8605803c01b00f5d02a1d4049ae4b37de12bc0a08362b1a01e95bfd1a6692bc,0x1f564ab82bb4d59570d86afb340d944b1ee2c0a906d8d3c1b732a0aecab80b610802dfb5bd912ae0aeec9a67007b,0x1bd8c2d7db00391a94ebb8dc15dac64e066e72b200f579940392901c8b440732cd95754c069f2ce054857707f3099cd4aba176039,0x7c436ee85f5f72171306972d8381578739d754de8212cd9c74dce5652ae79f4f36db52d700f57994092f197ecb3a59b2f1,0x11b0840e55a361da06d000f23520aede7a5ca00c0b8caca5cb2cdb7a4aca5cb2ae0b8e01b3fd39aa724d0bc27f1d,0x6fdf30c1a9036c13f50e00c0be05f137000c522656f2cdf7869674fb3f6da0827c2bbb4185ad6765b40b7fa30b4430190d99b532a76e09fc9d5743ae9e11b0558285100a9,0x331fd3e431e5954590b8d16413f2e5a5a7c280e5f4705b81c807807205bd2266b9459966db8b0dd63c15c03626c7cd802a027f3892b785c5b1a56f5f29b181e013e2d0d6c02dc3012b70c052ea56f807,0xdfe300c00cd66d3bf23db28f66de9a7ed4d59e30420210e8195704200190bbf754ad8224288054836c17139b995556421005b06dd552994108054fb5b68415df646c9bddc021be4601e55d3f6,0x19ee803218e039c7f684765371401ccc434b215da6a84202bb2b20843a128a34be85f51466073819668362bcca0701c8b4656417aa0864a41b01129950504171db101cd553e352cd995042219b383,0x1aa4cea61a12ca0a0c3280730c49d701cb653ec20843d042822b201cba1e5650c1a08736541403933ecaca165f1d,0x6f07da6ebc800ecb53a8a3acb0400138401cdbab131791,0x80d081953fc9105c453a22b,0x6b3840c954094c16e2ec14e88a21b2358,0x6fa76332064d901be07bf6e01ec81e40f03d903ed540a90ae104815240f],
[0x32ad9dd85721bf3131b0c372deb302b9f88a256f511f6e4c0a604228,0x9033a1749e86c8d6c54022b,0x405640c96a4c0256f0dc1760d6c2ba2a01144396736358,0x38dd01a10326c80df0925f440f70df1548a802b840f114103c81e0dc0548504159efb06e02a76a64120548b0768440f,0x6aa50ebf0afc7e1d12ca9c8000ee572b706d8b0656e07bdaa5f440f70e215483601b62a00ae037afa3ad8,0x359cd2152785192bd15188ae1b235b144d3969942ec,0x196a4d8b5b617805b90545d81711764b6816fedff176d0454615d11443706b7aa9a4f43c6c1428905488a255a35805b8d605a60a9,0xe9f3c2b0f4b7af8e256f459c70df6656e0d806f0362f79ede986cade6057d1871015256f807,0x67c7f2015a83621e22b5da182fa938099f9028361ca2d6d9385941b635b95b02e36860a9da182a45d92b6,0x33dd06d85e36862e0a4e64fa1e82289a979a45d990e060e43817d3f6f90cfda7edf2050843a04515f90b2836c6b73f6f0b43e81b60b8f0b6d0bd07e839a902a66a40a9,0x348a06d85e29380b7170036fa560dbd477cf856b35cd9e74aeb4735206c4ad85b340ed9e04ce70b3855098b040f7b55d4705941b12b6054cadc1b619005b8642c15b54b054e6c16e35eb0557e45b360a,0x37d288001e61fb2caa2ad2729695a3b95e4fa1ee228a07568e6a400fc6e503a56c255b95a85a1dc228daa859401e0db,0x1954641292d40e01ceb304ec1ab1174fd44ec0a9,0xe9ea6d022804f84939f007b1248057657f2802a037279d3c90a0dbe84100dc9d3834e55a270a3c09db6840d0,0x1b1980d2ec7e3b1680927e3622ec6108201592ad,0x196244322133131b0c4180f2192bf904facc157206d8b401b7368114036c4932b704f81efe912b2e7c54444ec24998d836f657f28d6c08a036022e],
[0x6642034f948926da947e0548507df373b,0x1956c44a55a36103c8574159d8fdaa892400741d,0xf43e56c3529e3036e93d7d9986d65eb2f610f90dbd84c8a1909c08c415e11206df6b26a55d0aac82a3cd539b,0xdfbeb9bcc31a962ea651b41986cb342e3597c75565e62b3f6f60cfdb1b92da95b51d44c8a1c0c906aa60330795b44602240dbed64d4aba1d99,0x1a484b62b9bcc31b082de59c18a0544cb45160799ae6a3a57790ac854b340f353df4359f678d448a05f92c0f6a1f8834eeee0d67905bcab030e0b799fd8283200b7a37e4f856a0a9064cd581b7706,0xf66c6c311e03cc46e595455a1f5d0281d90a9a963201b76a808ecadc2e22d906dcc3416e171966cc3681d6f6a2acd0a939cd8f90d03a56d30d9d24c3576372b511445621e0540d56d542cbe9d,0xf6afb232ce0b401ca5cb7029574cba959471a0780f271d38e9574c6a5cbaf7133d0f944b5a39f74b9665138e,0x7a9711887d4ab86a52aea4f7caa5ae17b9c300f25ae0d20b8aed01b6a28acb0596b112ae08962abb2b38ee8105ef29d32a,0xcf76c1c189006446e1fa039c7f4b3bb920c906c7caa59d4c9bf74c0fdb12d7997057670371596b80002e2bb706da8afc2fd960064c1e5af127e77ccaa6133a69cd538c1a5383,0xdfe02cba7108ecf9be57acdda202a344a0c9ac609da59ba500544f98283f2b13b6d12e0d3779f34abc2ca187b8305043214e5b8bf9cee2e165b8b83241b73e69f34b867cc141a88d6302cb2cd,0x6915daf006447a200039d66cb3bddf41fc8fce83688079c8f832456beefb5c4b9671d54516cd072d600c9099cb9689db3f12aa8ba59d3a9064859673532a01e02a68672c3064861ee2e03c0c800f2b053099956d1225b717,0x37d289801e62552cabe4c49001912188180e61899fe9836a001922c7f954b3a5cb306b8adc56839715a7243582e2bba12aa8c7c2f715,0x655170f02900940c146b0a381e42b210f6aa83c292b564,0x195a541f08f92badbed1427d42a09f6892f760216ac0087e83ef99e882b027d356ab204fa7ea01b,0xd9472c5524d2074666360a8a15356e97a0f9,0xd946cc40d89ef84fa57b66e0ac843ed9a01508784f8042d5e0d5fd0666d3d105c04f81712dba76c4f2dbd3a1],
[0x36de89f84fa27331e89b54a67ab50b06c542f68b4ed95ee4426714edd12726af617bb010b584043f41,0x1a1380df261f520305cfe5edf56104525427db52d5dd6065be129,0x7ae3a4095675c35494bdfab634a6cc190cd34d5ba6a240,0x69fd14809f451663d38b9654c125554a903053b6951b56a495e965a1f56,0x80ac549904ddd04000f3af113b05f671f564,0xe9e827d2abda2d678481f2d02a4f3841138f03d816ed0d6dea3c55927360d0,0x658813e8a8cc4c20114e03c8a5e59413e9d253ff68a0db09f4af027d91016873e00f627609f4c6c1b629702a057027c17d,0xd39a5dd2c5f58808664e01bf974ab03242d014bfd22b242d000a8b125aa2c408ed2a6d17659010f4ba783303a644f04042e9f010b622dc80159a9d5e768c297d1dd302dfa021a4ae574043582e966cab654015010d8a80432cb,0x69274a6958cb4716bd70eb7f5828dfabbfa2cb44481304,0x32a8a1ecad294d33fe7f064027d2ada768a2e6ee05bc880b282d14950b456902d1495f96e487ccc168,0xf9096780ff5a5d350253f2e95644180f714e00651c800742a8248b12cb73051620b1257131c00ac042dd6f7100ac4daa03484751362e55586f59e55e768de30120516048115d95c672688b2ecfa5cf7e2b52cb,0x7e073b2d6cd0a828f3539e754a00eb5e9e5a4d4c1520d0,0x1eb94ad0195b471524ad059416814b8b1279de1f0698a2c27d42a09f0b1052f5bb0684fe827d368f1d851f1bf40d,0xfcc368e41b00181ee6d0270a76857002bf2f9e754a027d46d054906027c418054d5927360d0,0x1d25e6be213f1b1684130588003809fcc9ee950b010baa1b2202163a008567e0035decaae79c68c00198c8006542955deaed0c060054c5a41522d0f98c59823b163054e647db60d0,0x1a1ecad0549a5aa1ef54f9fd4edad264405958f6ad205a3e5a373145f9982d170e97602b027c0ac9ab4bb02520a9],
[0xf8b41a76099a0834e8540d3b04834c52f2d10306616e6013e0564c1027c2df,0xf8b427cb3f0ae2d3b35f2ab9b74dba219af98a884f85a16091650b1027d1451620b1000615cf993ddef771399a9da2dd56d9401089f2f760035e06d1827d609b04caaf4a31720565592ac813ef9884fa2de297054fbe0153edb,0xcab62eb16c98f45800f31579652d082e2b51a6a02c7e5d36e8878b422a9f48ac90b4209e2c48a582a058811d001c05be64f7a010c50a837327010bab9b2e02163b80856840035e1ed18d1e00331a800ca8a003,0x759c0e2c800095b3547e,0x65693c0c23e4aeb6e01b0c7cec274393b6ce827c0433fba3f29f01a0138f99cf8015917b9ab4ddc2b9e7e,0xeb381c5900a85e4edb4000351bd2541592ad,0xd39acc5551bcccce265015d9c0e7ef276da30d585a14fea3a057ccda653d0896defc27420a9,0x716d1848c0c5fa63d6dfd1c542ef4c0219b9ce62a757990c7cbfe72c01b9944bfc037432c9db69813fb11aca2a0947a138,0x37e0030f89a82614a0b436a54812df,0xd6700c353fc91036021edac521cb5451201b,0xda0231b18aa0302bc50614a0b44e59b5ea46,0x83880c32b4f0c85a028f18a6d92926a7573b,0xe843a160d88c6843db6aa4c0d5d3f402b64d,0x41531968c9f43015e0ac0b4036028f19000db6e149e01b,0x7e852f4114084c27606cf9a5c38516283976016e90c0d0,0x32ad09d81e42b919c98f04eedeb2f4ae5cbd04517bc109f4a40d974f],
[0x1fa15cfe5cff3410453f82d011d141eaee5be0d0,0x69bb2aa1f2ccf2559b56d520ab6a26168af27c3657e168,0x34fe8d2857234531e9e0d1bae0ff10dab4dd663206c,0x3ab2d6dea93d6554686e7cafd39da99b4fb7dd620156e3857455b2bf5294c068d92ecabc4fd45135fb,0xe4baec79340b451fa57e129,0x3f4299e00541be06c95546884930dfa1559ac492f53973baddb9b492dbb6dd80d80d00364b404115818d75c4c5072f4054857318405bda9cb572620d0,0xd0f41c42a401bfca727a28ba4f82a45060a9,0xdf4e59f709a315d3c1be15c00a85700d919cc8381edead18a00ab743c4aa55b8746d050606c141cd5a5d943c,0x759f2eea12cb540d9eb2fa4d44657e2ad9fa82a255b2ec,0x1ace64d2a7e253145d56c51749f,0x720342597cf392ac2178d6a4697a29e23a88d06abe82ad03cf89d4b733f8dedee47f5f549ab4afe3740a9,0x655b1c003cc6de36331e8d5dbd6679e2596aeab25551a8a89c67f6590e2a1501ec2b8195a88ccf0492f5995fc642bcb2aa75d374e925e2797a29780d92bf,0x759f2eea87cbe79c93fa0bc6b51fd9d14f11d4468355f4156d2e676ca61f14c6f6f723fafaa4d5a5540a9,0xd09c06f930982037e952fefa1559ae5543ebb9fcbda7f7f349557cce9dbb52d5dd8aa35da49,0x3847bb1cc102b813b99e000d4c80a909f51263680a9,0x3d7195505e3a2820ea88d53660b4dea5c882e65a1d896ad06a97aa67a5cf58032020b9ab01e7a31ada],
[0x34fe8e7c7323937298e3737e6093a5afa4e22554ff2e8a50ab6add73a6f4b400f77a598cced94d52aa,0xe9e85a159404fd10c5838c6f9784f81bd2ab9e70573e67aa802dda1aaa547808d02a68780d0,0x3e2a8eacb13e3e1929650b427493c609f003016f2d1d35857256e09f0060b0656f443b9005a031f31b00dfcbc27c0deaca05714da15c,0x1aff4b5260013bec04dd9bc41680d5d21852f38f,0x80aef9538a03ce4f4276079f75d9e42b3ada,0xe4140f01681146c1e63013b8ce6bc02701686f2815385413ee154f90007c28a3c0a2e90c0d0,0x35528f0cbee3bc0798edcb2abe40780b408a2cb1b079e2cc6027719fd7850e82701686f40153e7bf3d,0xd39a9f8171ad580623b72ac874503832401b99455fa35601b0bd806e62a0af00de36e6be0be00dcdda782ebd00db7ae5b401b0d585a150aa700d5d5e6603336a1e006e5520a9a1e4edf3520a900dcb6ed03b48,0x80ac1c542396c572e88628b956d590516003,0x1a49cc5e7858d2145cddf42624095651bc4ec0b79c784a74fff499d05a002d132d094d05f1bf40b0d584f83560a9c908b135e2168,0x1015e4d39520a9a4f85a237beeb,0x3493aebe447ed91de9560b04301b54a06e9ffe933a00b404a5fea12900ac7180f348d996fdc82538dfa05e485510a730d5d5e6a3133f8f80a2ebd4190094d1be81b1edb2b006e3d40a9,0x3847bb1e4d02d11aea3f7c167dd8df,0x6ec9b4701285729bc1590acddab30a0d3dba8a2c159ee4,0x1f986d1c04a0030ae034e8301598fcd3781a60668bd834dbe35e09fdcf3b30a0d3dba8510159ee4,0x720a003171037e2250ebf6d02c63ab952094fb69ff0129058c726363952b31bdf5eb952895cc5fa68aec36fa006ec9a270ab776115160d00588182bc00d00ae000ecc654b955e9463f80acaadd0b2859b53160fcc63ec11dda9d4ea8780d0],
[0x7269a5af94d27c2d11b41458dcc15373b,0x3f30a3109c013e27006f800f60f1e1c838b042b813e094eb641631cc8db82c5ebf19300dc604042df704feb654ed528058cf93df742ca3c4808153b48,0xcab640b1ff97dc7cc0f31e796509c02e209fa6a0b8a7d81688f2799222b0ee04f85703017209b402c63b1952094827c25348508ecda1ff6129058c74a387952b31be01ec401b8cc955c03732795cc61e68aec66fd006ec9a270ab7565151ca79001d4a016215c001d98ca9c003,0x3676a8b4cd655800cd8adf5e60b5329fccd1e65160b98d4cd44efa566fe8062a65396e11005655d305a564dcf1a737da8b0643de92df,0xcf8f02d36199acfca55d303d62cb5dc0142bbf5abbb24f588954d3d65bf6dd95674082bbd94,0x72b120e98f482ef49a38983558f02d52d0066c57e113f29c63d125520ab96bb80e857ecfe112bc724f38c,0x714542695ed2a02d12ac0aece675ad43a70302a2da1914057cab02252ecf788a265bff3696f85765732ec,0x1e8d806e42931e0540a33a216e0bd6fb431ed8cea1d38241516d0ad0cb42bcb43a,0x1a2856af6161689ed5c7a7fb214bfb4ae6607ac597fcdc4036ec900db8328577eb0b42a4403718495c88881b132800d82be55392d96fcb4be6d2acda405767420a9,0xe2da435a39d1c006c2e201b7d2006c0e57679604ae6a214db12acae778d3daf84503e7fb217bfb4ae702d43200c54e816201b766006dc1f42bf67806caae01b97585a152801b8c3cae44440d8994006caa2018,0x32ad98a4c7a83346e96181b04a52ed966cb0c0d93b497d54fad5006c961cbd263a0a8,0x69bbf0ff874b0abdf5a00b44697669f0db00ce502d00a8,0x710522397dcda68dd3999ae5c7256f72ca136d265595130b446a291f578,0x32d49b16b6e5f530cd7bc3d016f4a8fa3865657372ab9563125f428fb3874d0519369b383b3c150e129b485c6af12aa54b806e35760596a82bece01129befbc45132df9cc82a71a9a9d,0x1a11cb8284b39fbfcd1582d1f50961061e9fc3fafa7d95a5592aa14580563753a5,0xd08e5c1425ae982a030f37d03cdfe655807995651c47f43fa96ffcdecf3d38addebe25bf426af281e690b5a4b352a7416f578],
[0x32fea12d74eff3f17911fcdfe71af80546d240f35cb9552a802531c0c8bd19f26793396fdbfa45f2dfa4c4bea4592df,0x655b23203ccbee4536f505409480d8171036521644c17187bd4cc16e06ce2106572cc1717b2cbeb45001b90bcab1da4e15b5401b2b972f455182c63872f434901b0aba0a8,0xd08ebaf39fbfc82a26cdf50961061e9fc3fafa7d95a6252bf,0x6847a42ae9dfe7e2effef9bfce35f00a8da481e66252aa55304a638d9170c3cdf40f3933c99cb7edfd22fe1f4bea4712df,0xdfe2619f509ef05a25d5477fa7d2565b74fe969d6ef9f1707,0x3450bfcecd72cd2faa10770e009399a10582f4355eb0b8cafd5581298e7d5740f35cb97d519fce1766f3fcb7e93007996fde3a47d2df,0xe20a4832fb05448ef49a072a8b5fde00335c97d02dfe712fa1294be82d00a8803df9c4a52fa05bce50031399da4cab2952aaf094c74b22fd2a,0x1bf7cd4ab575cd06d827c1b73a1994593765e01b0bd806e62a0be00ddbe3d836ba06d806c1332da00dd3fd564192d534c0666c01bd365a0676f2b90c4d742d03b48,0xcab71d3f1f923cb2bdc201e0395d0256c018a1f57e413f2b60b44ae78840b7a5582a01bc11da1f5c80163b2f00d846a81d4f800dd68ea740db95ccd2c31349a00dfd1fd2c18006f000e87cab5058c7632a549a95b85a044401b,0x1a4df44aa2df1c9cbb862a132d1057e7efa234179605f7a86568b968836ec6b47c,0xdfe2b572b61444aa6fdb312b334dfe5534fa9603b54030e1b96964b68e7c37c7b8a22872abbbb2836e787666,0xcbfa57d2d8fb757e783a018c96d1cf86f400d8be7430876c670f7732feaabeaaf4daab272a9,0x1cb0e2ba5a40be9bcab067613b1057caa44ac3019b6cc3fbde288994806f2513b1000803e745b27,0x67b204fa15d45a889444a7d4aa672c2469effd6c60230102de3d25f52f30bd8a200b74480c4d0fc1b1559,0x339dad5d3ee581444d75d3ea6074cdbfaab1283d3b1f9c80624b201892b5c2a5d3351f19d7e6fd954f987b8844cd3a2,0x349b9867b02553c4c9567c728aae21aced42558f3df9d14c040b73c2007ccf71e836aed0d39fd81ebfa44dae69354ff],
[0x1e8f00627472f79867b8e56c09fa0bf1befd92b9c2682a6553399954d13c2bb303054eb16ccd30300c3b60030e249600a2002b36a954ab2b633f5b,0xce76d5f8aee984ef00300be9b88062f86e279b8cb4959baff9c3fb8e5d32f7be1c95a6d54f40bc0c066dbb27a27cfa8168015,0x349bd44d12269731aa8b51131d535fbe0cf0813f5099cb01e27bf301aaa5aee55b3c292c80625ee301180cde681d2fa954cfa8510003,0x3c2f88dc3f618e018848c91e9a371e914de69f0617b7b451840376109b8bb79db6e2d7154c0e6d37a05fcd5315e8ad08f3c55ee3a6950bbcca0ac164e08949a01532659a75bf24c52f8a1e003260f25f02dc972e25253d09c94249a0a9,0x6ff000398605945b34ba1458b07e4e0a80b28a2c007366a07c8e25875a49894ae357f8cc97d0a2f4c7377ad24ae2b036799b95eda634165968ab5a3d515a955d062559388,0x1bfc55ffe0dd7597d4b4ad8ce30a3bcfd735349596dd3fa5a735556e4b428ac223,0xce78030187a0bcb00321417a077cdbdd9305983cb0255936a974db19c672a9b36ce5a68b9a756fce8ab272a9,0x3450fb757e783bb17ce8610ed8ce36954da52feaae2aaf564e581bd9f1afd9adf953a93a5bf25efe34a0bd9b64e3417,0x7a3c28bbf9cb4fed811d0c80642cf22b5b9059e423b71214584a423401ba9984a67252d303cd69281f508917ce4a83e28b03cf86acf32d200d8476553e1aa990ad413e28b95c4b4c516ae5094c7b4036129b904c14517e1a,0x1a4501ca61911e88002dc0e5b5401e52d01510529d04c1423b01908ec02815123b961ce80240079a0fce81f0cf6bb6482a025320b9563b85c73d4c5fe2f180e4af757447ce2c01290811a6016f30508e97e4af7328a3381c832011da5984764f54dc9becdde9300a893b84764dd2df,0x663f27d03cc9afe262e503944862070ca039425249403c05880e60aa21c039407201b24491a800244021c0900859fa2f897b73d1c0e4f0e90ec84416200077238f00e4c7d0f62ffd79207257d2bae4111780588204d3617731f17f0afc0cf,0x1c9c493739b770a30cf11c7f9db00353de6952fd057e206ee548bb5e00025f00390034bf70752f1ed3cc4a78947c,0x7508018928034a19bb1a981cdfe5f0ee7000390b6d3f12a234c1c2bb4c65804d4255f303,0x1a484b60031253966d498031f12a5a8a0be86e4597782a6eeab03c8b02a6587f67,0xe58403125992b61002f72d2ab5d31960d2ed057cb0274d37899ecf4c2f794e9d34b5e6212ed000803301205b,0x77a601892e61028c3773a632c265dbf390004a33da5eed06900e680e0a8a5db9205b1337],
[0x1c9c497f0e7c7099f00e73ff4619e239226e3773a632c327c577601cfce6c7ded2ed0f687dda03906955eae292f199bccb80012b2,0xce768b92a99ac5cfb157371a6fb92e99a006994eceac9d4f5a7edbf26a336a9b54ffacaf45a9548304183657,0x7271268932e1442f73719de4ff1c9d9dba632c3e6b36b49d182e28e73fc9465af3e17c68ba14fab29d2ce,0x69f8285935c4aa1a10a984bdade03f8a67d685ee832f26060d065ddaeea72a39468338e462230a57980fc5891a78cca0002ff960415f8e40894a634fc0b894ae04652405b947816c001289b3fca1a5060a9,0x3a8401b49ba25a0c90a24ed20e7d6a01b52667df3ef012009263be5f01202a423a19001202a66efe739bb80926ef2afb21851163015f064cabef513ef,0xea10031271966ec6fe86e57a15801ae8f8b49e9cb7e6920249a4caa7da6b1e957ce73ece223,0x3b8293bcb37637f4372d006260b2f8a632c872252f8f1ad05ecffe3496fe142543417,0x6bae03693ec4c01930ac9da41daf3f31401b408b1973a97d80001e52000778397655f850099b0b179eb5a5921a8419331401b1808b3936b0c3cd2406c1909a4dc5e7a767f95200da53d349,0x197dca9c0f329b965031a501133869c2be13507982040d204afdd7ea3ecde94f2c788bbcdcc0c8c641b11d85ebd25aeac9cd486683221814b3e34a]
]
def jobTest : Nat → Bool :=
  tableTestUltra target oppT symbols headers drops 8 prepared (tapeAt paidGrammar payloads)

set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR0 : SectionOK floorAt 0 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR12 : SectionOK floorAt 12 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR24 : SectionOK floorAt 24 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR36 : SectionOK floorAt 36 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR48 : SectionOK floorAt 48 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR60 : SectionOK floorAt 60 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR72 : SectionOK floorAt 72 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR84 : SectionOK floorAt 84 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR96 : SectionOK floorAt 96 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR108 : SectionOK floorAt 108 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR120 : SectionOK floorAt 120 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR132 : SectionOK floorAt 132 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR144 : SectionOK floorAt 144 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR156 : SectionOK floorAt 156 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR168 : SectionOK floorAt 168 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR180 : SectionOK floorAt 180 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR192 : SectionOK floorAt 192 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR204 : SectionOK floorAt 204 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR216 : SectionOK floorAt 216 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR228 : SectionOK floorAt 228 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR240 : SectionOK floorAt 240 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR252 : SectionOK floorAt 252 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR264 : SectionOK floorAt 264 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR276 : SectionOK floorAt 276 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR288 : SectionOK floorAt 288 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR300 : SectionOK floorAt 300 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR312 : SectionOK floorAt 312 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR324 : SectionOK floorAt 324 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR336 : SectionOK floorAt 336 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR348 : SectionOK floorAt 348 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR360 : SectionOK floorAt 360 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR372 : SectionOK floorAt 372 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR377 : SectionOK floorAt 377 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR380 : SectionOK floorAt 380 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR384 : SectionOK floorAt 384 9 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR393 : SectionOK floorAt 393 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR395 : SectionOK floorAt 395 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR397 : SectionOK floorAt 397 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR400 : SectionOK floorAt 400 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR404 : SectionOK floorAt 404 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR408 : SectionOK floorAt 408 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR413 : SectionOK floorAt 413 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR415 : SectionOK floorAt 415 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR419 : SectionOK floorAt 419 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR431 : SectionOK floorAt 431 11 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR442 : SectionOK floorAt 442 8 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR450 : SectionOK floorAt 450 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR451 : SectionOK floorAt 451 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR452 : SectionOK floorAt 452 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR453 : SectionOK floorAt 453 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR456 : SectionOK floorAt 456 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR0 : SectionOK jobTest 0 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR24 : SectionOK jobTest 24 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR48 : SectionOK jobTest 48 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR72 : SectionOK jobTest 72 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR96 : SectionOK jobTest 96 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR120 : SectionOK jobTest 120 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR144 : SectionOK jobTest 144 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR168 : SectionOK jobTest 168 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR192 : SectionOK jobTest 192 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR216 : SectionOK jobTest 216 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR240 : SectionOK jobTest 240 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR264 : SectionOK jobTest 264 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR288 : SectionOK jobTest 288 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR312 : SectionOK jobTest 312 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR336 : SectionOK jobTest 336 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR360 : SectionOK jobTest 360 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR384 : SectionOK jobTest 384 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR408 : SectionOK jobTest 408 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR432 : SectionOK jobTest 432 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR456 : SectionOK jobTest 456 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR480 : SectionOK jobTest 480 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR504 : SectionOK jobTest 504 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR528 : SectionOK jobTest 528 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR552 : SectionOK jobTest 552 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR576 : SectionOK jobTest 576 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR600 : SectionOK jobTest 600 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR624 : SectionOK jobTest 624 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR648 : SectionOK jobTest 648 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR672 : SectionOK jobTest 672 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR696 : SectionOK jobTest 696 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR720 : SectionOK jobTest 720 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR744 : SectionOK jobTest 744 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR768 : SectionOK jobTest 768 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR792 : SectionOK jobTest 792 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR816 : SectionOK jobTest 816 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR840 : SectionOK jobTest 840 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR864 : SectionOK jobTest 864 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR888 : SectionOK jobTest 888 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR912 : SectionOK jobTest 912 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR936 : SectionOK jobTest 936 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR960 : SectionOK jobTest 960 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR984 : SectionOK jobTest 984 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1008 : SectionOK jobTest 1008 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1032 : SectionOK jobTest 1032 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1056 : SectionOK jobTest 1056 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1080 : SectionOK jobTest 1080 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1104 : SectionOK jobTest 1104 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1128 : SectionOK jobTest 1128 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1152 : SectionOK jobTest 1152 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1176 : SectionOK jobTest 1176 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1200 : SectionOK jobTest 1200 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1224 : SectionOK jobTest 1224 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1248 : SectionOK jobTest 1248 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1272 : SectionOK jobTest 1272 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1296 : SectionOK jobTest 1296 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1320 : SectionOK jobTest 1320 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1344 : SectionOK jobTest 1344 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1368 : SectionOK jobTest 1368 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1392 : SectionOK jobTest 1392 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1416 : SectionOK jobTest 1416 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1440 : SectionOK jobTest 1440 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1464 : SectionOK jobTest 1464 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1488 : SectionOK jobTest 1488 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1512 : SectionOK jobTest 1512 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1536 : SectionOK jobTest 1536 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1560 : SectionOK jobTest 1560 24 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma pR1584 : SectionOK jobTest 1584 9 := rangeSound (by decide +kernel)
lemma allFloors : SectionOK floorAt 0 457 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR0) (sectionAppend (fR12) (fR24))) (sectionAppend (fR36) (sectionAppend (fR48) (fR60)))) (sectionAppend (sectionAppend (fR72) (sectionAppend (fR84) (fR96))) (sectionAppend (fR108) (sectionAppend (fR120) (fR132))))) (sectionAppend (sectionAppend (sectionAppend (fR144) (sectionAppend (fR156) (fR168))) (sectionAppend (fR180) (sectionAppend (fR192) (fR204)))) (sectionAppend (sectionAppend (fR216) (sectionAppend (fR228) (fR240))) (sectionAppend (sectionAppend (fR252) (fR264)) (sectionAppend (fR276) (fR288)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR300) (sectionAppend (fR312) (fR324))) (sectionAppend (fR336) (sectionAppend (fR348) (fR360)))) (sectionAppend (sectionAppend (fR372) (sectionAppend (fR377) (fR380))) (sectionAppend (sectionAppend (fR384) (fR393)) (sectionAppend (fR395) (fR397))))) (sectionAppend (sectionAppend (sectionAppend (fR400) (sectionAppend (fR404) (fR408))) (sectionAppend (fR413) (sectionAppend (fR415) (fR419)))) (sectionAppend (sectionAppend (fR431) (sectionAppend (fR442) (fR450))) (sectionAppend (sectionAppend (fR451) (fR452)) (sectionAppend (fR453) (fR456))))))
lemma floorValue (i : Nat) (h : i < 457) : LowU true (domain i).1 target (domain i).2 := floorTableSound allFloors i h
lemma verified : verifiedPrices target prices := by
  have bounds : priceIndices.all (fun i => i < 457) = true := by decide +kernel
  exact pricesFromIndices (fun i hi => floorValue i (of_decide_eq_true (List.all_eq_true.mp bounds _ hi)))
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma preparedOK : ∀ b ∈ prepared, ∀ v ∈ b, ValidTicket full64 target v :=
  ready_prices verified (by decide +kernel)
lemma allJobs : SectionOK jobTest 0 1593 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR0) (pR24)) (sectionAppend (pR48) (pR72))) (sectionAppend (sectionAppend (pR96) (pR120)) (sectionAppend (pR144) (pR168)))) (sectionAppend (sectionAppend (sectionAppend (pR192) (pR216)) (sectionAppend (pR240) (pR264))) (sectionAppend (sectionAppend (pR288) (pR312)) (sectionAppend (pR336) (pR360))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR384) (pR408)) (sectionAppend (pR432) (pR456))) (sectionAppend (sectionAppend (pR480) (pR504)) (sectionAppend (pR528) (pR552)))) (sectionAppend (sectionAppend (sectionAppend (pR576) (pR600)) (sectionAppend (pR624) (pR648))) (sectionAppend (sectionAppend (pR672) (pR696)) (sectionAppend (pR720) (sectionAppend (pR744) (pR768))))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR792) (pR816)) (sectionAppend (pR840) (pR864))) (sectionAppend (sectionAppend (pR888) (pR912)) (sectionAppend (pR936) (pR960)))) (sectionAppend (sectionAppend (sectionAppend (pR984) (pR1008)) (sectionAppend (pR1032) (pR1056))) (sectionAppend (sectionAppend (pR1080) (pR1104)) (sectionAppend (pR1128) (sectionAppend (pR1152) (pR1176)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR1200) (pR1224)) (sectionAppend (pR1248) (pR1272))) (sectionAppend (sectionAppend (pR1296) (pR1320)) (sectionAppend (pR1344) (pR1368)))) (sectionAppend (sectionAppend (sectionAppend (pR1392) (pR1416)) (sectionAppend (pR1440) (pR1464))) (sectionAppend (sectionAppend (pR1488) (pR1512)) (sectionAppend (pR1536) (sectionAppend (pR1560) (pR1584)))))))
lemma allExcluded : ∀ i < 1593, ∀ h, lookupBlock headers i = some h → Excludes target (valuesOf symbols 8 h) :=
  table_sound_ultra oppT_eq preparedOK (fun i hi => sectionResult allJobs i (Nat.zero_le _) (by simpa using hi))

lemma root2 : Excludes target (11, 2, varTabs) := by
  have h := allExcluded 1592 (by decide) 0x5040302010062b (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010062b = (11, 2, varTabs) := by decide +kernel
  exact e ▸ h

lemma root3 : Excludes target (10, 3, varTabs) := by
  have h := allExcluded 275 (by decide) 0x5040302010063a (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010063a = (10, 3, varTabs) := by decide +kernel
  exact e ▸ h

lemma exactLower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 14 ≤ s := by
  apply assembleLower3 (r := 0xffffffffffff0000) (k := 14) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (floorValue 456 (by decide)) _ root2 root3 s hs
  intro C legal computes
  exact markov2_of_chain (p0 := 8) (p1 := 10) (p2 := 14) (p3 := 15) legal computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Desk127870

end PEqualNP.Outside.V_meta_127870__k14

theorem PEqualNP.Outside.V_meta_127870__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127870__k14.CircuitTable127870.upper, PEqualNP.Outside.V_meta_127870__k14.Desk127870.exactLower⟩
