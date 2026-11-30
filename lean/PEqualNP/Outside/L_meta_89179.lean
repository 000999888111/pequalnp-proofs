import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_89179.XferQ7
namespace Dual
open PEqualNP.CircuitLowerBounds
def dualGate (k : ℕ) : Gate → Gate
  | ⟨GateOp.and,l⟩=>if l.all (fun i=>decide (i < k)) then ⟨GateOp.or,l⟩ else ⟨GateOp.and,[]⟩
  | ⟨GateOp.or,l⟩=>⟨GateOp.and,l.filter (fun i=>decide (i < k))⟩
  | ⟨GateOp.not,l⟩=>if l.headD k < k then ⟨GateOp.not,l⟩ else ⟨GateOp.or,[]⟩
  | ⟨GateOp.mod m,l⟩=>⟨GateOp.mod m,l⟩
  | ⟨GateOp.maj,l⟩=>⟨GateOp.maj,l⟩
def dualList : ℕ → List Gate → List Gate
  | _,[]=>[]
  | k,g :: gs=>dualGate k g :: dualList (k + 1) gs
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]
lemma Za (L : List Bool) (v : Bool) (j : ℕ) (hj : j < L.length) :
    (L ++ [v]).getD j false = L.getD j false:=by
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hj]
lemma QN (L : List Bool) (v : Bool) (k : ℕ) (hk : L.length = k) :
    (L ++ [v]).getD k false = v:=by
  subst hk
  simp
lemma any_neg (l : List ℕ) (k : ℕ) (W W' : List Bool)
    (hneg : ∀ i < k,W'.getD i false = !(W.getD i false)) (hl : ∀ i ∈ l,i < k) :
    (l.map fun i=>W'.getD i false).any id = !((l.map fun i=>W.getD i false).all id):=by
  induction l with
  | nil=>rfl
  | cons a t ih =>
    simp only [List.map_cons,List.any_cons,List.all_cons,id_eq]
    rw [ih (fun i hi=>hl i (List.mem_cons_of_mem _ hi)),hneg a (hl a List.mem_cons_self)]
    cases W.getD a false <;> simp
lemma all_neg (l : List ℕ) (k : ℕ) (W W' : List Bool)
    (hneg : ∀ i < k,W'.getD i false = !(W.getD i false))
    (hbig : ∀ i,k ≤ i → W.getD i false = false) :
    ((l.filter fun i=>decide (i < k)).map fun i=>W'.getD i false).all id =
      !((l.map fun i=>W.getD i false).any id):=by
  induction l with
  | nil=>rfl
  | cons a t ih =>
    by_cases ha : a < k
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons,List.any_cons,List.all_cons,id_eq]
      rw [ih,hneg a ha]
      cases W.getD a false <;> simp
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons,List.any_cons,id_eq]
      rw [ih,hbig a (by omega)]
      simp
lemma gate_dual (k : ℕ) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (W W' : List Bool) (hW : W.length = k)
    (hneg : ∀ i < k,W'.getD i false = !(W.getD i false)) :
    (dualGate k g).op.eval ((dualGate k g).inputs.map fun i=>W'.getD i false) =
      !(g.op.eval (g.inputs.map fun i=>W.getD i false)):=by
  have hbig : ∀ i,k ≤ i → W.getD i false = false:=by
    intro i hi
    rw [List.getD_eq_default _ _ (by omega)]
  obtain ⟨op,l⟩:=g
  simp only at hg
  rcases hg with h | h | h <;> subst h
  · by_cases hall : l.all (fun i=>decide (i < k)) = true
    · simp only [dualGate,hall,ite_true,GateOp.eval]
      apply any_neg l k W W' hneg
      intro i hi
      rw [List.all_eq_true] at hall
      simpa using hall i hi
    · simp only [dualGate,hall,GateOp.eval]
      simp only [Bool.false_eq_true,ite_false,List.map_nil,List.all_nil]
      have hex : ∃ i ∈ l,¬ i < k:=by
        simp only [List.all_eq_true,decide_eq_true_eq,not_forall] at hall
        obtain ⟨i,hi,hik⟩:=hall
        exact ⟨i,hi,hik⟩
      obtain ⟨i,hi,hik⟩:=hex
      have hf : (l.map fun i=>W.getD i false).all id = false:=by
        rw [Bool.eq_false_iff]
        intro hcon
        rw [List.all_eq_true] at hcon
        have h1:=hcon (W.getD i false) (List.mem_map_of_mem hi)
        rw [hbig i (by omega)] at h1
        simp at h1
      rw [hf]
      rfl
  · simp only [dualGate,GateOp.eval]
    exact all_neg l k W W' hneg hbig
  · cases l with
    | nil =>
      simp [dualGate,GateOp.eval]
    | cons a t =>
      by_cases ha : a < k
      · simp only [dualGate,List.headD_cons,ha,ite_true,GateOp.eval,List.map_cons]
        rw [hneg a ha]
      · simp only [dualGate,List.headD_cons,ha,ite_false,GateOp.eval,List.map_cons]
        rw [hbig a (by omega)]
        rfl
lemma fold_dual (gs : List Gate)
    (hg : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∀ (k : ℕ) (W W' : List Bool),W.length = k → W'.length = k →
      (∀ i < k,W'.getD i false = !(W.getD i false)) →
      ∀ i < k + gs.length,
        ((dualList k gs).foldl step W').getD i false = !((gs.foldl step W).getD i false):=by
  induction gs with
  | nil =>
    intro k W W' hW hW' hneg i hi
    simp only [List.length_nil,Nat.add_zero] at hi
    exact hneg i hi
  | cons g gs ih =>
    intro k W W' hW hW' hneg i hi
    simp only [dualList,List.foldl_cons]
    apply ih (fun g' hg'=>hg g' (List.mem_cons_of_mem _ hg')) (k + 1)
    · simp [step,hW]
    · simp [step,hW']
    · intro j hj
      by_cases hjk : j < k
      · rw [step,step,Za _ _ _ (by omega),Za _ _ _ (by omega)]
        exact hneg j hjk
      · have hj' : j = k:=by omega
        subst hj'
        rw [step,step,QN _ _ _ hW,QN _ _ _ hW']
        exact gate_dual j g (hg g List.mem_cons_self) W W' hW hneg
    · simp only [List.length_cons] at hi
      omega
lemma dualList_length : ∀ (k : ℕ) (gs : List Gate),(dualList k gs).length = gs.length
  | _,[]=>rfl
  | k,g :: gs=>by simp [dualList,dualList_length (k + 1) gs]
lemma mem_dualList : ∀ (gs : List Gate) (k : ℕ) (g' : Gate),g' ∈ dualList k gs →
    ∃ k' : ℕ,∃ g ∈ gs,g' = dualGate k' g:=by
  intro gs
  induction gs with
  | nil =>
    intro k g' h
    simp [dualList] at h
  | cons g gs ih =>
    intro k g' h
    simp only [dualList,List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k,g,List.mem_cons_self,h⟩
    · obtain ⟨k',g0,hg0,he⟩:=ih (k + 1) g' h
      exact ⟨k',g0,List.mem_cons_of_mem _ hg0,he⟩
lemma getElem?_dualList : ∀ (gs : List Gate) (k i : ℕ),
    (dualList k gs)[i]? = (gs[i]?).map (dualGate (k + i)):=by
  intro gs
  induction gs with
  | nil =>
    intro k i
    simp [dualList]
  | cons g gs ih =>
    intro k i
    cases i with
    | zero=>simp [dualList]
    | succ i =>
      simp only [dualList,List.getElem?_cons_succ]
      rw [ih (k + 1) i]
      congr 2
      omega
lemma dualGate_ok (k : ℕ) (g : Gate)
    (h : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ((dualGate k g).op = GateOp.and ∨ (dualGate k g).op = GateOp.or ∨
      (dualGate k g).op = GateOp.not) ∧ (dualGate k g).inputs.length ≤ 2:=by
  obtain ⟨op,l⟩:=g
  obtain ⟨hop,hl⟩:=h
  simp only at hop hl
  rcases hop with h | h | h <;> subst h
  · simp only [dualGate]
    split <;> simp [hl]
  · simp only [dualGate]
    refine ⟨by simp,?_⟩
    exact le_trans (List.length_filter_le _ _) hl
  · simp only [dualGate]
    split <;> simp [hl]
lemma dualGate_not (k : ℕ) (g : Gate) (h : (dualGate k g).op = GateOp.not) :
    g.op = GateOp.not:=by
  obtain ⟨op,l⟩:=g
  cases op with
  | and =>
    simp only [dualGate] at h
    split at h <;> simp at h
  | or=>simp [dualGate] at h
  | not=>rfl
  | mod m=>simp [dualGate] at h
  | maj=>simp [dualGate] at h
end Dual
namespace Relabel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma QN {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S:=by
  simp
def YC (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w,h⟩ : ℕ) else w - n + m
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (YC n m π)⟩
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π),YC n m π C.output⟩
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ,W'.getD (YC n m π w) false = W.getD w false
lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)):=by
  obtain ⟨h1,h2,h3⟩:=h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i=>W'.getD i false)
      = g.op.eval (g.inputs.map fun i=>W.getD i false):=by
    simp only [relGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega,by simp [step]; omega,?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : YC n m π w < W'.length:=by
      unfold YC
      split
      · have:=(π ⟨w,by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : YC n m π w = W'.length:=by
      unfold YC
      split
      · omega
      · omega
    rw [he,hw,QN,QN]
  · have hge : W'.length + 1 ≤ YC n m π w:=by
      unfold YC
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W'):=by
  induction gs with
  | nil=>intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)
lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
  refine ⟨by simp,by simp; omega,?_⟩
  intro w
  unfold YC
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp; omega)]
lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x=>h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩:=hc
  refine ⟨relabel n m π C,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
end Relabel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def dualCircuit (n : ℕ) (C : Circuit) : Circuit :=
  ⟨Dual.dualList n C.gates,C.output⟩
private theorem dualSize (n : ℕ) (C : Circuit) :
    (dualCircuit n C).size = C.size :=
  Dual.dualList_length n C.gates
private theorem dualFit {n : ℕ} {C : Circuit} (h : FanInTwo C) :
    FanInTwo (dualCircuit n C):=by
  intro g hg
  obtain ⟨k,a,ha,rfl⟩:=Dual.mem_dualList C.gates n g hg
  exact Dual.dualGate_ok k a (h a ha)
private theorem YR {n : ℕ} {C : Circuit} (h : Monotone2 C) :
    Monotone2 (dualCircuit n C):=by
  intro g hg
  obtain ⟨k,a,ha,rfl⟩:=Dual.mem_dualList C.gates n g hg
  obtain ⟨op,cap⟩:=h a ha
  change a.op = GateOp.and ∨ a.op = GateOp.or at op
  have valid:=Dual.dualGate_ok k a ⟨op.elim Or.inl (Or.inr ∘ Or.inl),cap⟩
  refine ⟨?_,valid.2⟩
  change (Dual.dualGate k a).op = GateOp.and ∨ (Dual.dualGate k a).op = GateOp.or
  rcases valid.1 with hh | hh | hh
  · exact Or.inl hh
  · exact Or.inr hh
  · have z:=Dual.dualGate_not k a hh
    rw [z] at op
    cases op <;> contradiction
private theorem monoFit {C : Circuit} (h : Monotone2 C) : FanInTwo C:=by
  intro g hg
  obtain ⟨op,cap⟩:=h g hg
  change g.op = GateOp.and ∨ g.op = GateOp.or at op
  exact ⟨op.elim Or.inl (Or.inr ∘ Or.inl),cap⟩
private theorem runLength (gs : List Gate) (w : List Bool) :
    (gs.foldl Dual.step w).length = w.length + gs.length:=by
  induction gs generalizing w with
  | nil=>simp
  | cons g gs ih =>
      simp only [List.foldl_cons,ih,Dual.step,List.length_append,List.length_cons,List.length_nil]
      omega
private theorem Yy {n : ℕ} {C : Circuit} {x : Fin n → Bool}
    (h : C.eval (List.ofFn x) = true) : C.output < n + C.gates.length:=by
  have len : (C.gates.foldl Dual.step (List.ofFn x)).length = n + C.gates.length:=by
    rw [runLength,List.length_ofFn]
  by_contra! hbig
  change (C.gates.foldl Dual.step (List.ofFn x)).getD C.output false = true at h
  rw [List.getD_eq_default _ _ (by omega)] at h
  contradiction
private theorem Kv {n : ℕ} {C : Circuit} (fit : FanInTwo C)
    (existsTrue : ∃ x : Fin n → Bool,C.eval (List.ofFn x) = true) (x : Fin n → Bool) :
    (dualCircuit n C).eval (List.ofFn x) =
      !(C.eval (List.ofFn (fun i : Fin n=>!x i))):=by
  obtain ⟨y,hy⟩:=existsTrue
  have opposite : ∀ i < n,(List.ofFn x).getD i false =
      !((List.ofFn (fun i : Fin n=>!x i)).getD i false):=by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  exact Dual.fold_dual C.gates (fun g hg=>(fit g hg).1) n
    (List.ofFn (fun i : Fin n=>!x i)) (List.ofFn x) (by simp) (by simp)
    opposite C.output (Yy hy)
private theorem Yj {n m : ℕ} (π : Fin n → Fin m) {C : Circuit}
    (h : Monotone2 C) : Monotone2 (Relabel.relabel n m π C):=by
  intro g hg
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hg
  exact ⟨(h a ha).1,by simpa [Relabel.relGate] using (h a ha).2⟩
private theorem Z6 {n m : ℕ} (π : Fin n → Fin m) (C : Circuit)
    (x : Fin m → Bool) :
    (Relabel.relabel n m π C).eval (List.ofFn x) = C.eval (List.ofFn (x ∘ π)) :=
  (Relabel.rel_fold n m π C.gates _ _ (Relabel.rel_init n m π x)).2.2 C.output
theorem dualPerm (P R : (Fin 6 → Bool) → Bool) (σ τ : Fin 6 → Fin 6)
    (refEval : ∀ x : Fin 6 → Bool,(!(P (fun i=>!(x (σ i))))) = R x)
    (targetEval : ∀ x : Fin 6 → Bool,(!(R (fun i=>!(x (τ i))))) = P x)
    (targetTrue : P (fun _=>true) = true) (referenceTrue : R (fun _=>true) = true)
    (solve : ∀ s : ℕ,HasCircuitSize 6 R s → ∃ D : Circuit,Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin 6 → Bool,D.eval (List.ofFn x) = R x)
    (s : ℕ) (h : HasCircuitSize 6 P s) :
    ∃ C : Circuit,Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = P x:=by
  obtain ⟨C,fit,sz,eval⟩:=h
  have hTrue : ∃ x : Fin 6 → Bool,C.eval (List.ofFn x) = true :=
    ⟨fun _=>true,(eval _).trans targetTrue⟩
  have source : HasCircuitSize 6 R s:=by
    have hOld : HasCircuitSize 6 (fun x=>!(P (fun i=>!x i))) s:=by
      refine ⟨dualCircuit 6 C,dualFit fit,?_,?_⟩
      · rwa [dualSize]
      · intro x
        rw [Kv fit hTrue,eval]
    obtain ⟨D,good,sizeD,evalD⟩ :=
      Relabel.relabel_size σ (fun x=>!(P (fun i=>!x i))) s hOld
    exact ⟨D,good,sizeD,fun x=>(evalD x).trans (refEval x)⟩
  obtain ⟨B,mono,sizeB,evalB⟩:=solve s source
  have bTrue : ∃ x : Fin 6 → Bool,B.eval (List.ofFn x) = true :=
    ⟨fun _=>true,(evalB _).trans referenceTrue⟩
  refine ⟨Relabel.relabel 6 6 τ (dualCircuit 6 B),
    Yj τ (YR mono),?_,?_⟩
  · change ((Dual.dualList 6 B.gates).map (Relabel.relGate 6 6 τ)).length ≤ s
    rw [List.length_map,Dual.dualList_length]
    exact sizeB
  · intro x
    rw [Z6,Kv (monoFit mono) bTrue,evalB]
    exact targetEval x
theorem permOnly (P R : (Fin 6 → Bool) → Bool) (σ τ : Fin 6 → Fin 6)
    (refEval : ∀ x : Fin 6 → Bool,P (fun i=>x (σ i)) = R x)
    (targetEval : ∀ x : Fin 6 → Bool,R (fun i=>x (τ i)) = P x)
    (solve : ∀ s : ℕ,HasCircuitSize 6 R s → ∃ D : Circuit,Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin 6 → Bool,D.eval (List.ofFn x) = R x)
    (s : ℕ) (h : HasCircuitSize 6 P s) :
    ∃ C : Circuit,Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = P x:=by
  have source : HasCircuitSize 6 R s:=by
    obtain ⟨D,good,sizeD,evalD⟩:=Relabel.relabel_size σ P s h
    exact ⟨D,good,sizeD,fun x=>(evalD x).trans (refEval x)⟩
  obtain ⟨B,mono,sizeB,evalB⟩:=solve s source
  refine ⟨Relabel.relabel 6 6 τ B,Yj τ mono,?_,?_⟩
  · change (B.gates.map (Relabel.relGate 6 6 τ)).length ≤ s
    rw [List.length_map]
    exact sizeB
  · intro x
    rw [Z6,evalB]
    exact targetEval x
end PEqualNP.Outside.L_meta_89179.XferQ7
namespace PEqualNP.Outside.L_meta_89179
variable {R:ℕ->ℕ}
abbrev br (a b c:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) a b c
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma QD (d:Bool) (a b:ℕ):op d a b=op d b a:=by
 cases d<;>simp [op,Nat.and_comm,Nat.or_comm]
lemma Qp (d:Bool) (a b i:ℕ):(op d a b).testBit i=bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp [op]
lemma Ju (d:Bool) (a:ℕ):op d a a=a:=by cases d<;>simp [op]
def Al (R:ℕ->ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:=by unfold Al at *;rwa [Nat.and_comm]
def Z0:ℕ->ℕ:=fun _=>0
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:=by simp [Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b →
  Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):∀ {q':ℕ} {S':Set ℕ},q ≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩
  exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ->ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀ d a b,Al R d a b->Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):Sol Z0 m T q S:=h.rel fun d a b _=>al0 d a b
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) →
  Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) →
  Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):∃ k ≤ q,∃ t,∃ S0:Finset ℕ,(S0:Set ℕ)⊆S/\Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact ⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | ⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [Ju] at hs
      exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
    refine ⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | ⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
inductive Steps (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T∈S->Steps m T 0 0 S
 | un {q u S a}:a∈S->Steps m T q u (insert (a^^^m) S)->Steps m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S->b∈S->Steps m T q u (insert (op d a b) S)->Steps m T (q+1) u S
lemma Steps.widen {m T q u S} (h:Steps m T q u S):∀ {S'},S⊆S'->Steps m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.sol {m T q u S} (h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (al0 _ _ _) ih
lemma Steps.signCount {m T q u S} (h:Steps m T q u S):u ≤ q:=by
 induction h<;>omega
lemma Live.steps {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Steps m T k t (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Steps.liveCount {m T q u S} (h:Steps m T q u S):∃ k t,∃ S0:Finset ℕ,k ≤ q/\t ≤ u/\u+k ≤ q+t∧(S0:Set ℕ)⊆S/\Live Z0 m T k t S0:=by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx;simp at hx;rcases hx with rfl | ⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [Ju] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
    intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
def NoShort (m T k t:ℕ) (A:Set ℕ):Prop :=
 ∀ q u,u ≤ t->q+t < k+u+(if u < t then 1 else 0)->¬ Steps m T q u A
lemma NoShort.mono {m T k t:ℕ} {A B:Set ℕ} (h:NoShort m T k t B) (hAB:A⊆B):NoShort m T k t A :=
 fun q u hu hq st=>h q u hu hq (st.widen hAB)
lemma NoShort.of_noSol {m T k t:ℕ} {A:Set ℕ} (h:∀ q < k,¬ Sol Z0 m T q A):NoShort m T k t A:=by
 intro q u hu hq st
 have hqk:q < k:=by split_ifs at hq<;>omega
 exact h q hqk st.sol
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S∪{0,m}
lemma Qw {m:ℕ} {S S':Set ℕ} (h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma Qd (m:ℕ) (S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃ U,S=insert a U/\S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b/\∃ U,S=insert a (insert b U)/\S'=insert (op d a b) U/\Al R d a b
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S'):Live R m T (k+1) (t+1) S:=by obtain ⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S'):Live R m T (k+1) t S:=by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':=by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,Finset.insert_comm _ _ _,by rw [QD],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a∈S/\S'⊆insert (a^^^m) S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):a∈S/\b∈S/\S'⊆insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R:ℕ->ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S/\NoShort m T k t (C m S)
lemma Un.steps {m T a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Steps m T q u (C m S')):Steps m T (q+1) (u+1) (C m S):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (Qd _ _ (by simpa using ha)) (hs.widen ?_)
 intro x hx
 rcases hx with hx | hx
 . have:=hsub hx;simp at this
   rcases this with rfl | h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Steps m T q u (C m S')):Steps m T (q+1) u (C m S):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (Qd _ _ (by simpa using ha)) (Qd _ _ (by simpa using hb)) (hs.widen ?_)
 intro x hx
 rcases hx with hx | hx
 . have:=hsub hx;simp at this
   rcases this with rfl | h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') (hm:NoShort m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨hl,fun q u hu hq hs=>hm (q+1) (u+1) (by omega) (by split_ifs at hq ⊢<;>omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') (hm:NoShort m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨hl,fun q u hu hq hs=>hm (q+1) u hu (by split_ifs at hq ⊢<;>omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') (hm:NoShort m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg
 apply hm k t (by omega) (by simp;omega)
 refine hl.steps.widen fun x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl | h'
 . exact hg
 . exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') (hm:NoShort m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg
 apply hm k t le_rfl (by simp)
 refine hl.steps.widen fun x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl | h'
 . exact hg
 . exact Or.inl h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:Finset ℕ},Min R m T k t S->S.card+t ≤ k+1/\t ≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have ih:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a (insert b U)
  have h2:=Finset.card_insert_le b U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n):Un m c (phi a n X) (phi a n X'):=by
 obtain ⟨U,rfl,rfl⟩:=h
 refine ⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n) (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):=by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp [phi]<;>grind
lemma Yi {m a:ℕ} {X:Finset ℕ} (h:a^^^m∈X):Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw [Finset.insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m∉S):phi a (a^^^m) S'=S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [phi,hn.2]
lemma Kl {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n∈X) (h1:c≠n):n∈X':=by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma YO {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n∈X) (h1:b≠n) (h2:c≠n):n∈X':=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 simp at hn ⊢;rcases hn with h | h | h
 . exact absurd h.symm h1
 . exact absurd h.symm h2
 . exact Or.inr h
lemma Z7 {m T:ℕ}:∀ (k t:ℕ) (S:Finset ℕ),Min R m T k t S->2 ≤ S.card → (∃ k0 d a b S1,k=k0+1/\Bi R d a b S S1/\Live R m T k0 t S1)∨(∃ k0 t0 a d c S1 S2,k=k0+2/\t=t0+1/\Un m a S S1/\Bi R d (a^^^m) c S1 S2/\Live R m T k0 t0 S2)∨(∃ k0 t0 a a' d S1 S2 S3,k=k0+3/\t=t0+2/\Un m a S S1/\a'≠a^^^m/\Un m a' S1 S2∧Bi R d (a^^^m) (a'^^^m) S2 S3/\Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc
 obtain ⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:=hu.fresh hl hm
  have hn:a^^^m∉insert a U:=fun h=>hf (Qd _ _ (by simpa using h))
  have hmin:=hu.min hl hm
  have hxx:∀ c:ℕ,c^^^m^^^m=c:=fun c=>by simp
  have hc':2 ≤ (insert (a^^^m) U).card:=by
    have h1:=Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem (fun h=>hn (by simp [h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have hnS1:a^^^m∈S1:=by rw [<- hS1];simp
  have hst:=phi_start hu hn
  have dbl:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m/\c^^^m≠a^^^m:=by
    intro c k2 t2 S2 h2 hl2 hk ht2
    constructor
    . rintro rfl
      have hsub:=h2.sub.2
      rw [hxx] at hsub
      apply hm (k2+1) (t2+1) (by omega) (by split_ifs<;>omega)
      refine .un (a:=a) (Qd _ _ (by simp)) (hl2.steps.widen fun x hx=>?_)
      have h3:=hsub hx
      have h4:x∈insert a (insert (a^^^m) U):=by rw [hS1];exact h3
      simp at h4
      rcases h4 with rfl | rfl | h4
      . exact Or.inr (Qd _ _ (by simp))
      . exact Or.inl rfl
      . exact Or.inr (Qd _ _ (by simp [h4]))
    . intro e
      exact h2.fresh hl2 (by rw [<- hk,<- ht2];exact hmin.2) (Qd _ _ (by rw [e];simpa using hnS1))
  rcases ih k (by omega) t S1 hmin hc' with
    ⟨k0,d,x,y,S2,rfl,hb,hl2⟩ | ⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
    ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  . by_cases hx:x=a^^^m
    . subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    . subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=fun e=>hb.fresh hl2 hmin.2 (Qd _ _ (by rw [e];simpa using hnS1))
    refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
    . rw [<- hst];exact phi_bi hb hx hy hg
    . exact (Yi (YO hb hnS1 hx hy)).live hl2
  . have hb1:=hb.live hl2
    obtain ⟨n1,n2⟩:=dbl h1 hb1 rfl rfl
    have hm2:=h1.min hb1 hmin.2
    by_cases hy:y=a^^^m
    . subst hy
      exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have hk2:=Kl h1 hnS1 n1
    have hg:op d (c^^^m) y≠a^^^m:=fun e=>hb.fresh hl2 hm2.2 (Qd _ _ (by rw [e];simpa using hk2))
    refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
    . rw [<- hst];exact phi_un h1 n1 n2
    . exact (Yi (YO hb hk2 n2 hy)).live hl2
  . have hb1:=hb.live hl2
    have hb2:=h2.live hb1
    obtain ⟨n1,n2⟩:=dbl h1 hb2 rfl rfl
    have hm2:=h1.min hb2 hmin.2
    have hk2:=Kl h1 hnS1 n1
    have hm3:=h2.min hb1 hm2.2
    have n3:c'≠a^^^m:=by
      rintro rfl
      have hsub:=h2.sub.2
      rw [hxx] at hsub
      obtain ⟨hcS,hsub1⟩:=h1.sub
      have hcS':c∈insert a U:=by
        have:c∈insert (a^^^m) U:=by rw [hS1];exact hcS
        simp at this ⊢;exact Or.inr (this.resolve_left n1)
      apply hm (k0+1+1+1) (t0+2) (by omega) (by split_ifs<;>omega)
      refine .un (a:=a) (Qd _ _ (by simp)) (.un (a:=c) (Or.inr (Qd _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx=>?_))
      have h3:x=a\/x=c^^^m\/x∈S1:=by
        have:=hsub hx;simp at this
        rcases this with h | h
        . exact Or.inl h
        . have:=hsub1 h;simp at this;exact Or.inr this
      rcases h3 with rfl | rfl | h3
      . exact Or.inr (Or.inr (Qd _ _ (by simp)))
      . exact Or.inl rfl
      . rw [<- hS1] at h3;simp at h3
        rcases h3 with rfl | h3
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Qd _ _ (by simp [h3])))
    have n4:c'^^^m≠a^^^m:=fun e=>h2.fresh hb1 hm2.2 (Qd _ _ (by rw [e];simpa using hk2))
    have hk3:=Kl h2 hk2 n3
    have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=fun e=>hb.fresh hl2 hm3.2 (Qd _ _ (by rw [e];simpa using hk3))
    refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
      phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
    . rw [<- hst];exact phi_un h1 n1 n2
    . exact (Yi (YO hb hk3 n2 n4)).live hl2
lemma JY (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp [Qp]<;>grind
lemma Q3 {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (fun x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma QZ {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma YM {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n∈C n S:=by
 rcases h with h | h<;>simp [C,h]
lemma YN {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)↔Cst n a:=by
 unfold Cst;rw [Q3 hn]
 constructor
 . rintro (h | h)
   . right;have:=congrArg (.^^^n) h;simpa using this
   . left;have:=congrArg (.^^^n) h;simpa using this
 . rintro (h | h)<;>simp [h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a):op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw [JY]
 rcases ha with h | h<;>rw [h]<;>cases d
 . left;simp [op]
 . right;right;simp [op]
 . right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 . right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases op_cst (b:=b) d ha with h | h | h
 . exact Or.inl h
 . exact Or.inr h
 . unfold Cst at hb ⊢;rw [h];exact hb
lemma Yh {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a\/Cst n b) (ha:a∈S) (hb:b∈S):op d a b&&&n∈C n (Im n S):=by
 rcases h with h | h
 . rcases op_cst (b:=b) d h with e | e | e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact QZ hb
 . rw [QD]
   rcases op_cst (b:=a) d h with e | e | e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact QZ ha
lemma QK {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S'⊆insert g S) (hg:g&&&n∈Q) (hQ:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩ | hx)
 . have:=h hy;simp at this
   rcases this with rfl | h'
   . exact hg
   . exact hQ (QZ h')
 . exact hQ (Or.inr hx)
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (QZ ha) (hs.mono le_rfl (QK hsub ?_ (Set.subset_insert _ _)))
 rw [Q3 hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (QZ ha) (QZ hb) (al0 _ _ _) (hs.mono le_rfl (QK hsub ?_ (Set.subset_insert _ _)))
 rw [JY];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (QK h.sub.2 (YM ((YN hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (QK h.sub.2.2 (Yh d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):∃ q,q+(S.filter (Cst n)).card ≤ k/\Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (QZ (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];. simp
  intro x hx;simp at hx;subst hx
  rintro (h | h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,?_,hu.kill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,?_,hu.im hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,?_,hu.kill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,?_,hu.im hs⟩
      rw [ite_eq_right hcb];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (QZ ha) (hs.widen (QK hsub ?_ (Set.subset_insert _ _)))
 rw [Q3 hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (QZ ha) (QZ hb) (hs.widen (QK hsub ?_ (Set.subset_insert _ _)))
 rw [JY];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (QK h.sub.2 (YM ((YN hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b) (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (QK h.sub.2.2 (Yh d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):∃ q u,u ≤ t/\q+(S.filter (Cst n)).card+t ≤ k+u/\Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,0,le_rfl,?_,.done (QZ (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];. simp
  intro x hx;simp at hx;subst hx
  rintro (h | h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left ((YN hn).2 hc),Finset.card_insert_of_notMem (by simp [hf])] at hq
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
      rw [ite_eq_right hcb];omega
end countProjection
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀ x∈S,x&&&m=x) (h:Min R m T k t S):0∉S/\m∉S:=by
 obtain ⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa [hT]) (by rwa [hT])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  . rintro ⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw [this];exact hy
  . intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key:∀ x∈S,¬ Cst m x:=by
  intro x hx hc
  have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q u hu (by split_ifs<;>omega) hs
 exact ⟨fun h0=>key 0 h0 (Or.inl (by simp)),fun h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def Qa (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃ w∈S,sepb N (Qa t) w i=true:=by
 induction h with
 | stop=>exact ⟨T,by simp,by simp [sepb,Qa,t1,t2]⟩
 | @un k t a U _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  have weak:sepb N true w i=true:=by
    revert hs;cases Qa t<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl | hw
  . refine ⟨a,by simp,?_⟩
    revert weak;simp [sepb,Qa,m1,m2]
  . exact ⟨w,by simp [hw],by simpa [Qa] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  simp at hw
  rcases hw with rfl | hw
  . by_cases ha:sepb N (Qa t) a i=true
    . exact ⟨a,by simp,ha⟩
    . refine ⟨b,by simp,?_⟩
      revert hs ha
      unfold sepb;simp only [Qp]
      cases Qa t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  . exact ⟨w,by simp [hw],hs⟩
end cov
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop :=
 sepb N e a i=true/\∀ c∈S,c≠a->sepb N e c i=false
lemma JQ {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:=by
 revert h;cases e<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true/\m.testBit (N+i)=true/\T.testBit i=true/\T.testBit (N+i)=false
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=Qa t) (hl:Live R m T k t (insert (op d a b) U)) (ha:a∉U) (hb:b∉U) (hi:Lg N m T i) (hc:c∈insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i):Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:=by
   rcases he with rfl | rfl
   . exact JQ _ hs
   . exact hs
 by_cases hcc:c=a\/c=b
 . rw [ite_eq_left hcc]
   have hU:∀ x∈U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp [hx]) ?_
     rintro rfl
     rcases hcc with rfl | rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl | hw
   . refine ⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [Qp]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (ha:a∉U) (hc:c∈insert a U) (h:Uq N true (insert a U) c i):Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
 by_cases hcc:c=a
 . rw [ite_eq_left hcc];subst hcc
   refine ⟨by rw [hn];exact h.1,fun x hx hne=>?_⟩
   simp at hx
   exact h.2 x (by simp [hx.resolve_left hne]) (fun e=>ha (e ▸ hx.resolve_left hne))
 . rw [ite_eq_right hcc]
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hcc)
   . exact h.2 x (by simp [hx]) hne
lemma Q9 {x y g c:ℕ} {U:Finset ℕ} (hc:c∈insert x (insert y U)):(if c=x\/c=y then g else c)∈insert g U:=by
 split_ifs with h
 . simp
 . simp only [Finset.mem_insert] at hc ⊢;tauto
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g∉U) (ha:a∈insert x (insert y U)) (hb:b∈insert x (insert y U)) (hab:a≠b) (h:¬ ((a=x\/a=y)/\(b=x\/b=y))):(if a=x\/a=y then g else a)≠(if b=x\/b=y then g else b):=by
 simp only [Finset.mem_insert] at ha hb
 split_ifs with p q q
 . exact absurd ⟨p,q⟩ h
 . rintro rfl;tauto
 . rintro rfl;tauto
 . exact hab
lemma ZZ {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U)) (hm:NoShort m T (k+1) t (C m ((insert a (insert b U):Finset ℕ):Set ℕ))) (hc:(insert a (insert b U)).card+t=k+2):a∉U/\b∉U/\op d a b∉U/\(insert (op d a b) U).card+t=k+1/\Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
 have hf:op d a b∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a (insert b U)
 have h2:=Finset.card_insert_le b U
 have ha:a∉insert b U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 have hb:b∉U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc h1;omega
 exact ⟨fun h=>ha (by simp [h]),hb,hf,by omega,hmin⟩
lemma KW {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U)) (hm:NoShort m T (k+1) (t+1) (C m ((insert a U:Finset ℕ):Set ℕ))) (hc:(insert a U).card+(t+1)=k+2):a∉U/\a^^^m∉U/\(insert (a^^^m) U).card+t=k+1/\Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
 have hf:a^^^m∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a U
 have ha:a∉U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:NoShort m T k 0 (C m (S:Set ℕ))) (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2):∀ {a b:ℕ},a∈S->b∈S->a≠b → (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) → Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at hl hm
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
  subst ht
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=ZZ hxy hal hl hm (by simpa using hc)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i →
      Uq N false (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
    fun hi hc h=>bi_uq (Or.inr (by simp [Qa])) hl hx hy hi hc h
  by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hop:op d x y=op d a b:=by
      rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
      . exact absurd rfl hab
      . rfl
      . exact QD _ _ _
      . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4
    have e1:=r1 b hb;have e2:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
    revert e1 e2 n1 n3 s1 s3 s2 s4
    unfold sepb;simp only [Qp]
    cases d<;>simp<;>grind
  . refine ih (by simpa using hc') rfl hmin.2 ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact Q9 ha
    . exact Q9 hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [Qp,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [Qp,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
lemma polar {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NoShort m T k t (C m (S:Set ℕ))) (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j):∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw [h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hg,hc',hmin⟩:=KW hl hm (by omega)
  have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha ⊢;tauto)
    (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
  split_ifs at this with h
  . subst h;simpa [h1.1,h2.1] using this
  . exact this
 | @bi k t d x y U hxy hal hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hy,hg,hc',hmin⟩:=ZZ hxy hal hl hm (by omega)
  have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1
  have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
  have:=ih hmin.2 hc' (Q9 ha) v1 v2
  split_ifs at this v1 v2 with h
  . obtain ⟨b,hb,hab,hop⟩:∃ b∈insert x (insert y U),b≠a/\op d x y=op d a b:=by
     rcases h with rfl | rfl
     . exact ⟨y,by simp,Ne.symm hxy,rfl⟩
     . exact ⟨x,by simp,hxy,QD _ _ _⟩
    rw [hop] at this v1 v2
    have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab
    have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
    revert this n1 n2 s1 s2 p1 p2
    unfold sepb;simp only [Qp]
    cases d<;>simp<;>grind
  . exact this
lemma rect1 {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NoShort m T k t (C m (S:Set ℕ))) (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2):∀ {a b:ℕ},a∈S->b∈S->a≠b → (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) → Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hg,hc',hmin⟩:=KW hl hm (by omega)
  refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
  . split_ifs with h<;>simp at ha ⊢;tauto
  . split_ifs with h<;>simp at hb ⊢;tauto
  . split_ifs with p q q
    . exact absurd (p.trans q.symm) hab
    . intro e;simp at hb;rw [<- e] at hb;rcases hb with h | h
      . exact q (by rw [<- e,h])
      . exact hg h
    . intro e;simp at ha;rw [e] at ha;rcases ha with h | h
      . exact p (by rw [e,h])
      . exact hg h
    . exact hab
  . intro w hw;simp at hw
    rcases hw with rfl | hw
    . simp [r1 x (by simp),h1.1,h2.1]
    . exact r1 w (by simp [hw])
  . intro w hw;simp at hw
    rcases hw with rfl | hw
    . simp [r2 x (by simp),h3.2.1,h4.2.1]
    . exact r2 w (by simp [hw])
 | @bi k t d x y U hxy hal hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=ZZ hxy hal hl hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i →
      Uq N true (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
    fun hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
  by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
    have hop:op d x y=op d a b:=by
      rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
      . exact absurd rfl hab
      . rfl
      . exact QD _ _ _
      . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4 hpol
    have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab
    have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1
    have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
    revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
    unfold sepb;simp only [Qp]
    cases d<;>simp<;>grind
  . refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact Q9 ha
    . exact Q9 hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [Qp,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [Qp,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T:ℕ}
def Ht (N m T:ℕ) (e:Bool) (S:Finset ℕ) (a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1/\Lg N m T i2/\Lg N m T j1/\Lg N m T j2 ∧
 (∀ w∈S,w.testBit i1=w.testBit i2)/\(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧
 Uq N e S a i1/\Uq N e S b i2/\Uq N e S a j1/\Uq N e S b j2/\a.testBit i1=a.testBit j1/\b.testBit i2=b.testBit j2
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,fun w hw=>(r1 w hw).symm,fun w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma JC {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=Qa t) (hl:Live R m T k t (insert (op d a b) U)) (hi:Lg N m T i) (hc:c∈insert a (insert b U)) (h1:c=a->a∉U) (h2:c=b->b∉U) (h:Uq N e (insert a (insert b U)) c i):Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:=by
   rcases he with rfl | rfl
   . exact JQ _ hs
   . exact hs
 by_cases hcc:c=a\/c=b
 . rw [ite_eq_left hcc]
   have hcU:c∉U:=by
     rcases hcc with rfl | rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀ x∈U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp [hx]) ?_
     rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl | hw
   . refine ⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [Qp]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true):(op d a b).testBit i=a.testBit i:=by
 revert ha hb ho;unfold sepb;simp only [Qp]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma ZU {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i) (hu:Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i):(if c=a\/c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases hcc:c=a\/c=b
 . rw [ite_eq_left hcc] at hu ⊢
   rcases hcc with rfl | rfl
   . exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   . rw [QD] at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 . rw [ite_eq_right hcc]
lemma Yd {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=Qa t) (hl:Live R m T k t (insert (op d a b) U)) (hc1:c1∈insert a (insert b U)) (hc2:c2∈insert a (insert b U)) (h1:c1=a->a∉U) (h1':c1=b->b∉U) (h2:c2=a->a∉U) (h2':c2=b->b∉U) (h:Ht N m T e (insert a (insert b U)) c1 c2):Ht N m T e (insert (op d a b) U) (if c1=a\/c1=b then op d a b else c1) (if c2=a\/c2=b then op d a b else c2):=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=JC he hl l1 hc1 h1 h1' u1
 have v2:=JC he hl l2 hc2 h2 h2' u2
 have v3:=JC he hl l3 hc1 h1 h1' u3
 have v4:=JC he hl l4 hc2 h2 h2' u4
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp only [Qp,r1 a (by simp),r1 b (by simp)]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp only [Qp,r2 a (by simp),r2 b (by simp)]
   . exact r2 w (by simp [hw])
 . rw [ZU hab u1 v1,ZU hab u3 v3,p1]
 . rw [ZU hab u2 v2,ZU hab u4 v4,p2]
lemma ht_merge {a b k t:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=Qa t) (hl:Live R m T k t (insert (op d a b) U)) (ha:a∉U) (hb:b∉U) (h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=(JC he hl l1 (by simp) (fun _=>ha) (fun _=>hb) u1).1
 have v2:=(JC he hl l2 (by simp) (fun _=>ha) (fun _=>hb) u2).1
 have v3:=(JC he hl l3 (by simp) (fun _=>ha) (fun _=>hb) u3).1
 have v4:=(JC he hl l4 (by simp) (fun _=>ha) (fun _=>hb) u4).1
 simp only [true_or,or_true,if_true] at v1 v2 v3 v4
 have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp)
 have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab)
 have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab
 have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only [Qp]
 cases e<;>cases d<;>simp<;>grind
lemma Km {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a->a∉U) (hc:c∈insert a U) (h:Uq N true (insert a U) c i):Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases hca:c=a
 . exact un_uq hi (h1 hca) hc h
 . rw [ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hca)
   . exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1∈insert a U) (hc2:c2∈insert a U) (h1:c1=a->a∉U) (h2:c2=a->a∉U) (h:Ht N m T true (insert a U) c1 c2):Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j →
    (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
   intro c i j m1 m2 p
   split_ifs with h
   . subst h;simp [m1,m2,p]
   . exact p
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,Km l1 h1 hc1 u1,Km l2 h2 hc2 u2,Km l3 h1 hc1 u3,Km l4 h2 hc2 u4,
   pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp [r1 a (by simp),l1.1,l2.1]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp [r2 a (by simp),l3.2.1,l4.2.1]
   . exact r2 w (by simp [hw])
lemma chrom {e:Bool} {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NoShort m T k t (C m (S:Set ℕ))) (he:e=true\/t=0):∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1/\(∀ a∈S,f a ≤ x)/\∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction hl with
 | stop =>
  refine ⟨0,fun _=>0,by simp,by simp,?_⟩
  intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  have he1:e=true:=he.resolve_right (by omega)
  subst he1
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:a^^^m∉U:=fun h=>hu.fresh hl hm (Qd _ _ (by simp [h]))
  have hmin:=hu.min hl hm
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl)
  rw [Finset.card_insert_of_notMem hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) →
      ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
    intro i1 i2 m1 m2 r w hw
    simp at hw
    rcases hw with rfl | hw
    . simp [r a (by simp),m1,m2]
    . exact r w (by simp [hw])
  by_cases ha:a∈U
  . have eS:insert a U=U:=Finset.insert_eq_of_mem ha
    refine ⟨x+1,fun c=>if c=a then x+1 else f c,by rw [eS];omega,?_,?_⟩
    . intro c hcS
      rw [eS] at hcS
      by_cases hca:c=a
      . simp [hca]
      . simp only [hca,if_false]
        have:=hfx c (by simp [hcS]);omega
    . intro c1 h1 c2 h2 h12 hh
      rw [eS] at h1 h2
      by_cases q1:c1=a
      . have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
        have:=hfx c2 (by simp [h2])
        simp only [q1,q2,if_true,if_false];omega
      . by_cases q2:c2=a
        . have:=hfx c1 (by simp [h1])
          simp only [q1,q2,if_true,if_false];omega
        . simp only [q1,q2,if_false]
          refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
          obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
            intro c i hca hi h
            refine ⟨h.1,fun y hy hne=>?_⟩
            simp at hy
            rcases hy with rfl | hy
            . have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
              rw [hn];exact h.2 a (by simp) (Ne.symm hca)
            . exact h.2 y (by simp [hy]) hne
          exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  . rw [Finset.card_insert_of_notMem ha]
    have mem:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by
      intro c hcS;split_ifs with h<;>simp at hcS ⊢;tauto
    refine ⟨x,fun c=>f (if c=a then a^^^m else c),by omega,fun c hcS=>hfx _ (mem hcS),?_⟩
    intro c1 h1 c2 h2 h12 hh
    refine hc _ (mem h1) _ (mem h2) ?_ ?_
    . split_ifs with p q q
      . exact absurd (p.trans q.symm) h12
      . intro e;simp at h2;rw [<- e] at h2;rcases h2 with h | h
        . exact q (by rw [<- e,h])
        . exact hf h
      . intro e;simp at h1;rw [e] at h1;rcases h1 with h | h
        . exact p (by rw [e,h])
        . exact hf h
      . exact h12
    . obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
      have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j →
          (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
        intro c i j m1 m2 p
        split_ifs with h
        . subst h;simp [m1,m2,p]
        . exact p
      exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
        pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have hfS:op d a b∉insert a (insert b U):=fun h=>hu.fresh hl hm (Qd _ _ (by simpa using h))
  have hf:op d a b∉U:=fun h=>hfS (by simp [h])
  have hmin:=hu.min hl hm
  have he2:e=true\/e=Qa t:=by
    rcases he with h | h
    . exact Or.inl h
    . subst h;cases e<;>simp [Qa]
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he
  rw [Finset.card_insert_of_notMem hf] at hx
  have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a\/c=b then op d a b else c)∈insert (op d a b) U:=fun h=>Q9 h
  by_cases ha:a∈U
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=U:=by rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
      refine ⟨x+2,fun c=>if c=a then x+2 else if c=b then x+1 else f c,by rw [eS];omega,?_,?_⟩
      . intro c hcS
        rw [eS] at hcS
        have:=hfx c (by simp [hcS])
        dsimp only;split_ifs<;>omega
      . intro c1 h1 c2 h2 h12 hh
        have k1:=h1;have k2:=h2
        rw [eS] at h1 h2
        have f1:=hfx c1 (by simp [h1]);have f2:=hfx c2 (by simp [h2])
        by_cases q1:c1=a
        . have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false];split_ifs<;>omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false];split_ifs<;>omega
          . by_cases q3:c1=b
            . have q4:c2≠b:=fun e=>h12 (q3.trans e.symm)
              simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
            . by_cases q4:c2=b
              . simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
              . simp only [q1,q2,q3,q4,if_false]
                have:=Yd hab he2 hl k1 k2 (fun e=>absurd e q1) (fun e=>absurd e q3) (fun e=>absurd e q2) (fun e=>absurd e q4) hh
                simp only [q1,q2,q3,q4,or_self,if_false] at this
                exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
    . have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
      refine ⟨x+1,fun c=>if c=a then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem hb];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=a
        . simp [hca]
        . simp only [hca,if_false,false_or] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=a
        . have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,false_or] at f2 ⊢;omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false,false_or] at f1 ⊢;omega
          . have:=Yd hab he2 hl h1 h2 (fun e=>absurd e q1) (fun _=>hb) (fun e=>absurd e q2) (fun _=>hb) hh
            simp only [q1,q2,if_false,false_or] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=b\/c1∈U:=by simp at h1;tauto
            have h2':c2=b\/c2∈U:=by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e ▸ h2'.resolve_left q)
            . intro e;exact hf (e ▸ h1'.resolve_left p)
            . exact h12
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=insert a U:=by rw [Finset.insert_eq_of_mem hb]
      refine ⟨x+1,fun c=>if c=b then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem ha];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=b
        . simp [hca]
        . simp only [hca,if_false,or_false] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=b
        . have q2:c2≠b:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,or_false] at f2 ⊢;omega
        . by_cases q2:c2=b
          . simp only [q1,q2,if_true,if_false,or_false] at f1 ⊢;omega
          . have:=Yd hab he2 hl h1 h2 (fun _=>ha) (fun e=>absurd e q1) (fun _=>ha) (fun e=>absurd e q2) hh
            simp only [q1,q2,if_false,or_false] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=a\/c1∈U:=by simp at h1;tauto
            have h2':c2=a\/c2∈U:=by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e ▸ h2'.resolve_left q)
            . intro e;exact hf (e ▸ h1'.resolve_left p)
            . exact h12
    . refine ⟨x,fun c=>f (if c=a\/c=b then op d a b else c),?_,fun c hcS=>hfx _ (mem hcS),?_⟩
      . rw [Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hb];omega
      . intro c1 h1 c2 h2 h12 hh
        by_cases hab':(c1=a\/c1=b)/\(c2=a\/c2=b)
        . exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
            rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
            . exact absurd rfl h12
            . exact hh
            . exact hh.symm
            . exact absurd rfl h12
          exact ht_merge hab he2 hl ha hb this
        . exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
            (Yd hab he2 hl h1 h2 (fun _=>ha) (fun _=>hb) (fun _=>ha) (fun _=>hb) hh)
end chrom
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
structure X where
 w:W
 s:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
def NN : Nat:=0x198
def AA : Nat:=0x7ffdfff7ffebffefffd6eefffb6fffdbb7ffbbffd75ff6dadffeb5ffdbffbffd57ff7ffadffdbffbffb7ff0000000000000000
def HX : Nat:=0x20092520014a0024004002a8008005200240040048000000000000000000
def HY : Nat:=0x800200080014001000291100049000244800440028800000000000000000000000000000000000000000000000000000000000
noncomputable section core
def stR (n:Nat) (f:Nat->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f m) (Nat.succ n)
def st (n:Nat) (f:Nat->Bool):Bool:=f n
def rkOf (rk:Nat) (d:Bool) (r1 r2:Nat):Nat :=
 Nat.land (Nat.shiftRight rk (Nat.mul 5 (Nat.lor (Bool.rec (motive:=fun _=>Nat) 0 64 d) (Nat.shiftRight (Nat.lor r1 r2) 2)))) 31
def sp (d:Bool) (l s:Nat):Nat :=
 Bool.rec (motive:=fun _=>Nat) ((fun lo=>Nat.xor lo (Nat.land lo (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ ih=>Nat.lor (sp d l w.s) ih) v
def twice (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w t ih=>Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e:Nat):Bool:=(fun x=>br (br true false (Nat.beq (Nat.land x HY) 0)) false (Nat.beq (Nat.land x HX) 0)) (Nat.land f e)
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun e _ ih=>(br (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d:Bool) (l o:Nat) (w:W):Nat :=
 Bool.rec (motive:=fun _=>Nat) (flag false l o w)
  (Bool.rec (motive:=fun _=>Nat) (flag false l o w) (flag true l o w)
   (Nat.beq (Nat.land (sp false l w.s) o) 0)) d
def rect (d:Bool) (l o:Nat) (v:List W):List Nat->Bool :=
 List.rec (motive:=fun _=>List Nat->Bool) (fun _=>false)
  (fun w _ ih m=>(br (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y:List Nat):List Nat:=List.rec (motive:=fun _=>List Nat) y (fun e _ ih=>e :: ih) x
def join (k:List Cm->Bool) (f:Nat) (cs:List Cm):List Nat->List Nat->List Cm->Bool :=
 List.rec (motive:=fun _=>List Nat->List Nat->List Cm->Bool) (fun S O R=>k (⟨S,O⟩ :: R))
  (fun c _ ih S O R=>br
   (br (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
   (br (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (d:Bool) (l o:Nat) (v:List W):List Cm->Bool :=
 List.rec (motive:=fun _=>List Cm->Bool) (fun _=>false)
  (fun w _ ih cs=>(fun f=>join ih f cs [f] [] []) (flag2 d l o w)) v
def anyE (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (hits f t)) m
def fhit (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e _ ih=>Bool.rec (motive:=fun _=>List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m:List Nat):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (anyE (fhit f t))) m
def clq4 (m:List Nat):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (clq3 (fhit f t))) m
def clq5 (m:List Nat):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (clq4 (fhit f t))) m
def clq6 (m:List Nat):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (clq5 (fhit f t))) m
def rmF (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e t ih=>Bool.rec (motive:=fun _=>List Nat) (e :: ih) t (hit f e)) m
def star (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) true (fun f t ih=>br ih
 (br true (br (br true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (d:Bool) (l o:Nat) (v:List W):(List Nat->Bool)->Bool :=
 List.rec (motive:=fun _=>(List Nat->Bool)->Bool) (fun k=>k []) (fun w _ ih k=>(fun f=>ih (fun r=>k (f :: r))) (flag2 d l o w)) v
def mkX (d:Bool) (l o:Nat) (v:List W):List X :=
 List.rec (motive:=fun _=>List X) [] (fun w _ ih=>⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h []) (fun w _ ih h=>br (br (ih (fun r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [o]) (fun w t ih h=>br (ih (fun r=>h (w :: r))) (br (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f:Nat->List W->Bool) (g:Nat) (mk:(List W->Bool)->Bool) (z:Nat):Bool :=
 br false (st z (fun z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y:Nat) (v:List W) (h:List W->Bool):Bool :=
 (st (s) (fun s=>(br ((br ((st (x) (fun x1=>(st (y) (fun y1=>(st (Nat.lor x y) (fun w=>ins ⟨s,x1,y1,w,0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c:((List W->Bool)->Bool)->Nat->Bool) (e n z x y a c':Nat) (oa oc:Bool) (mk:(List W->Bool)->Bool):Bool :=
 (br ((br ((br (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((br (false) ((br ((br (false) (c (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) (oa))) (true) ((br (false) (c (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((br (false) ((br (false) (c (fun h=>mk (fun r=>rm a c' r h)) z) (oc))) (oa))))
def mid (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z'=>br false (kids (child f g) e n z' a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)) (Nat.beq (Nat.land z' g) g))
def f0 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 br false (br false (h a c 0 0 s x y) (Nat.beq dc 0)) (Nat.beq da 0)
def f1 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 br (br false (h a c da dc s x y) (Nat.beq dc 0)) (h a c da dc s x y) (Nat.beq da 0)
def f2 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool:=h a c da dc s x y
def pair (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u'=>(br (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def pairKR (rk p:Nat) (h:Nat->W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u' =>
  (fun r0=>br
   ((fun r1=>br false
    (stR r1 (fun r1=>h r1 a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)))
    (Nat.ble p r1)) (rkOf rk true a.r c.r))
   true
   (br false
    (stR r0 (fun r0=>h r0 a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))
    (Nat.ble p r0))) (rkOf rk false a.r c.r)) c) a
def scan (p:X->Bool) (xs:List X):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun c _ jh=>(br (jh) (true) (p c))) (xs))
def pairs (h:X->X->Bool) (xs:List X):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a r ih=>(br (ih) (true) (scan (h a) r))) (xs))
def pairsP (q:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(br (false) (scan (fun c=>(br (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q':Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(br (false) (scan (fun c=>(br (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h:X->X->Bool) (xs:List X):Bool :=
 br (scan (fun a=>scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h:X->X->Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(br (ih) (true) ((br ((st (Nat.xor a.s m) (fun s=>(st (Nat.sub z a.c) (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(br ((br (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((br (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def frz (v:List W):List W :=
 List.rec (motive:=fun _=>List W) [] (fun w _ ih=>⟨w.s,w.a,w.b,w.c,3⟩ :: ih) v
def pos (t:Nat):Bool:=match t with | 0=>false | _+1=>true
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def uF (l o:Nat) (w:W):Nat:=Nat.land (sp false l w.s) o
def nbL (F:W->Nat) (w:W) (t:List W):List W :=
 List.rec (motive:=fun _=>List W) [] (fun x _ ih=>Bool.rec (motive:=fun _=>List W) ih (x :: ih) (hit (F w) (F x))) t
def eA (U:W->Nat) (u:Nat) (nb:List W) (el:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) el (fun x _ jh=>Nat.lor u (U x) :: jh) nb
def eL (F U:W->Nat) (v:List W):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun w t ih=>eA U (U w) (nbL F w t) ih) v
def tB (F U:W->Nat) (u:Nat) (x:W) (r:List W) (tl:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) tl (fun y _ jh=>Bool.rec (motive:=fun _=>List Nat) jh
  (Nat.lor u (Nat.lor (U x) (U y)) :: jh) (hit (F x) (F y))) r
def tA (F U:W->Nat) (u:Nat) (nb:List W) (tl:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) tl (fun x r ih=>tB F U u x r ih) nb
def tL (F U:W->Nat) (v:List W):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun w t ih=>tA F U (U w) (nbL F w t) ih) v
def avoid (q:Nat) (L:List Nat):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun m _ ih=>br ih true (Nat.beq (Nat.land m q) 0)) L
def pen (l o:Nat) (v:List W) (a c:W):Nat :=
 (fun q=>Bool.rec (motive:=fun _=>Nat) (Bool.rec (motive:=fun _=>Nat) 0 1 (avoid q (eL (flag false l o) (uF l o) v))) 2
  (avoid q (tL (flag false l o) (uF l o) v))) (Nat.lor (uF l o a) (uF l o c))
def modeB (n e:Nat) (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 br (f0 h a c da dc s x y)
  (br (f1 h a c da dc s x y) (h a c da dc s x y) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)
def hPE (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 br (f1 (mid f m g e (Nat.pred n) z v) a c da dc s x y)
  (f0 (mid f m g (Nat.pred e) (Nat.pred n) z v) a c da dc s x y)
  (avoid (Nat.lor (uF l o a) (uF l o c)) (eL (flag false l o) (uF l o) v))
def hPT (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 br (mid f m g e (Nat.pred n) z v a c da dc s x y)
  (f1 (mid f m g (Nat.sub e 2) (Nat.pred n) z v) a c da dc s x y)
  (avoid (Nat.lor (uF l o a) (uF l o c)) (tL (flag false l o) (uF l o) v))
def hP (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 st (Nat.sub e (pen l o v a c)) (fun e'=>modeB n e' (mid f m g e' (Nat.pred n) z v) a c da dc s x y)
def node (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  br (go (pair (f0 (mid f m g e (Nat.pred n) z v))) xs)
   (br (go (pair (hPE f l m g e n z o v)) xs)
    (br (go (pair (hP f l m g e n z o v)) xs)
     (br (go (pair (hPT f l m g e n z o v)) xs)
      (go (pair (mid f m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l o v)) (wst d l v)
def nodeKR (rk p:Nat) (f:Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  br (go (pairKR rk p (fun p'=>f0 (mid (f p') m g e (Nat.pred n) z v))) xs)
   (br (go (pairKR rk p (fun p'=>hPE (f p') l m g e n z o v)) xs)
    (br (go (pairKR rk p (fun p'=>hP (f p') l m g e n z o v)) xs)
     (br (go (pairKR rk p (fun p'=>hPT (f p') l m g e n z o v)) xs)
      (go (pairKR rk p (fun p'=>mid (f p') m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l o v)) (wst d l v)
def prd (t:Nat) (h:Nat->Bool):Bool:=match t with | 0=>false | n+1=>h n
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool :=
 br (br false b (Nat.beq (cov d l v) l)) b d
def tstCore (d:Bool) (l e:Nat) (v:List W) (F:Nat->Bool):Bool :=
 (fun n=>br
  (br
   (br
    (br
     (br (F 0)
      (br (F 0) false (flk d l (wst d l v) v clq6))
      (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
     (br (F 0) false (flk d l (wst d l v) v clq5))
     (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
    (br (F 0) false (flk d l (wst d l v) v clq4))
    (Nat.beq (Nat.succ (Nat.succ n)) e))
   (br (br (F 1) (F 0) (flk d l (wst d l v) v star)) false (bip d l (wst d l v) v []))
   (Nat.beq (Nat.succ n) e))
  (br (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat->Bool):Bool :=
 br false (tstCore d l e v F) (Nat.beq (cov d l v) l)
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>br (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
   br (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
     node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
     m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
    (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
   m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
  (fun _ ih k t z v=>br (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (rk l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->Nat->List W->Bool) (fun _ _ _ _ _=>true)
  (fun _ ih p k t z v=>br (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   br (mv (look l m g K) l m g k t z v y) true
    (nodeKR rk p (fun p'=>ih p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:Bool):(br e t c:Bool)=bif c then t else e:=by cases c<;>rfl
lemma Qt (n:ℕ) (f:ℕ->Bool):stR n f=f n:=by cases n<;>rfl
lemma Qs (n:ℕ) (f:ℕ->Bool):st n f=f n:=rfl
lemma Jm (rk:ℕ) (d:Bool) (r1 r2:ℕ):rkOf rk d r1 r2=rkOf rk d r2 r1:=by
 unfold rkOf;rw [show Nat.lor r1 r2=Nat.lor r2 r1 from Nat.or_comm r1 r2]
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma Qi (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):=by
 cases d<;>simp [sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma Qu (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true↔∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp [cov]
 | cons w v ih =>
  change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true↔_
  simp [no,ih]
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false):v.Pairwise (fun w w'=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>simp
 | cons w v ih =>
  change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i=false at h
  simp only [no,nl,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff] at h
  refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1,h2⟩=>?_,ih h.2⟩
  have:=(Qu d l i v).2 ⟨w',hw',h2⟩
  simp [h1,this] at h
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup/\(v.map W.s).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x∈S↔∃ w∈v,w.s=x:=by
 rw [<- h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w∈v) (hw':w'∈v) (e:w.s=w'.s):w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw [<- h.2,List.toFinset_card_of_nodup h.1,List.length_map]
lemma JX {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w∈v) (hu:(Nat.land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true/\Uq NN d S w.s i:=by
 simp only [nl,wst,nx,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true,Qi] at hu
 obtain ⟨⟨hl,hs⟩,ht⟩:=hu
 have ht:(twice d l v).testBit i=false:=by simpa [hl] using ht
 refine ⟨hl,hs,fun c hc hne=>?_⟩
 obtain ⟨w',hw',rfl⟩:=h.mem.1 hc
 have hp:=twice_bit d l i v ht
 haveI:Std.Symm (fun w w':W=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)) :=
  ⟨fun a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (fun e=>hne (by rw [e]))
 simp only [Qi,hl,hs,Bool.true_and,true_and] at this
 simpa using this
lemma YD {r:List W} {S:Finset ℕ} {d:Bool} {l:ℕ} (hr:Rep r S) {w:W} (hw:w∈r):∃ u p,flag2 d l (wst d l r) w=u+AA∧(∀ i,u.testBit i=true->l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=p):=by
 cases d
 . refine ⟨Nat.land (sp false l w.s) (wst false l r),true,rfl,fun i hi=>?_⟩
   obtain ⟨q1,q2⟩:=JX hr hw (d:=false) hi
   refine ⟨q1,q2,?_⟩
   simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi
   have hs:=hi.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 . change ∃ u p,(Bool.rec (motive:=fun _=>ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0):ℕ)=u+AA/\_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
   . refine ⟨Nat.land (sp false l w.s) (wst true l r),true,rfl,fun i hi=>?_⟩
     have hi2:=hi
     simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi2
     obtain ⟨q1,q2⟩:=JX hr hw (d:=true) (by
      simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true]
      exact ⟨⟨hi2.1.1,JQ _ hi2.1.2⟩,hi2.2⟩)
     refine ⟨q1,q2,?_⟩
     have hs:=hi2.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
   . refine ⟨Nat.land (sp true l w.s) (wst true l r),false,rfl,fun i hi=>?_⟩
     obtain ⟨q1,q2⟩:=JX hr hw (d:=true) hi
     refine ⟨q1,q2,?_⟩
     have hz:Nat.land (sp false l w.s) (wst true l r)=0:=Nat.eq_of_beq_eq_true h0
     by_contra hwt
     have hwt':w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have hi2:=hi
     simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi2
     have hsp:(Nat.land (sp false l w.s) (wst true l r)).testBit i=true:=by
      simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true]
      refine ⟨⟨hi2.1.1,?_⟩,hi2.2⟩
      have hs:=hi2.1.2;revert hs;simp only [sepb,cond_true,cond_false,hwt'];cases w.s.testBit (NN+i)<;>simp
     rw [hz] at hsp;simp at hsp
def segsX : List (ℕ × ℕ):=[(63,75),(75,78),(78,90),(90,102),(102,105),(105,117),(117,120),(120,122),(122,135),(135,147),(147,149),(149,151),(151,153),(153,166),(166,178),(178,181),(181,193),(193,195),(195,198),(198,200),(200,213),(213,216),(216,218),(218,221),(221,224),(224,227),(227,237)]
def segsY : List (ℕ × ℕ):=[(237,239),(239,243),(243,245),(245,258),(258,262),(262,275),(275,278),(278,282),(282,285),(285,300),(300,303),(303,306),(306,320),(320,324),(324,328),(328,331),(331,333),(333,348),(348,362),(362,364),(364,379),(379,393),(393,407)]
def segOk (s:ℕ × ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:segsX.all segOk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JP:segsY.all segOk=true:=by decide +kernel
def bitsOf (L:List (ℕ × ℕ)):ℕ:=L.foldr (fun s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq:HX=bitsOf segsX:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq:HY=bitsOf segsY:=by decide +kernel
lemma Z3 {L:List (ℕ × ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp [bitsOf] at hh
 | cons s L ih =>
  change (2 ^ s.2|||bitsOf L).testBit h=true at hh
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hh
  rcases hh with hh | hh
  . exact ⟨s,by simp,by simpa using hh⟩
  . obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh:A.testBit h=false) (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true):∃ i,p < i/\i < h/\u.testBit i=true:=by
 by_contra hno
 push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases h1:i < p
  . simp [h1,show i < h by omega]
  . by_cases h2:i < h
    . rcases Nat.lt_or_ge p i with h3 | h3
      . simp [h1,hno i h3 h2]
      . obtain rfl:i=p:=by omega
        simp [hup]
    . simp [h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p)
 have l2:=Nat.mod_lt A (Nat.two_pow_pos p)
 have hlt:u % 2 ^ h+A % 2 ^ h < 2 ^ h:=by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h * (u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by
    have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h)
    rw [Nat.mul_add];omega
  rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw [<- huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw [<- hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs
 simp [Nat.testBit_zero] at hs b1 b2
 omega
def Same (L:List (ℕ × ℕ)) (i j:ℕ):Prop:=∃ s∈L,s.1 < i/\i < s.2/\s.1 < j/\j < s.2
def Good (l s:ℕ):Prop:=(∀ i j,Same segsX i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧
 (∀ i j,Same segsY i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma Qk {L:List (ℕ × ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀ i,u.testBit i=true->AA.testBit i=true) {s:ℕ × ℕ} (hs:s∈L) (hb:(u+AA).testBit s.2=true):∃ i,s.1 < i/\i < s.2/\u.testBit i=true:=by
 have h:=List.all_eq_true.1 hL s hs
 simp only [segOk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
lemma Zc {f e:ℕ} (h:hit f e=true):(∃ s∈segsX,f.testBit s.2=true/\e.testBit s.2=true)/\(∃ s∈segsY,f.testBit s.2=true/\e.testBit s.2=true):=by
 have aux:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true/\e.testBit i=true/\H.testBit i=true:=by
  intro H hH
  have hne:(f&&&e&&&H)≠0:=fun h0=>by rw [nl,nl,h0] at hH;simp at hH
  obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
  simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 simp only [hit,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw [h1] at h;simp only [cond_true,Bool.false_eq_true] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw [h1,h2] at h;simp only [cond_true,cond_false,Bool.false_eq_true] at h
  | false =>
   obtain ⟨i,a1,a2,a3⟩:=aux _ h1
   obtain ⟨j,b1,b2,b3⟩:=aux _ h2
   rw [HX_eq] at a3;rw [HY_eq] at b3
   obtain ⟨s,hs,rfl⟩:=Z3 a3
   obtain ⟨s',hs',rfl⟩:=Z3 b3
   exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma Js {f:ℕ} {m:List ℕ} (h:∀ e∈m,hit f e=false):hits f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (br (hits f m) true (hit f e):Bool)=false
  rw [bR,h e (by simp),ih (fun x hx=>h x (by simp [hx]))];rfl
lemma rect_false {d:Bool} {l o:ℕ} {v:List W}:∀ {m:List ℕ},v.Pairwise (fun a b=>hit (flag d l o b) (flag d l o a)=false) → (∀ w∈v,∀ e∈m,hit (flag d l o w) e=false)->rect d l o v m=false:=by
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro m hp hm
  change (br (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m):Bool)=false
  rw [List.pairwise_cons] at hp
  rw [bR,Js (hm w (by simp)),ih hp.2];. rfl
  intro w' hw' e he
  simp at he
  rcases he with rfl | he
  . exact hp.1 w' hw'
  . exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ) (f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j * 2 ^ (5 * j)
lemma ZT (n:ℕ) (f:ℕ->ℕ):pk (n+1) f=2 ^ (5 * n) * f n+pk n f:=by
 rw [pk,Finset.sum_range_succ,<- pk];ring
lemma pk_lt {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,f j < 32):pk n f < 2 ^ (5 * n):=by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have:=ih (fun j hj=>h j (by omega))
  have h2:=h n (by omega)
  rw [ZT,show 5 * (n+1)=5 * n+5 by ring,pow_add]
  have:2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31:=Nat.mul_le_mul_left _ (by omega)
  omega
lemma Ki (n:ℕ) (f g:ℕ->ℕ):pk n f+pk n g=pk n (fun j=>f j+g j):=by
 simp [pk,<- Finset.sum_add_distrib,add_mul]
lemma Qm {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl fun j hj=>by rw [h j (by simpa using hj)]
lemma QP {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,g j ≤ f j):pk n f - pk n g=pk n (fun j=>f j - g j):=by
 have:pk n (fun j=>f j - g j)+pk n g=pk n f:=by
  rw [Ki];exact Qm fun j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma Zj {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,16 ≤ f j/\f j < 32):pk n f&&&pk n (fun _=>16)=pk n (fun _=>16):=by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have ih:=ih (fun j hj=>h j (by omega))
  have h1:pk n f < 2 ^ (5 * n):=pk_lt fun j hj=>(h j (by omega)).2
  have h2:pk n (fun _=>16) < 2 ^ (5 * n):=pk_lt fun _ _=>by omega
  have h3:f n&&&16=16:=by
   obtain ⟨a,b⟩:=h n (by omega)
   generalize f n=x at *
   interval_cases x<;>rfl
  rw [ZT,ZT]
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hi
  . rw [<- Nat.testBit_and,ih]
  . rw [<- Nat.testBit_and,h3]
def isPk (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0/\i / 5 < n
lemma pk_of {n:ℕ}:∀ {x:ℕ},isPk n x->x=pk n (fun j=>(x.testBit (5 * j)).toNat):=by
 induction n with
 | zero =>
  intro x h
  simp only [pk,Finset.range_zero,Finset.sum_empty]
  apply Nat.eq_of_testBit_eq;intro i
  by_contra hc
  have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:isPk n (x % 2 ^ (5 * n)):=by
   intro i hi
   simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
   exact ⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5 * n)=(x.testBit (5 * n)).toNat:=by
   apply Nat.eq_of_testBit_eq;intro i
   rw [Nat.testBit_div_two_pow]
   cases i with
   | zero=>cases hb:x.testBit (5 * n)<;>simp [hb]
   | succ i =>
    have e1:x.testBit (i+1+5 * n)=false:=by
     by_contra hc
     have:=h _ (by simpa using hc);omega
    rw [e1]
    cases x.testBit (5 * n)<;>simp [Nat.testBit_succ]
  rw [ZT,<- hd]
  have e2:pk n (fun j=>(x.testBit (5 * j)).toNat)=x % 2 ^ (5 * n):=by
   conv_rhs=>rw [e]
   refine Qm fun j hj=>?_
   rw [Nat.testBit_mod_two_pow];simp [show 5 * j < 5 * n by omega]
  rw [e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=fun i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=fun i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5 * j)).toNat
lemma QI (w:W) (j:ℕ):fl w j ≤ 1:=by unfold fl;cases w.c.testBit (5 * j)<;>simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma Qo (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp [cnt]
lemma Qy {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j < P.length,w.a.testBit (5 * j)=true->w.s&&&P.getD j 0=0
 cb:∀ j < P.length,w.b.testBit (5 * j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:=by rw [h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5 * j)=true):Cst (P.getD j 0) w.s:=by
 rw [h.ec,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (fun h1=>Or.inl (h.ca j hj h1)) (fun h1=>Or.inr (h.cb j hj h1))
def Cl (P:List ℕ) (T k:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop:=∀ j < P.length,∀ q,q+b j < k →
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k b S/\z=pk P.length (fun j=>16+b j - cnt v j)
structure RG (l:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 good:∀ w∈v,Good l w.s
lemma StOk.rg {P:List ℕ} {T l k z:ℕ} {v:List W} {S:Finset ℕ} (h:StOk P T l k z v S):RG l v S:=⟨h.rep,h.good⟩
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i/\AA.testBit i=true
 hP:∀ j < P.length,P.getD j 0&&&m=P.getD j 0/\T&&&P.getD j 0≠0/\T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QE {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w∈v,WOk P w) (hc:Cl P T k b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,hq,hs⟩:=hm.const p1 p2 p3
 have hqb:¬ q+b j < k:=fun h=>hc j hj q h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (5 * j))).length:=by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [Qo,ih,List.filter_cons,fl]
    cases w.c.testBit (5 * j)<;>simp;omega
  rw [e,<- List.length_map W.s,<- List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma Zb {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k' ≤ k):Nat.beq (Nat.land z g) g=true:=by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=QE X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,Zj];. simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma Qh {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ} {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r) (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only [child,bR,Qs,Zb X hr hm hk,cond_true,hmk] at h
 exact h
end sound
lemma Zl (x y:ℕ) (v:List W):∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (br (br (rm x y v (fun r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):Bool)=_
  rw [bR,bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma JG (o:W) (v:List W) (hv:∀ w∈v,w.s≠o.s):∃ r:List W,r.Perm (o :: v)/\∀ h,ins o v h=h r:=by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,fun h=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp [hw'])
  have e:∀ h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r=>h (w :: r)):=by
   intro h
   change (br (ins o v (fun r=>h (w :: r)))
    (br (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):Bool)=_
   rw [bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>
   refine ⟨o :: w :: v,List.Perm.refl _,fun h=>?_⟩
   have:Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 fun h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
   rw [e,hb,hr];rfl
lemma Qj {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a∈v):(a :: v.filter (fun w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hv
  have hne:∀ x y:ℕ,x≠y->Nat.beq x y=false:=fun x y h=>Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . have:v.filter (fun w=>!Nat.beq w.s a.s)=v:=by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [List.filter_cons,this];simp
  . rw [List.filter_cons,hne w.s a.s (fun e=>hv.1 a ha e.symm)]
    simp only [Bool.not_false,if_true]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y))=(v.filter (fun w=>!Nat.beq w.s x)).filter (fun w=>!Nat.beq w.s y):=by
 rw [List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma J9 {v:List W} {x:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (fun w=>!Nat.beq w.s x):=by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) (j:ℕ):cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=Qy h j;simp only [Qo] at this;simp;omega
 | tf h=>have:=Qy h j;simp only [Qo] at this;simp;omega
 | ft h=>have:=Qy h j;simp only [Qo] at this;simp;omega
 | tt h=>have:=Qy h j;simp only [Qo] at this;simp;omega
lemma Shape.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {w:W} (hw:w∈r):w=o\/w∈v:=by
 have:w∈o :: v:=by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shape.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r):r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shape.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S) (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) (ho:o.s∉S) (hS:∀ x,x∈S'↔x=o.s\/(x∈S/\(x=a.s->ka=true)/\(x=c.s->kc=true))):Rep r S':=by
 have hov:((o :: v).map W.s).Nodup:=by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨fun hm=>ho ?_,hr.1⟩
  rw [<- hr.2];simpa using hm
 have hvS:∀ x,x∈v.map W.s↔x∈S:=fun x=>by rw [<- hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s↔x=o.s\/x∈S:=fun x=>by simp only [List.map_cons,List.mem_cons,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha)
 have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc)
 have hao:a.s≠o.s:=fun e=>ho (e ▸ haS)
 have hco:c.s≠o.s:=fun e=>ho (e ▸ hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n1:x≠a.s:=fun e=>hn.1.2 (e ▸ h1)
    have n2:x≠c.s:=fun e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (Or.inr (Or.inr h1)) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . rcases hx.2 (Or.inl e) with e' | e' | e'
      . exact absurd (e'.symm.trans e) hao
      . exact absurd (e'.symm.trans e) hco
      . exact e'
    . rcases hx.2 (Or.inr e) with e' | e' | e'
      . exact absurd (f1 e') (by simp)
      . exact absurd (f2 e') (by simp)
      . exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠c.s:=fun e=>hn.1 (e ▸ h1)
    rcases hx.1 (Or.inr h1) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠a.s:=fun e=>hn.1 (e ▸ h1)
    rcases hx.1 (Or.inr h1) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  refine ⟨hn,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx
  rw [List.mem_toFinset,hS,hx];simp
lemma YK {o a c:W} {v r:List W} (ho:∀ w∈v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup) (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s):Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s)))∧Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s)))∧Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))/\Shape o a c v true true r:=by
 have hnd:(r.map W.s).Nodup:=by
   refine (hp.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 . rw [filter2]
   have h1:=Qj hnd har
   have h2:c∈r.filter (fun w=>!Nat.beq w.s a.s):=by
    rw [List.mem_filter];refine ⟨hcr,?_⟩
    rw [Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((Qj (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 . rw [J9];exact (Qj hnd hcr).trans hp
 . rw [J9];exact (Qj hnd har).trans hp
lemma ZR {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ):fl a j+fl c j ≤ cnt v j:=by
 have h1:=Qy (Qj hv ha) j
 have h2:c∈v.filter (fun w=>!Nat.beq w.s a.s):=by
  rw [List.mem_filter];refine ⟨hc,?_⟩
  rw [Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=Qy (Qj (hv.sublist (List.filter_sublist.map _)) h2) j
 simp only [Qo] at h1 h3;omega
lemma YP {v:List W} {a:W} (ha:a∈v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j ≤ cnt v j:=by
 have h1:=Qy (Qj hv ha) j
 simp only [Qo] at h1;omega
def opW (d:Bool) (a c:W):W:=bif d then ⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),0⟩
 else ⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),0⟩
lemma Qv (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=by
 cases d
 . refine ⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   . have h:(a.a|||c.a).testBit (5 * j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [Qv,JY]
     rcases h with h | h
     . rw [ha.ca j hj h];simp [op]
     . rw [hc.ca j hj h];simp [op]
   . have h:(a.b&&&c.b).testBit (5 * j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [Qv,JY,ha.cb j hj h.1,hc.cb j hj h.2,Ju]
 . refine ⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   . have h:(a.a&&&c.a).testBit (5 * j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [Qv,JY,ha.ca j hj h.1,hc.ca j hj h.2,Ju]
   . have h:(a.b|||c.b).testBit (5 * j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [Qv,JY]
     rcases h with h | h
     . rw [ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
     . rw [hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):=by
 refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
 . rw [Qp,Qp,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 . rw [Qp,Qp,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (fun j=>fl a j * fl c j):=by
 rw [pk_of (isPk_and (y:=c.c) ha.pc)]
 refine Qm fun j _=>?_
 rw [Nat.testBit_and];unfold fl;cases a.c.testBit (5 * j)<;>cases c.c.testBit (5 * j)<;>rfl
lemma JW {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ZY {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S')) (hsh:Shape (opW d' a c) a c v ka kc r):StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S'∧Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=QE X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(opW d' a c).s∉S:=by rw [Qv];exact fun h=>hfr (Qd _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain ⟨_,U,e1,e2,_⟩:=hb
   rw [Qv] at hfS ⊢
   rw [e2,Finset.mem_insert]
   constructor
   . rintro (h | h)
     . exact Or.inl h
     . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
       . rintro rfl;rw [hka,e2];simp [h]
       . rintro rfl;rw [hkc,e2];simp [h]
   . rintro (h | ⟨h,f1,f2⟩)
     . exact Or.inl h
     . rw [e1] at h;simp only [Finset.mem_insert] at h
       rcases h with h | h | h
       . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . exact Or.inr h
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w)
 have hgood:∀ w∈r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl | h
   . rw [Qv];exact op_good _ (hs.good a ha) (hs.good c hc)
   . exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol
   have hl1:=hle j hj
   have h2:=ZR ha hc hs.rep.1 hab j
   simp only [b'] at hq
   by_cases hkill:a.c.testBit (5 * j)=true\/c.c.testBit (5 * j)=true
   . refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h | h<;>simp [fl,h]
     have:=QI a j;have:=QI c j;omega
   . push Not at hkill
     refine hcl j hj (q+1) ?_ (hb.im hsol)
     have e1:fl a j=0:=by simp [fl,hkill.1]
     have e2:fl c j=0:=by simp [fl,hkill.2]
     rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=QE X hrep hwok hcl' hmin hk
 have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j * fl c j/\fl (opW d' a c) j ≤ 1 ∧
     16 ≤ 16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j < 32 ∧
     16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj
   have q1:=hle j hj;have q2:=hle' j hj;have q3:=ZR ha hc hs.rep.1 hab j;have q4:=hb15 j hj
   have q5:=hsh.cnt j;have q6:=QI a j;have q7:=QI c j;have q8:=QI (opW d' a c) j
   simp only [b'] at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j):=by
   rw [hz,fl_and wa,JW wo,Ki,QP]
   intro j hj;have:=num j hj;omega
 refine ⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     . simp [pk]
     . exact JW wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     . simp [pk]
     . exact JW wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [QI]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp [QI]
   rw [ea,ec,QP,QP]
   . exact Qm fun j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . rw [e1,nl,X.hg,Zj];. simp
   intro j hj;have:=num j hj;omega
lemma Q5 {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hk:a.s∉S') (hu:(Nat.land (sp (Qa t) l a.s) (wst (Qa t) l v)).testBit i=true):bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain ⟨hli,u1,u2⟩:=JX hr ha hu
 obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
 obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
 have hac:c.s≠a.s:=hb.1.symm
 have hsub:=hb.sub.2.2 hw
 rw [Finset.mem_insert] at hsub
 have hg:sepb NN (Qa t) (op d' a.s c.s) i=true:=by
  rcases hsub with rfl | h
  . exact hs
  . have:=u2 w h (fun e=>hk (e ▸ hw))
    rw [this] at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only [Qp]
 cases Qa t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩
lemma Zv (d:Bool) (l o:ℕ) (v:List W):mkX d l o v=v.map (mkx d l o):=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change _ :: mkX d l o v=_;rw [ih];rfl
def modeF (n e:ℕ):(W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma modeB_eq (n e:ℕ) (h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:W) (da dc s x y:ℕ):modeB n e h a c da dc s x y=modeF n e h a c da dc s x y:=by
 unfold modeB modeF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma hP_eq (f:ℕ->List W->Bool) (l m g e n z o:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ):hP f l m g e n z o v a c da dc s x y=modeF n (e - pen l o v a c) (mid f m g (e - pen l o v a c) (Nat.pred n) z v) a c da dc s x y:=by
 unfold hP;rw [Qs,modeB_eq];rfl
lemma YZ {f:ℕ->List W->Bool} {l m g e n z o:ℕ} {v:List W} {a c:W} (he:n=e) (hn:1 ≤ n) (da dc s x y:ℕ):hPE f l m g e n z o v a c da dc s x y=modeF n (e - bif avoid (uF l o a|||uF l o c) (eL (flag false l o) (uF l o) v) then 1 else 0) (mid f m g (e - bif avoid (uF l o a|||uF l o c) (eL (flag false l o) (uF l o) v) then 1 else 0) (Nat.pred n) z v) a c da dc s x y:=by
 subst he;unfold hPE modeF
 cases hav:avoid (Nat.lor (uF l o a) (uF l o c)) (eL (flag false l o) (uF l o) v)
 . have h1:Nat.ble n n=true:=Nat.ble_eq_true_of_le le_rfl
   have h2:Nat.ble (Nat.succ n) n=false:=Bool.eq_false_iff.2 fun h=>by have:=Nat.le_of_ble_eq_true h;omega
   simp only [no,Bool.cond_false,Nat.sub_zero,h1,h2,Bool.cond_true]
 . cases n with
   | zero=>omega
   | succ k =>
    have h1:Nat.ble (k+1) k=false:=Bool.eq_false_iff.2 fun h=>by have:=Nat.le_of_ble_eq_true h;omega
    simp only [no,Bool.cond_true,Nat.pred_succ,Nat.add_sub_cancel,h1,Bool.cond_false]
lemma Y0 {f:ℕ->List W->Bool} {l m g e n z o:ℕ} {v:List W} {a c:W} (he:e=n+2) (da dc s x y:ℕ):hPT f l m g e n z o v a c da dc s x y=modeF n (e - bif avoid (uF l o a|||uF l o c) (tL (flag false l o) (uF l o) v) then 2 else 0) (mid f m g (e - bif avoid (uF l o a|||uF l o c) (tL (flag false l o) (uF l o) v) then 2 else 0) (Nat.pred n) z v) a c da dc s x y:=by
 subst he;unfold hPT modeF
 cases hav:avoid (Nat.lor (uF l o a) (uF l o c)) (tL (flag false l o) (uF l o) v)
 . have h1:Nat.ble n (n+2)=true:=Nat.ble_eq_true_of_le (by omega)
   have h2:Nat.ble (Nat.succ n) (n+2)=true:=Nat.ble_eq_true_of_le (by omega)
   change avoid (uF l o a|||uF l o c) _=_ at hav;simp only [hav,Bool.cond_false,Nat.sub_zero,h1,h2,Bool.cond_true];rfl
 . have h1:Nat.ble n n=true:=Nat.ble_eq_true_of_le le_rfl
   have h2:Nat.ble (Nat.succ n) n=false:=Bool.eq_false_iff.2 fun h=>by have:=Nat.le_of_ble_eq_true h;omega
   change avoid (uF l o a|||uF l o c) _=_ at hav;simp only [hav,Bool.cond_true,show n+2 - 2=n by omega,h1,h2,Bool.cond_false];rfl
lemma node_eq (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool):node f d l m g e n z v go=bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) else go (pair (hPT f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pair (hP f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pair (hPE f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [<- Zv];unfold node modeF
 cases h0:Nat.ble n e
 . rfl
 . cases h1:Nat.ble (Nat.succ n) e
   . rfl
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e
     . rfl
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
lemma Kf {rk p:ℕ} {h h':ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W} (hh:∀ p' da dc s x y,h p' a c da dc s x y=h' p' a c da dc s x y):pairKR rk p h (mkx d l o a) (mkx d l o c)=pairKR rk p h' (mkx d l o a) (mkx d l o c):=by
 simp only [pairKR,mkx,Qt,hh]
lemma nodeKR_eq (rk p:ℕ) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool):nodeKR rk p f d l m g e n z v go=bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (pairKR rk p (fun p'=>modeF n e (mid (f p') m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) else go (pairKR rk p (fun p'=>hPT (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pairKR rk p (fun p'=>hP (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pairKR rk p (fun p'=>hPE (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (pairKR rk p (fun p'=>modeF n e (mid (f p') m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [<- Zv];unfold nodeKR modeF
 cases h0:Nat.ble n e
 . rfl
 . cases h1:Nat.ble (Nat.succ n) e
   . rfl
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e
     . rfl
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
lemma pair_congr {h h':W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W} (hh:∀ da dc s x y,h a c da dc s x y=h' a c da dc s x y):pair h (mkx d l o a) (mkx d l o c)=pair h' (mkx d l o a) (mkx d l o c):=by
 simp only [pair,mkx,hh]
lemma Jp {q:ℕ}:∀ {L:List ℕ},avoid q L=true->∃ e∈L,e&&&q=0:=by
 intro L
 induction L with
 | nil=>intro h;exact Bool.noConfusion h
 | cons e L ih =>
  intro h
  change (br (avoid q L) true (Nat.beq (Nat.land e q) 0):Bool)=true at h
  rw [bR] at h
  cases h1:Nat.beq (Nat.land e q) 0 with
  | true=>exact ⟨e,by simp,Nat.eq_of_beq_eq_true h1⟩
  | false =>
   rw [h1,cond_false] at h
   obtain ⟨e',he',h'⟩:=ih h
   exact ⟨e',by simp [he'],h'⟩
lemma KL (F:W->ℕ) (w y:W) (t:List W):nbL F w (y :: t)=bif hit (F w) (F y) then y :: nbL F w t else nbL F w t:=by
 show (Bool.rec (motive:=fun _=>List W) (nbL F w t) (y :: nbL F w t) (hit (F w) (F y)):List W)=_
 cases hit (F w) (F y)<;>rfl
lemma nbL_sub (F:W->ℕ) (w:W):∀ t:List W,(nbL F w t).Sublist t:=by
 intro t
 induction t with
 | nil=>exact List.Sublist.slnil
 | cons y t ih =>
  rw [KL]
  cases hit (F w) (F y)
  . exact ih.cons _
  . exact ih.cons₂ _
lemma Y9 {F:W->ℕ} {w x:W}:∀ {t:List W},x∈nbL F w t->hit (F w) (F x)=true:=by
 intro t
 induction t with
 | nil=>intro h;exact absurd h (List.not_mem_nil)
 | cons y t ih =>
  intro h
  rw [KL] at h
  cases h1:hit (F w) (F y) with
  | false=>rw [h1,cond_false] at h;exact ih h
  | true =>
   rw [h1,cond_true] at h
   rcases List.mem_cons.1 h with rfl | h
   . exact h1
   . exact ih h
lemma eA_mem {U:W->ℕ} {u:ℕ} {el:List ℕ} {e:ℕ}:∀ {nb:List W},e∈eA U u nb el->(∃ x∈nb,e=u|||U x)\/e∈el:=by
 intro nb
 induction nb with
 | nil=>intro h;exact Or.inr h
 | cons y nb ih =>
  intro h
  change e∈(Nat.lor u (U y)) :: eA U u nb el at h
  rcases List.mem_cons.1 h with rfl | h
  . exact Or.inl ⟨y,by simp,rfl⟩
  . rcases ih h with ⟨x,hx,rfl⟩ | h
    . exact Or.inl ⟨x,by simp [hx],rfl⟩
    . exact Or.inr h
lemma eL_mem {F U:W->ℕ} {e:ℕ}:∀ {v:List W},e∈eL F U v->∃ w1 w2,[w1,w2].Sublist v∧hit (F w1) (F w2)=true/\e=U w1|||U w2:=by
 intro v
 induction v with
 | nil=>intro h;exact absurd h (List.not_mem_nil)
 | cons w t ih =>
  intro h
  change e∈eA U (U w) (nbL F w t) (eL F U t) at h
  rcases eA_mem h with ⟨x,hx,rfl⟩ | h
  . exact ⟨w,x,(List.singleton_sublist.2 ((nbL_sub F w t).subset hx)).cons₂ _,Y9 hx,rfl⟩
  . obtain ⟨w1,w2,h1,h2,h3⟩:=ih h
    exact ⟨w1,w2,h1.cons _,h2,h3⟩
lemma tB_cons (F U:W->ℕ) (u:ℕ) (x y:W) (r:List W) (tl:List ℕ):tB F U u x (y :: r) tl=bif hit (F x) (F y) then (u|||(U x|||U y)) :: tB F U u x r tl else tB F U u x r tl:=by
 show (Bool.rec (motive:=fun _=>List ℕ) (tB F U u x r tl) (Nat.lor u (Nat.lor (U x) (U y)) :: tB F U u x r tl)
  (hit (F x) (F y)):List ℕ)=_
 cases hit (F x) (F y)<;>rfl
lemma tB_mem {F U:W->ℕ} {u:ℕ} {x:W} {tl:List ℕ} {e:ℕ}:∀ {r:List W},e∈tB F U u x r tl → (∃ y∈r,hit (F x) (F y)=true/\e=u|||(U x|||U y))\/e∈tl:=by
 intro r
 induction r with
 | nil=>intro h;exact Or.inr h
 | cons y r ih =>
  intro h
  rw [tB_cons] at h
  cases h1:hit (F x) (F y) with
  | false =>
   rw [h1,cond_false] at h
   rcases ih h with ⟨y',hy',q⟩ | h
   . exact Or.inl ⟨y',by simp [hy'],q⟩
   . exact Or.inr h
  | true =>
   rw [h1,cond_true] at h
   rcases List.mem_cons.1 h with rfl | h
   . exact Or.inl ⟨y,by simp,h1,rfl⟩
   . rcases ih h with ⟨y',hy',q⟩ | h
     . exact Or.inl ⟨y',by simp [hy'],q⟩
     . exact Or.inr h
lemma tA_mem {F U:W->ℕ} {u:ℕ} {tl:List ℕ} {e:ℕ}:∀ {nb:List W},e∈tA F U u nb tl → (∃ x y,[x,y].Sublist nb/\hit (F x) (F y)=true/\e=u|||(U x|||U y))\/e∈tl:=by
 intro nb
 induction nb with
 | nil=>intro h;exact Or.inr h
 | cons x r ih =>
  intro h
  change e∈tB F U u x r (tA F U u r tl) at h
  rcases tB_mem h with ⟨y,hy,q1,q2⟩ | h
  . exact Or.inl ⟨x,y,(List.singleton_sublist.2 hy).cons₂ _,q1,q2⟩
  . rcases ih h with ⟨x',y',q0,q1,q2⟩ | h
    . exact Or.inl ⟨x',y',q0.cons _,q1,q2⟩
    . exact Or.inr h
lemma tL_mem {F U:W->ℕ} {e:ℕ}:∀ {v:List W},e∈tL F U v->∃ w1 w2 w3,[w1,w2,w3].Sublist v∧hit (F w1) (F w2)=true/\hit (F w1) (F w3)=true/\hit (F w2) (F w3)=true/\e=U w1|||(U w2|||U w3):=by
 intro v
 induction v with
 | nil=>intro h;exact absurd h (List.not_mem_nil)
 | cons w t ih =>
  intro h
  change e∈tA F U (U w) (nbL F w t) (tL F U t) at h
  rcases tA_mem h with ⟨x,y,q0,q1,q2⟩ | h
  . have hx:x∈nbL F w t:=q0.subset (by simp)
    have hy:y∈nbL F w t:=q0.subset (by simp)
    exact ⟨w,x,y,(q0.trans (nbL_sub F w t)).cons₂ _,Y9 hx,Y9 hy,q1,q2⟩
  . obtain ⟨w1,w2,w3,h1,h2⟩:=ih h
    exact ⟨w1,w2,w3,h1.cons _,h2⟩
lemma pen_eq (l o:ℕ) (v:List W) (a c:W):pen l o v a c=bif avoid (uF l o a|||uF l o c) (tL (flag false l o) (uF l o) v) then 2 else bif avoid (uF l o a|||uF l o c) (eL (flag false l o) (uF l o) v) then 1 else 0:=by
 show (Bool.rec (motive:=fun _=>ℕ) (Bool.rec (motive:=fun _=>ℕ) 0 1 (avoid (uF l o a|||uF l o c) (eL (flag false l o) (uF l o) v))) 2
  (avoid (uF l o a|||uF l o c) (tL (flag false l o) (uF l o) v)):ℕ)=_
 cases avoid (uF l o a|||uF l o c) (tL (flag false l o) (uF l o) v) <;>
  cases avoid (uF l o a|||uF l o c) (eL (flag false l o) (uF l o) v)<;>rfl
lemma JI (l o:ℕ) (v:List W) (x y:W):(bif avoid (uF l o x|||uF l o y) (eL (flag false l o) (uF l o) v) then 1 else 0) ≤ pen l o v x y:=by
 rw [pen_eq];cases avoid (uF l o x|||uF l o y) (tL (flag false l o) (uF l o) v)<;>cases avoid (uF l o x|||uF l o y) (eL (flag false l o) (uF l o) v)<;>simp
lemma JJ (l o:ℕ) (v:List W) (x y:W):(bif avoid (uF l o x|||uF l o y) (tL (flag false l o) (uF l o) v) then 2 else 0) ≤ pen l o v x y:=by
 rw [pen_eq];cases avoid (uF l o x|||uF l o y) (tL (flag false l o) (uF l o) v)<;>cases avoid (uF l o x|||uF l o y) (eL (flag false l o) (uF l o) v)<;>simp
lemma KF {P:(ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->X->X->Bool} (hP_cong:∀ {h h':ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W},(∀ p da dc s x y,h p a c da dc s x y=h' p a c da dc s x y)->P h (mkx d l o a) (mkx d l o c)=P h' (mkx d l o a) (mkx d l o c)) {f:ℕ->ℕ->List W->Bool} {l m g e n z:ℕ} {d:Bool} {v:List W} {a c:W} {go:(X->X->Bool)->List X->Bool} {cardS:ℕ} (hn1:1 ≤ n) (hSe:cardS ≤ e) (hp1:n ≤ e->cardS+pen l (wst d l v) v a c ≤ e) (hp2:n ≤ e->cardS+pen l (wst d l v) v c a ≤ e) (hgo:∀ H,go (P H) (v.map (mkx d l (wst d l v)))=false->P H (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/P H (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false) (hp:(bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (P (fun p=>modeF n e (mid (f p) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) else go (P (fun p=>hPT (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (fun p=>hP (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (fun p=>hPE (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (fun p=>modeF n e (mid (f p) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))))=false):(∃ e1,cardS ≤ e1/\P (fun p=>modeF n e1 (mid (f p) m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false)\/(∃ e1,cardS ≤ e1/\P (fun p=>modeF n e1 (mid (f p) m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false):=by
 cases hne:Nat.ble n e with
 | false=>rw [hne,Bool.cond_false] at hp;rcases hgo _ hp with h | h;exact Or.inl ⟨e,hSe,h⟩;exact Or.inr ⟨e,hSe,h⟩
 | true =>
  rw [hne,Bool.cond_true] at hp
  have hnle:=Nat.le_of_ble_eq_true hne;have q1:=hp1 hnle;have q2:=hp2 hnle
  cases h1:Nat.ble (Nat.succ n) e with
  | false =>
   rw [h1,Bool.cond_false] at hp
   have hne_eq:n=e:=by have:¬ n+1 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h1;simp at h1 };omega
   rcases hgo _ hp with h | h
   . exact Or.inl ⟨_,by have:=JI l (wst d l v) v a c;omega,(hP_cong (fun p=>YZ hne_eq hn1)).symm.trans h⟩
   . exact Or.inr ⟨_,by have:=JI l (wst d l v) v c a;omega,(hP_cong (fun p=>YZ hne_eq hn1)).symm.trans h⟩
  | true =>
   rw [h1,Bool.cond_true] at hp
   cases h2:Nat.ble (Nat.succ (Nat.succ n)) e with
   | false =>
    rw [h2,Bool.cond_false] at hp
    rcases hgo _ hp with h | h
    . exact Or.inl ⟨_,by omega,(hP_cong (fun p=>hP_eq (f p) l m g e n z (wst d l v) v a c)).symm.trans h⟩
    . exact Or.inr ⟨_,by omega,(hP_cong (fun p=>hP_eq (f p) l m g e n z (wst d l v) v c a)).symm.trans h⟩
   | true =>
    rw [h2,Bool.cond_true] at hp
    have h2le:=Nat.le_of_ble_eq_true h2
    cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e with
    | false =>
     rw [h3,Bool.cond_false] at hp
     have he2:e=n+2:=by have:¬ n+3 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h3;simp at h3 };omega
     rcases hgo _ hp with h | h
     . exact Or.inl ⟨_,by have:=JJ l (wst d l v) v a c;omega,(hP_cong (fun p=>Y0 he2)).symm.trans h⟩
     . exact Or.inr ⟨_,by have:=JJ l (wst d l v) v c a;omega,(hP_cong (fun p=>Y0 he2)).symm.trans h⟩
    | true=>rw [h3,Bool.cond_true] at hp;rcases hgo _ hp with h | h;exact Or.inl ⟨e,hSe,h⟩;exact Or.inr ⟨e,hSe,h⟩
lemma guard_pick {P:(W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->X->X->Bool} (hP_cong:∀ {h h':W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W},(∀ da dc s x y,h a c da dc s x y=h' a c da dc s x y)->P h (mkx d l o a) (mkx d l o c)=P h' (mkx d l o a) (mkx d l o c)) {f:ℕ->List W->Bool} {l m g e n z:ℕ} {d:Bool} {v:List W} {a c:W} {go:(X->X->Bool)->List X->Bool} {cardS:ℕ} (hn1:1 ≤ n) (hSe:cardS ≤ e) (hp1:n ≤ e->cardS+pen l (wst d l v) v a c ≤ e) (hp2:n ≤ e->cardS+pen l (wst d l v) v c a ≤ e) (hgo:∀ h,go h (v.map (mkx d l (wst d l v)))=false->h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false) (hp:(bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (P (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) else go (P (hPT f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (hP f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (hPE f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v))) else go (P (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))))=false):(∃ e1,cardS ≤ e1/\P (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false)∨(∃ e1,cardS ≤ e1/\P (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false):=by
 cases hne:Nat.ble n e with
 | false =>
  rw [hne,cond_false] at hp
  rcases hgo _ hp with h | h
  . exact Or.inl ⟨e,hSe,h⟩
  . exact Or.inr ⟨e,hSe,h⟩
 | true =>
  rw [hne,cond_true] at hp
  have hnle:=Nat.le_of_ble_eq_true hne
  have q1:=hp1 hnle;have q2:=hp2 hnle
  cases h1:Nat.ble (Nat.succ n) e with
  | false =>
   rw [h1,cond_false] at hp
   have hne_eq:n=e:=by have:¬ n+1 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h1;simp at h1 };omega
   rcases hgo _ hp with h | h
   . exact Or.inl ⟨_,by have:=JI l (wst d l v) v a c;omega,(hP_cong (YZ hne_eq hn1)).symm.trans h⟩
   . exact Or.inr ⟨_,by have:=JI l (wst d l v) v c a;omega,(hP_cong (YZ hne_eq hn1)).symm.trans h⟩
  | true =>
   rw [h1,cond_true] at hp;have h1le:=Nat.le_of_ble_eq_true h1
   cases h2:Nat.ble (Nat.succ (Nat.succ n)) e with
   | false =>
    rw [h2,cond_false] at hp
    rcases hgo _ hp with h | h
    . exact Or.inl ⟨_,by omega,(hP_cong (hP_eq f l m g e n z (wst d l v) v a c)).symm.trans h⟩
    . exact Or.inr ⟨_,by omega,(hP_cong (hP_eq f l m g e n z (wst d l v) v c a)).symm.trans h⟩
   | true =>
    rw [h2,cond_true] at hp;have h2le:=Nat.le_of_ble_eq_true h2
    cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e with
    | false =>
     rw [h3,cond_false] at hp
     have he2:e=n+2:=by have:¬ n+3 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h3;simp at h3 };omega
     rcases hgo _ hp with h | h
     . exact Or.inl ⟨_,by have:=JJ l (wst d l v) v a c;omega,(hP_cong (Y0 he2)).symm.trans h⟩
     . exact Or.inr ⟨_,by have:=JJ l (wst d l v) v c a;omega,(hP_cong (Y0 he2)).symm.trans h⟩
    | true =>
     rw [h3,cond_true] at hp
     rcases hgo _ hp with h | h
     . exact Or.inl ⟨e,hSe,h⟩
     . exact Or.inr ⟨e,hSe,h⟩
lemma uF_avoid {l o e q:ℕ} {w b:W} (h0:e&&&q=0) (h1:∀ i,(uF l o w).testBit i=true->e.testBit i=true) (h2:∀ i,(uF l o b).testBit i=true->q.testBit i=true) (hne:uF l o w≠0):w.s≠b.s:=by
 intro hs
 have hu:uF l o w=uF l o b:=by unfold uF;rw [hs]
 obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
 have h3:=congrArg (fun x=>x.testBit i) h0
 simp only [Nat.testBit_and,Nat.zero_testBit] at h3
 rw [h1 i hi,h2 i (hu ▸ hi)] at h3
 exact absurd h3 (by decide)
lemma JV {k t n y:ℕ} {Q:Prop} (hy:y=0\/(y=1/\n+t=k/\Q)):n ≤ k - t - y->k - t - y=k - t:=by
 rcases hy with rfl | ⟨rfl,h1,_⟩<;>intro h<;>omega
lemma Q7 {n e:ℕ} {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {a c:W} {da dc:ℕ} {s x y:ℕ} (hf:modeF n e h a c da dc s x y=false) (h0:¬ n ≤ e->da=0/\dc=0) (h1:¬ n+1 ≤ e->da=0\/dc=0):h a c da dc s x y=false:=by
 unfold modeF at hf
 cases b1:Nat.ble n e with
 | false =>
  have:=h0 (fun h=>by rw [Nat.ble_eq_true_of_le h] at b1;simp at b1)
  rw [b1,this.1,this.2] at hf;rw [this.1,this.2];exact hf
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=h1 (fun h=>by rw [Nat.ble_eq_true_of_le h] at b2;simp at b2)
   rw [b1,b2] at hf
   rcases this with rfl | rfl
   . simp only [Bool.cond_true,Bool.cond_false,f1,Nat.beq_refl] at hf;exact hf
   . simp only [Bool.cond_true,Bool.cond_false,f1,Nat.beq_refl] at hf
     cases hda:Nat.beq da 0<;>rw [hda] at hf<;>exact hf
  | true=>rw [b1,b2] at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma QX {rk p:ℕ} {h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d d':Bool} {l o:ℕ} {a c:W} (hp:pairKR rk p h (mkx d l o a) (mkx d l o c)=false) (hle:p ≤ rkOf rk d' a.r c.r):h (rkOf rk d' a.r c.r) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false:=by
 have hb:Nat.ble p (rkOf rk d' a.r c.r)=true:=Nat.ble_eq_true_of_le hle
 change (br
   (br false
    (stR (rkOf rk true a.r c.r) (fun r1=>h r1 a c (dfc d true l o a c) (dfc d true l o c a) (opW true a c).s (opW true a c).a (opW true a c).b))
    (Nat.ble p (rkOf rk true a.r c.r))) true
   (br false
    (stR (rkOf rk false a.r c.r) (fun r0=>h r0 a c (dfc d false l o a c) (dfc d false l o c a) (opW false a c).s (opW false a c).a (opW false a c).b))
    (Nat.ble p (rkOf rk false a.r c.r))):Bool)=false at hp
 simp only [bR,Qt] at hp
 cases d'
 . rw [hb,Bool.cond_true] at hp
   revert hp;cases h (rkOf rk false a.r c.r) a c (dfc d false l o a c) (dfc d false l o c a) (opW false a c).s (opW false a c).a (opW false a c).b<;>simp
 . rw [hb,Bool.cond_true] at hp
   revert hp;cases (bif Nat.ble p (rkOf rk false a.r c.r) then h (rkOf rk false a.r c.r) a c (dfc d false l o a c) (dfc d false l o c a) (opW false a c).s (opW false a c).a (opW false a c).b else false)<;>simp
lemma Q1 {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W} (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool):h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false:=by
 simp only [pair,mkx,bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 . cases d'
   . rw [Bool.not_eq_true] at h1;exact h1
   . exact hp
lemma put_eq {m:ℕ} {o:W} {v:List W} (ho:Nat.lor o.a o.b=o.c) (hr:o.r=0) (h0:o.s≠0) (h1:o.s≠m) (h:List W->Bool):put m o.s o.a o.b v h=ins o v h:=by
 have hb0:Nat.beq o.s 0=false:=Bool.eq_false_iff.2 fun h=>h0 (Nat.eq_of_beq_eq_true h)
 have hb1:Nat.beq o.s m=false:=Bool.eq_false_iff.2 fun h=>h1 (Nat.eq_of_beq_eq_true h)
 simp only [put,Qs,hb0,hb1,ho]
 rw [<- hr]
lemma JN {f:ℕ->List W->Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:ℕ} {d':Bool} (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b=false) (hg:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true):kids (child f g) e n (z+(a.c&&&c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)=false:=by
 have ec:Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:=by cases d'<;>rfl
 simp only [mid,Qs,ec] at h
 have hg':Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g=true:=hg
 rw [hg'] at h
 exact h
lemma Jt {ch:((List W->Bool)->Bool)->ℕ->Bool} {e n z x y a c:ℕ} {oa oc:Bool} {mk:(List W->Bool)->Bool} (h:kids ch e n z x y a c oa oc mk=false):(oa=true->oc=true->ch (fun h=>mk (fun r=>rm a c r h)) z=false)∧(oc=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm c c r h)) (z - x)=false)∧(oa=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm a a r h)) (z - y)=false)∧(n+2 ≤ e->ch mk (z - x - y)=false):=by
 simp only [kids,bR] at h
 have b1:n+1 ≤ e->Nat.ble (Nat.succ n) e=true:=fun h=>Nat.ble_eq_true_of_le h
 have b2:n+2 ≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=fun h=>Nat.ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 . intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases ch (fun h=>mk (fun r=>rm a c r h)) z<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   revert h;simp only [Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)=false
   cases ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   revert h;simp only [Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)=false
   cases ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)<;>simp
 . intro h2;rw [b2 h2] at h
   revert h;simp only [Bool.cond_true]
   change _->ch mk (Nat.sub (Nat.sub z x) y)=false
   cases ch mk (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma rect_ok {t k k':ℕ} {r:List W} {S:Finset ℕ} (hr:RG l r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (hn:r.length+t=k+1):rect (Qa t) l (wst (Qa t) l r) r []=false:=by
 cases hrect:rect (Qa t) l (wst (Qa t) l r) r [] with
 | false=>rfl
 | true =>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:=by omega
  rw [rect_false (o:=wst (Qa t) l r)] at hrect;. simp at hrect
  . have hnd:r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=Zc hhit
    have hu:∀ w,∀ i,(Nat.land (sp (Qa t) l w) (wst (Qa t) l r)).testBit i=true->AA.testBit i=true:=by
      intro w i hi
      simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi
      exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=Qk Ja (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=Qk Ja (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=Qk JP (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=Qk JP (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=JX hr.rep ha a3
    obtain ⟨l2,u2⟩:=JX hr.rep hb' b3
    obtain ⟨l3,u3⟩:=JX hr.rep ha c3
    obtain ⟨l4,u4⟩:=JX hr.rep hb' d3
    have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | htp
    . have hd':Qa 0=false:=by simp [Qa]
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':Qa t=true:=by simp [Qa,htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma Y2 {r:List W} {S:Finset ℕ} {d:Bool} (hr:RG l r S) {a b:W} (ha:a∈r) (hb:b∈r) (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain ⟨ua,pa,efa,hua⟩:=YD hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=YD hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=Zc h
 have hAa:∀ i,ua.testBit i=true->AA.testBit i=true:=fun i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀ i,ub.testBit i=true->AA.testBit i=true:=fun i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=Qk Ja hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=Qk Ja hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=Qk JP hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=Qk JP hAb hs2 y2
 obtain ⟨l1,u1,p1⟩:=hua i1 a3
 obtain ⟨l2,u2,p2⟩:=hub i2 b3
 obtain ⟨l3,u3,p3⟩:=hua j1 c3
 obtain ⟨l4,u4,p4⟩:=hub j2 d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
lemma hit_ht {r:List W} {S:Finset ℕ} {d:Bool} (hr:RG l r S) {a b:W} (ha:a∈r) (hb:b∈r) (h:hit (flag false l (wst d l r) a) (flag false l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=Zc h
 have hu:∀ w,∀ i,(Nat.land (sp false l w) (wst d l r)).testBit i=true->AA.testBit i=true:=by
   intro w i hi
   simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi
   exact (X.lg i hi.1.1).2
 have uq:∀ {w:W} {i:ℕ},w∈r->(Nat.land (sp false l w.s) (wst d l r)).testBit i=true →
    l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=true:=by
   intro w i hw hi
   have hi2:=hi
   simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi2
   obtain ⟨⟨hl,hs⟩,ho⟩:=hi2
   have hsd:sepb NN d w.s i=true:=by
    cases d
    . exact hs
    . exact JQ _ hs
   obtain ⟨q1,q2⟩:=JX hr.rep hw (d:=d) (l:=l) (i:=i) (by
    simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true];exact ⟨⟨hl,hsd⟩,ho⟩)
   refine ⟨q1,q2,?_⟩
   revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 obtain ⟨i1,a1,a2,a3⟩:=Qk Ja (hu a.s) hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=Qk Ja (hu b.s) hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=Qk JP (hu a.s) hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=Qk JP (hu b.s) hs2 y2
 obtain ⟨l1,u1,p1⟩:=uq ha a3
 obtain ⟨l2,u2,p2⟩:=uq hb b3
 obtain ⟨l3,u3,p3⟩:=uq ha c3
 obtain ⟨l4,u4,p4⟩:=uq hb d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma Zu {f:ℕ} {m:List ℕ} (h:hits f m=true):∃ e∈m,hit f e=true:=by
 by_contra hc
 push Not at hc
 rw [Js fun e he=>by simpa using hc e he] at h;simp at h
lemma app_mem {x y:List ℕ} {e:ℕ}:e∈app x y↔e∈x\/e∈y:=by
 induction x with
 | nil=>simp [app]
 | cons a x ih =>
  change e∈a :: app x y↔_
  simp only [List.mem_cons,ih,or_assoc]
def CmOk (F:W->ℕ) (r:List W) (col:ℕ->ℕ) (c:Cm):Prop:=∃ κ ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e/\col w.s=κ) ∧
 ∀ e∈c.b,∃ w∈r,F w=e/\col w.s=1 - κ
lemma Xf {F:W->ℕ} {r:List W} {col:ℕ->ℕ} {k:List Cm->Bool} {w:W} (hw1:col w.s ≤ 1) (hh:∀ w'∈r,hit (F w) (F w')=true->col w.s≠col w'.s) (hk:∀ cs,(∀ c∈cs,CmOk F (w :: r) col c)->k cs=false):∀ (cs:List Cm) (S O:List ℕ) (Q:List Cm),(∀ c∈cs,CmOk F r col c)->(∀ c∈Q,CmOk F (w :: r) col c)->(∀ e∈S,∃ w'∈w :: r,F w'=e/\col w'.s=col w.s) → (∀ e∈O,∃ w'∈w :: r,F w'=e/\col w'.s=1 - col w.s)->join k (F w) cs S O Q=false:=by
 intro cs
 induction cs with
 | nil =>
  intro S O Q _ hQ hS hO
  refine hk _ fun c hc=>?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  . exact ⟨col w.s,hw1,hS,hO⟩
  . exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO
  have hc:=hcs c (by simp)
  have hcs':∀ c∈cs,CmOk F r col c:=fun c' h=>hcs c' (by simp [h])
  obtain ⟨κ,hκ,ha,hb⟩:=hc
  have e:join k (F w) (c :: cs) S O Q=bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
    else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)):=by
   change (br
    (br (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
    (br (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a):Bool)=_
   rw [bR,bR,bR]
  rw [e]
  have hA:hits (F w) c.a=true->κ=1 - col w.s:=by
   intro h
   obtain ⟨x,hx,hhx⟩:=Zu h
   obtain ⟨w',hw',e1,e2⟩:=ha x hx
   have:=hh w' hw' (by rw [e1];exact hhx)
   omega
  have hB:hits (F w) c.b=true->κ=col w.s:=by
   intro h
   obtain ⟨x,hx,hhx⟩:=Zu h
   obtain ⟨w',hw',e1,e2⟩:=hb x hx
   have:=hh w' hw' (by rw [e1];exact hhx)
   omega
  have up:∀ {κ':ℕ} {L:List ℕ},(∀ e∈L,∃ w'∈r,F w'=e/\col w'.s=κ')->∀ e∈L,∃ w'∈w :: r,F w'=e/\col w'.s=κ':=by
   intro κ' L h e he
   obtain ⟨w',h1,h2⟩:=h e he
   exact ⟨w',by simp [h1],h2⟩
  cases h1:hits (F w) c.a with
  | true =>
   have k1:=hA h1
   cases h2:hits (F w) c.b with
   | true=>have k2:=hB h2;omega
   | false =>
    simp only [cond_true,cond_false]
    refine ih _ _ _ hcs' hQ ?_ ?_
    . intro e he
      rcases app_mem.1 he with h | h
      . obtain ⟨w',q1,q2,q3⟩:=up hb e h;exact ⟨w',q1,q2,by omega⟩
      . exact hS e h
    . intro e he
      rcases app_mem.1 he with h | h
      . obtain ⟨w',q1,q2,q3⟩:=up ha e h;exact ⟨w',q1,q2,by omega⟩
      . exact hO e h
  | false =>
   cases h2:hits (F w) c.b with
   | true =>
    have k2:=hB h2
    simp only [cond_true,cond_false]
    refine ih _ _ _ hcs' hQ ?_ ?_
    . intro e he
      rcases app_mem.1 he with h | h
      . obtain ⟨w',q1,q2,q3⟩:=up ha e h;exact ⟨w',q1,q2,by omega⟩
      . exact hS e h
    . intro e he
      rcases app_mem.1 he with h | h
      . obtain ⟨w',q1,q2,q3⟩:=up hb e h;exact ⟨w',q1,q2,by omega⟩
      . exact hO e h
   | false =>
    simp only [cond_false]
    refine ih _ _ _ hcs' ?_ hS hO
    intro c' hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    . exact ⟨κ,hκ,up ha,up hb⟩
    . exact hQ c' hc'
lemma bip_aux {d:Bool} {l o:ℕ} {col:ℕ->ℕ}:∀ (v r:List W) (cs:List Cm),(∀ w∈v,col w.s ≤ 1)->(∀ c∈cs,CmOk (flag2 d l o) r col c) → (∀ w∈v,∀ w'∈r,hit (flag2 d l o w) (flag2 d l o w')=true->col w.s≠col w'.s) → v.Pairwise (fun a b=>hit (flag2 d l o b) (flag2 d l o a)=true->col b.s≠col a.s)->bip d l o v cs=false:=by
 intro v
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs h1 h2 h3 h4
  rw [List.pairwise_cons] at h4
  change join (bip d l o v) (flag2 d l o w) cs [flag2 d l o w] [] []=false
  refine Xf (F:=flag2 d l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
  . intro cs' hcs'
    refine ih (w :: r) cs' (fun x hx=>h1 x (by simp [hx])) hcs' ?_ h4.2
    intro x hx w' hw'
    simp only [List.mem_cons] at hw'
    rcases hw' with rfl | hw'
    . exact h4.1 x hx
    . exact h3 x (by simp [hx]) w' hw'
  . intro e he
    simp only [List.mem_singleton] at he
    exact ⟨w,by simp,he.symm,rfl⟩
lemma ZX:∀ {m:List ℕ},m.Pairwise (fun p q=>hit p q=false)->anyE m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
  intro h
  rw [List.pairwise_cons] at h
  change (br (anyE t) true (hits f t):Bool)=false
  rw [bR,Js h.1,ih h.2];rfl
lemma rmF_eq (F:W->ℕ) (f:ℕ) (t:List W):rmF f (t.map F)=(t.eraseP (fun q=>hit f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=fun _=>List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)):List ℕ)=_
  rw [List.eraseP_cons]
  cases h:hit f (F x)
  . simp [ih]
  . simp
lemma KZ {α:Type} {p:α->Bool} {a:α}:∀ {t:List α},t.Nodup->a∈t->p a=true->(∀ x∈t,p x=true->x=a)->a∉t.eraseP p:=by
 intro t
 induction t with
 | nil=>intro _ h;simp at h
 | cons x t ih =>
  intro hn ha hp hx
  rw [List.nodup_cons] at hn
  rw [List.eraseP_cons]
  cases h:p x
  . have hax:a≠x:=fun e=>by rw [<- e,hp] at h;simp at h
    simp only [Bool.false_eq_true,if_false,List.mem_cons,not_or]
    simp only [List.mem_cons] at ha
    exact ⟨hax,ih hn.2 (ha.resolve_left hax) hp fun y hy=>hx y (by simp [hy])⟩
  . have:=hx x (by simp) h
    subst this
    simpa using hn.1
lemma star_false {F:W->ℕ} {a:W}:∀ {v:List W},v.Nodup->star (v.map F)=false → ∃ p q:W,[p,q].Sublist v/\hit (F p) (F q)=true/\p≠a/\q≠a:=by
 intro v hn hst
 by_contra hno
 push Not at hno
 have bad:∀ p q:W,[p,q].Sublist v->hit (F p) (F q)=true->p=a\/q=a:=by
  intro p q h1 h2
  by_cases h:p=a
  . exact Or.inl h
  . exact Or.inr (hno p q h1 h2 h)
 clear hno
 have key:star (v.map F)=true:=by
  clear hst
  induction v with
  | nil=>rfl
  | cons w t ih =>
   rw [List.nodup_cons] at hn
   have bt:∀ p q:W,[p,q].Sublist t->hit (F p) (F q)=true->p=a\/q=a:=fun p q h=>bad p q (h.cons w)
   have e:star ((w :: t).map F)=bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
      (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F):=by
    change (br (star (t.map F)) (br true (br
      (br true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)):Bool)=_
    rw [bR,bR,bR,bR]
   rw [e]
   have edge:∀ u:List W,u.Sublist t->a∉u->anyE (u.map F)=false:=by
    intro u hu ha
    refine ZX ?_
    rw [List.pairwise_map,List.pairwise_iff_forall_sublist]
    intro p q hpq
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have hm:∀ x∈[p,q],x∈u:=fun x hx=>hpq.subset hx
    rcases bt p q (hpq.trans hu) hc with rfl | rfl
    . exact ha (hm p (by simp))
    . exact ha (hm q (by simp))
   cases h1:hits (F w) (t.map F) with
   | false=>rw [cond_false];exact ih hn.2 bt
   | true =>
    rw [cond_true]
    have part:∀ q∈t,hit (F w) (F q)=true->w=a\/q=a:=fun q hq h=>bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
    by_cases hwa:w=a
    . subst hwa
      rw [edge t (List.Sublist.refl t) hn.1];rfl
    . have pa:∀ q∈t,hit (F w) (F q)=true->q=a:=fun q hq h=>(part q hq h).resolve_left hwa
      obtain ⟨x,hx,hhx⟩:=Zu h1
      obtain ⟨q,hq,rfl⟩:=List.mem_map.1 hx
      have hqa:=pa q hq hhx
      subst hqa
      have hna:q∉t.eraseP (fun q=>hit (F w) (F q)):=KZ hn.2 hq hhx pa
      rw [rmF_eq,edge _ List.eraseP_sublist hna]
      have:hits (F w) ((t.eraseP (fun q=>hit (F w) (F q))).map F)=false:=by
       refine Js fun e he=>?_
       obtain ⟨y,hy,rfl⟩:=List.mem_map.1 he
       by_contra hc
       rw [Bool.not_eq_false] at hc
       have hyt:y∈t:=List.eraseP_sublist.subset hy
       exact hna (pa y hyt hc ▸ hy)
      rw [this]
      cases anyE (t.map F)<;>rfl
 rw [key] at hst;simp at hst
lemma YX (d:Bool) (l o:ℕ) (v:List W):∀ k,flk d l o v k=k (v.map (flag2 d l o)):=by
 induction v with
 | nil=>intro k;rfl
 | cons w v ih =>
  intro k
  change flk d l o v (fun r=>k (flag2 d l o w :: r))=_
  rw [ih];rfl
lemma fhit_eq (F:W->ℕ) (f:ℕ) (t:List W):fhit f (t.map F)=(t.filter (fun q=>hit f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=fun _=>List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)):List ℕ)=_
  rw [List.filter_cons]
  cases hit f (F x)<;>simp [ih]
lemma anyE_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀ w∈v,col w.s ≤ 0) (hp:v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)):anyE (v.map F)=false:=by
 refine ZX ?_
 rw [List.pairwise_map]
 refine hp.imp_of_mem fun {a b} ha hb h=>?_
 cases hh:hit (F a) (F b)
 . rfl
 . exfalso;have:=h hh;have:=hc a ha;have:=hc b hb;omega
lemma J8 {g:List ℕ->Bool} {c:ℕ} (hg:∀ {F:W->ℕ} {col:ℕ->ℕ} {v:List W},(∀ w∈v,col w.s ≤ c) → v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false) {F:W->ℕ} {col:ℕ->ℕ}:∀ {v:List W},(∀ w∈v,col w.s ≤ c+1) → v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s) → List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (g (fhit f t))) (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;rfl
 | cons w t ih =>
  intro hc hp
  rw [List.pairwise_cons] at hp
  change (br
   (List.rec (motive:=fun _=>Bool) false (fun f t ih=>br ih true (g (fhit f t))) (t.map F))
   true (g (fhit (F w) (t.map F))):Bool)=false
  rw [bR,fhit_eq]
  have hsub:g ((t.filter (fun q=>hit (F w) (F q))).map F)=false:=by
   let col':ℕ->ℕ:=fun x=>if col x < col w.s then col x else col x - 1
   refine hg (col:=col') ?_ ?_
   . intro u hu
     rw [List.mem_filter] at hu
     have h0:=hc w (by simp)
     have h1:=hc u (by simp [hu.1])
     have h2:=hp.1 u hu.1 hu.2
     dsimp only [col'];split_ifs<;>omega
   . refine (hp.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab hh=>?_
     rw [List.mem_filter] at ha hb
     have h1:=hp.1 a ha.1 ha.2
     have h2:=hp.1 b hb.1 hb.2
     have h3:=hab hh
     dsimp only [col'];split_ifs<;>omega
  rw [hsub,Bool.cond_false]
  exact ih (fun u hu=>hc u (by simp [hu])) hp.2
lemma clq3_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀ w∈v,col w.s ≤ 1) (hp:v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq3 (v.map F)=false :=
 J8 (c:=0) (fun h1 h2=>anyE_col h1 h2) hc hp
lemma Kt {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀ w∈v,col w.s ≤ 2) (hp:v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq4 (v.map F)=false :=
 J8 (c:=1) (fun h1 h2=>clq3_col h1 h2) hc hp
lemma Ku {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀ w∈v,col w.s ≤ 3) (hp:v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq5 (v.map F)=false :=
 J8 (c:=2) (fun h1 h2=>Kt h1 h2) hc hp
lemma clq6_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀ w∈v,col w.s ≤ 4) (hp:v.Pairwise (fun a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq6 (v.map F)=false :=
 J8 (c:=3) (fun h1 h2=>Ku h1 h2) hc hp
def NK (R:ℕ->ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop :=
 (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card < S.card) ∧
 ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card ≤ S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nk_ok {k' t:ℕ} {v:List W} {S:Finset ℕ} (hs:RG l v S) (hm:Min R m T k' t S) (hx:k' ≤ S.card+t) (hst:flk (Qa t) l (wst (Qa t) l v) v star=false):NK R m T k' t S:=by
 rw [YX] at hst
 have hsz:=hm.size
 have av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S/\q∈S/\p≠q/\p≠a/\q≠a/\Ht NN m T (Qa t) S p q:=by
   intro a ha
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
   obtain ⟨p,q,hpq,hh,h1,h2⟩:=star_false (F:=flag2 (Qa t) l (wst (Qa t) l v)) (a:=wa) hs.rep.nodup hst
   have hp:p∈v:=hpq.subset (by simp)
   have hq:q∈v:=hpq.subset (by simp)
   have hne:p≠q:=by
     have:=hs.rep.nodup.sublist hpq
     simpa using this
   refine ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hp,rfl⟩,hs.rep.mem.2 ⟨q,hq,rfl⟩,fun e=>hne (hs.rep.inj hp hq e),fun e=>h1 (hs.rep.inj hp hwa e),
     fun e=>h2 (hs.rep.inj hq hwa e),Y2 X hs hp hq hh⟩
 have he:∀ t',Qa t=true\/t=t'->Qa t=true\/t'=0:=by
   intro t' h
   rcases h with h | h
   . exact Or.inl h
   . subst h
     rcases Nat.eq_zero_or_pos t with h | h
     . exact Or.inr h
     . exact Or.inl (by simp [Qa,h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hab:=hb.1
   have hfS:op d a b∉insert a (insert b U):=fun h=>hb.fresh hl hm.2 (Qd _ _ (by simpa using h))
   have hf:op d a b∉U:=fun h=>hfS (by simp [h])
   have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=Qa t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
   rw [Finset.card_insert_of_notMem hf] at h1
   rw [eS,Finset.card_insert_of_notMem hbU] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have:=Yd hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
   have m1:=Q9 (g:=op d a b) hp
   have m2:=Q9 (g:=op d a b) hq
   have hne:(if p=a\/p=b then op d a b else p)≠(if q=a\/q=b then op d a b else q):=by
     simp only [hpa,hqa,false_or]
     have h1':p=b\/p∈U:=by simp at hp;tauto
     have h2':q=b\/q∈U:=by simp at hq;tauto
     split_ifs with r s s
     . exact absurd (r.trans s.symm) hpq
     . intro e;exact hf (e ▸ h2'.resolve_left s)
     . intro e;exact hf (e ▸ h1'.resolve_left r)
     . exact hpq
   have k1:=h3 _ m1 _ m2 hne this
   have c1:=h2 _ m1;have c2:=h2 _ m2
   omega
 constructor
 . intro d a b S1 k0 hk' hb hl
   by_contra hc
   obtain ⟨hab,U,e1,e2,hal⟩:=id hb
   have hfS:op d a b∉S:=fun h=>hb.fresh hl (by rw [<- hk'];exact hm.2) (Qd _ _ (by simpa using h))
   have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
   have hs1:=(hb.min hl (by rw [<- hk'];exact hm.2)).size.1
   have hcS1:S1.card=U.card+1:=by rw [e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a∈U
   . by_cases hbU:b∈U
     . have:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw [this] at hx;omega
     . exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   . by_cases hbU:b∈U
     . exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,QD]) hbU ha
     . have:S.card=U.card+2:=by
        rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 . rintro a S1 k0 t0 rfl rfl hu hl
   by_contra hc
   obtain ⟨U,rfl,rfl⟩:=id hu
   have hf:a^^^m∉U:=fun h=>hu.fresh hl hm.2 (Qd _ _ (by simp [h]))
   have ha:a∈U:=by
     by_contra ha
     rw [Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha] at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl)
   rw [Finset.card_insert_of_notMem hf] at h1
   rw [eS] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have hpos:Qa (t0+1)=true:=by simp [Qa]
   rw [hpos] at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only [hpa,hqa,if_false] at this
   have m1:p∈insert (a^^^m) U:=by rw [eS] at hp;simp [hp]
   have m2:q∈insert (a^^^m) U:=by rw [eS] at hq;simp [hq]
   have k1:=h3 _ m1 _ m2 hpq this
   have c1:=h2 _ m1;have c2:=h2 _ m2
   omega
lemma tstCore_sound {k k' t:ℕ} {v:List W} {S:Finset ℕ} (hs:RG l v S) (hm:Min R m T k' t S) (hk:k' ≤ k):∃ y,(∀ F:ℕ->Bool,tstCore (Qa t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hsz:=hm.size
 have hcard:=hs.rep.card
 have e:∀ F:ℕ->Bool,tstCore (Qa t) l (k+1 - t) v F=bif Nat.beq v.length (k+1 - t) then (bif rect (Qa t) l (wst (Qa t) l v) v [] then false else F 0) else
   (bif Nat.beq (v.length+1) (k+1 - t) then (bif bip (Qa t) l (wst (Qa t) l v) v [] then false else
    (bif flk (Qa t) l (wst (Qa t) l v) v star then F 0 else F 1)) else
   (bif Nat.beq (v.length+2) (k+1 - t) then (bif flk (Qa t) l (wst (Qa t) l v) v clq4 then false else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then (bif flk (Qa t) l (wst (Qa t) l v) v clq5 then false else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif flk (Qa t) l (wst (Qa t) l v) v clq6 then false else F 0) else F 0)))):=by
  intro F
  change (br
   (br
    (br
      (br
       (br (F 0)
        (br (F 0) false (flk (Qa t) l (wst (Qa t) l v) v clq6))
        (Nat.beq (v.length+4) (k+1 - t)))
       (br (F 0) false (flk (Qa t) l (wst (Qa t) l v) v clq5))
       (Nat.beq (v.length+3) (k+1 - t)))
      (br (F 0) false (flk (Qa t) l (wst (Qa t) l v) v clq4))
      (Nat.beq (v.length+2) (k+1 - t)))
    (br (br (F 1) (F 0) (flk (Qa t) l (wst (Qa t) l v) v star)) false
      (bip (Qa t) l (wst (Qa t) l v) v [])) (Nat.beq (v.length+1) (k+1 - t)))
   (br (F 0) false (rect (Qa t) l (wst (Qa t) l v) v [])) (Nat.beq v.length (k+1 - t)):Bool)=_
  rw [bR,bR,bR,bR,bR,bR,bR,bR,bR,bR,bR]
 have hchr:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1/\(∀ a∈S,f a ≤ x) ∧
   v.Pairwise (fun a b=>hit (flag2 (Qa t) l (wst (Qa t) l v) a) (flag2 (Qa t) l (wst (Qa t) l v) b)=true->f a.s≠f b.s):=by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=Qa t) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h | h
   . exact Or.inr h
   . exact Or.inl (by simp [Qa,h]))
  have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  exact ⟨x,f,q1,q2,hnd.imp_of_mem fun {a b} ha hb hab hh =>
   q3 a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (Y2 X hs ha hb hh)⟩
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,fun F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   have hbip:bip (Qa t) l (wst (Qa t) l v) v []=false:=by
    obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=Qa t) hm.1 hm.2 (by
      rcases Nat.eq_zero_or_pos t with h | h
      . exact Or.inr h
      . exact Or.inl (by simp [Qa,h]))
    refine bip_aux (col:=f) v [] [] ?_ (by simp) (by simp) ?_
    . intro w hw
      have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega
    . have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
      refine hnd.imp_of_mem fun {a b} ha hb hab hh=>?_
      exact q3 b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) (Ne.symm hab) (Y2 X hs hb ha hh)
   cases h3:flk (Qa t) l (wst (Qa t) l v) v star with
   | true=>exact ⟨0,fun F=>by rw [e,h1,h2,hbip,h3];rfl,Or.inl rfl⟩
   | false=>exact ⟨1,fun F=>by rw [e,h1,h2,hbip,h3];rfl,Or.inr ⟨rfl,by omega,nk_ok X hs hm (by omega) h3⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:flk (Qa t) l (wst (Qa t) l v) v clq4=false:=by
      rw [YX]
      exact Kt (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega) q3
    exact ⟨0,fun F=>by rw [e,h1,h2,h3,hcl];rfl,Or.inl rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
      have h4':=Nat.eq_of_beq_eq_true h4
      obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:flk (Qa t) l (wst (Qa t) l v) v clq5=false:=by
       rw [YX]
       exact Ku (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega) q3
      exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,hcl];rfl,Or.inl rfl⟩
    | false =>
      cases h5:Nat.beq (v.length+4) (k+1 - t) with
      | true =>
       have h5':=Nat.eq_of_beq_eq_true h5
       obtain ⟨x,f,q1,q2,q3⟩:=hchr
       have hcl:flk (Qa t) l (wst (Qa t) l v) v clq6=false:=by
        rw [YX]
        exact clq6_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega) q3
       exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5,hcl];rfl,Or.inl rfl⟩
      | false=>exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma tst_sound {k k' t:ℕ} {v:List W} {S:Finset ℕ} (hs:RG l v S) (hm:Min R m T k' t S) (hk:k' ≤ k):∃ y,(∀ F:ℕ->Bool,tst (Qa t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hcov:Nat.beq (cov (Qa t) l v) l=true:=by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(Qu _ _ _ _).1 (by simpa using hc)
   rw [Qi,hli] at hw;simp at hw
  | true =>
   rw [Qu]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hm.1.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [Qi,hli,hs1];rfl⟩
 simpa only [tst,hcov] using tstCore_sound X hs hm hk
lemma cv_ok {t k':ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:RG l v S) (hl:Live R m T k' t S) (h:cv (Qa t) l v b=false):b=false:=by
 have hcov:Nat.beq (cov (Qa t) l v) l=true:=by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(Qu _ _ _ _).1 (by simpa using hc)
   rw [Qi,hli] at hw;simp at hw
  | true =>
   rw [Qu]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [Qi,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp:Qa t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma J1 {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length) (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hp:modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false):∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w∈r,w=opW d' a c\/w∈v:=by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀ w∈v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw [<- Qv,<- e];exact Qd _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw [<- Qv,e];simp [C])
 have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw [<- Qv,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=JG (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=YK hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:dfc (Qa t) d' l (wst (Qa t) l v) a c=da at hp
 generalize hoc:dfc (Qa t) d' l (wst (Qa t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
     dfc (Qa t) d' l (wst (Qa t) l v) x y=0:=by
   intro x y hu
   unfold dfc
   generalize Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)=u at *
   cases d'
   . simp only [Bool.cond_false,nl,nx] at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
   . simp only [Bool.cond_true,nl,nsr] at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=0:=fun h=>by
   rw [<- hoa];exact filt fun i hi=>Q5 X hs.rep hb hl ha h hi
 have fc:c.s∉S'->dc=0:=fun h=>by
   rw [<- hoc];exact filt fun i hi=>Q5 X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw [h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw [put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have hv2:2 ≤ v.length:=by
   rw [<- hs.rep.card]
   have:({a.s,c.s}:Finset ℕ)⊆S:=by
     intro x hx;simp at hx;rcases hx with rfl | rfl;exacts [hb.sub.1,hb.sub.2.1]
   have h2:=Finset.card_le_card this
   rwa [Finset.card_pair hb.1] at h2
 have hpr:Nat.pred v.length+1=v.length:=by simp [Nat.pred_eq_sub_one];omega
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (opW d' a c) a c v ka kc r →
     r.length=S'.card/\StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
     ∀ w∈r,w=opW d' a c\/w∈v:=by
   intro ka kc r h1 h2 h3
   have:=(ZY X hs hm hk hb hl ha hc h1 h2 h3).1
   exact ⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
   by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
   . exact (ZY X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   . exact (ZY X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   . exact (ZY X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   . exact (ZY X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r)->StOk P T l k z' r S'->(∀ w∈r,w=opW d' a c\/w∈v) →
     child f g mk z'=false->∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w∈r,w=opW d' a c\/w∈v :=
   fun {z' r mk} h1 h2 h3 h4=>⟨z',r,Qh X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4
   have hlen:=s4.len;simp at hlen
   have hmid:=JN (Q7 hp (fun h=>by omega) (fun h=>by omega)) hguard
   exact fin hput c3 c4 ((Jt hmid).2.2.2 (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2
   have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=JN (Q7 hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hguard
   exact fin (fun h=>by rw [hput,Zl]) (by simpa using c3) c4 ((Jt hmid).2.1 (b0 (fc q2)) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3
   have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=JN (Q7 hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw [hput,Zl]) (by simpa using c3) c4 ((Jt hmid).2.2.1 (b0 (fa q1)) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1
   have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hmid:=JN (Q7 hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw [hput,Zl]) (by simpa using c3) c4 ((Jt hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma Z9 {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length) (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hp:pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false):∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w∈r,w=opW d' a c\/w∈v :=
 J1 X hs hm hk hd hn hSe hb hl ha hc (Q1 hp d')
end sound
def notW (m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma Yr {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S')) (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)):StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=QE X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=fun h=>hfr (Qd _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW m a):=by
   refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   . change (a.s^^^m)&&&_=_
     rw [Q3 (X.hP j hj).1,wa.cb j hj h];simp
   . change (a.s^^^m)&&&_=_
     rw [Q3 (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only [List.map_cons,List.nodup_cons]
   refine ⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw [<- hs.rep.2];simpa [notW] using hm
 have hov2:∀ x,x∈(notW m a :: v).map W.s↔x=a.s^^^m\/x∈S:=fun x=>by
   rw [<- hs.rep.2];simp [notW]
 have hS':∀ x,x∈S'↔x=a.s^^^m\/(x∈S/\(x=a.s->ka=true)):=by
   intro x
   obtain ⟨U,e1,e2⟩:=hb
   rw [e2,Finset.mem_insert]
   constructor
   . rintro (h | h)
     . exact Or.inl h
     . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
       rintro rfl;rw [hka,e2];simp [h]
   . rintro (h | ⟨h,f1⟩)
     . exact Or.inl h
     . rw [e1] at h;simp only [Finset.mem_insert] at h
       rcases h with h | h
       . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS)
 have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw [hkk] at hsh hS'
     have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine ⟨hn,Finset.ext fun x=>?_⟩
     rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw [hkk] at hsh hS'
     have hn:=(hsh.map W.s).nodup_iff.2 hov
     simp only [List.map_cons,List.nodup_cons] at hn
     refine ⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x)
     rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
     rw [List.mem_toFinset,hS']
     constructor
     . intro h1
       rcases hx.1 (Or.inr h1) with e | e
       . exact Or.inl e
       . exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     . rintro (e | ⟨e,f1⟩)
       . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w∈r,w=notW m a\/w∈v:=by
   intro w hw
   have:w∈notW m a :: v:=by
     cases hkk:ka<;>rw [hkk] at hsh
     . exact List.Perm.subset hsh (by simp [hw])
     . exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j
   have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw [hkk] at hsh
   . have:=Qy hsh j;simp only [Qo,ef] at this;simp;omega
   . have:=Qy hsh j;simp only [Qo,ef] at this;simp;omega
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w)
 have hgood:∀ w∈r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl | h
   . have hg:=hs.good a ha
     refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   . exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - fl a j
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol
   have hl1:=hle j hj
   have h2:=YP ha hs.rep.1 j
   simp only [b'] at hq
   by_cases hkill:a.c.testBit (5 * j)=true
   . refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
     have:fl a j=1:=by simp [fl,hkill]
     omega
   . refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
     have e1:fl a j=0:=by simp [fl,hkill]
     omega
 have hle':=QE X hrep hwok hcl' (hb.min hl hm.2) hk
 refine ⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     . simp [pk]
     . exact JW wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [QI]
   rw [ea,hz]
   conv_lhs=>rw [JW wa]
   rw [QP,QP]
   . refine Qm fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=YP ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=QI a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;have:=QI a j;omega
   . intro j hj;have:=hle j hj;have:=QI a j;omega
end sound
lemma J3 {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW m a) v (fun v=>(bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (br (nots f m g e n z q v r) true (br
    (st (Nat.xor w.s m) (fun s=>st (Nat.sub z w.c) (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
     br (br false
      (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
      (br false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [Qs,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) then true
      else nots f m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QF {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length) (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr) (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k z' r S'/\∀ w∈r,w=notW m a\/w∈v:=by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀ w∈v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m∈_
   have:w.s=a.s^^^m:=e
   rw [<- this];exact Qd _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=JG (notW m a) v hosS
 have h:=J3 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:=by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀ w∈r0,w=notW m a\/w∈v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=Yr X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)<;>simp
   exact ⟨_,_,Qh X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
    rw [J9];exact (Qj hnd har).trans hr0
   have hst:=Yr X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)=false:=by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)<;>simp
   exact ⟨_,_,Qh X (Zl _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma Qf {p:X->Bool} {xs:List X} (h:scan p xs=false):∀ c∈xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (br (scan p r) true (p a):Bool)=false at h
  rw [bR] at h
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  . revert h;cases p c<;>simp
  . refine ih ?_ c hc
    revert h;cases scan p r<;>simp
lemma KS {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (fun a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (br (pairs h r) true (scan (h a) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . apply Qf;revert hp;cases scan (h a) r<;>simp
  . apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):Nat.beq x y=false:=Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
lemma Jw {h:X->X->Bool} {xs:List X} {q:ℕ} {a c:X} (hp:pairsP q h xs=false) (ha:a∈xs) (hq:a.s=q) (hc:c∈xs) (hcq:c.s≠q):h a c=false:=by
 have h1:=Qf hp a ha
 simp only [bR] at h1
 rw [hq,Nat.beq_refl,Bool.cond_true] at h1
 have h2:=Qf h1 c hc
 beta_reduce at h2
 rwa [beq_f hcq,Bool.cond_false] at h2
lemma Zi {h:X->X->Bool} {xs:List X} {q q':ℕ} {a c:X} (hp:pairsQ q q' h xs=false) (ha:a∈xs) (hq:a.s=q) (hc:c∈xs) (hcq:c.s=q'):h a c=false:=by
 have h1:=Qf hp a ha
 simp only [bR] at h1
 rw [hq,Nat.beq_refl,Bool.cond_true] at h1
 have h2:=Qf h1 c hc
 beta_reduce at h2
 rwa [hcq,Nat.beq_refl,Bool.cond_true] at h2
lemma QQ (t:ℕ):pos t=Qa t:=by cases t<;>simp [pos,Qa]
lemma JF {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r=0):a∈fr xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈Bool.rec (motive:=fun _=>List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [h];simp
  . cases Nat.beq x.w.r 0
    . exact ih ha
    . exact List.mem_cons_of_mem _ (ih ha)
lemma QL {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈Bool.rec (motive:=fun _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [beq_f h];simp
  . cases Nat.beq x.w.r 0
    . exact List.mem_cons_of_mem _ (ih ha)
    . exact ih ha
lemma Zx {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c):h a c=false\/h c a=false:=by
 have hpw:=KS hp
 have:Std.Symm (fun a c:L_meta_89179.X=>h a c=false\/h c a=false):=⟨fun a b h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false\/h c a=false) fun h=>Or.inl h).forall ha hc hne
lemma Kh {h:X->X->Bool} {xs:List X} (hp:pairsN h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (hr:a.w.r=0\/c.w.r=0):h a c=false\/h c a=false:=by
 simp only [pairsN,bR] at hp
 cases h1:pairs h (fr xs) with
 | true=>rw [h1] at hp;simp at hp
 | false =>
  rw [h1,cond_false] at hp
  by_cases hra:a.w.r=0
  . by_cases hrc:c.w.r=0
    . exact Zx h1 (JF ha hra) (JF hc hrc) hne
    . exact Or.inl (Qf (Qf hp a (JF ha hra)) c (QL hc hrc))
  . have hrc:=hr.resolve_left hra
    exact Or.inr (Qf (Qf hp c (JF hc hrc)) a (QL ha hra))
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀ w∈v,w.r=0\/w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma YJ (d:Bool) (a c:W):(opW d a c).r=0:=by cases d<;>rfl
lemma YE (v:List W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw [ih];rfl
lemma frz_len (v:List W):(frz v).length=v.length:=by
 have:=congrArg List.length (YE v);simpa using this
lemma YY {v:List W} {w:W} (hw:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3⟩:=by
 induction v with
 | nil=>simp [frz] at hw
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3⟩ :: frz v) at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl | hw
  . exact ⟨u,by simp,rfl⟩
  . obtain ⟨w0,h1,h2⟩:=ih hw;exact ⟨w0,by simp [h1],h2⟩
lemma frz_cnt (v:List W) (j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3⟩ j+cnt (frz v) j=_;rw [ih];rfl
lemma frz_rep {v:List W} {S:Finset ℕ} (h:Rep v S):Rep (frz v) S:=by
 refine ⟨?_,?_⟩<;>rw [YE];exact h.1;exact h.2
lemma frz_wok {P:List ℕ} {v:List W} (h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=YY hw
 have h0:=h w0 hw0;exact ⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma frz_good {l:ℕ} {v:List W} (h:∀ w∈v,Good l w.s):∀ w∈frz v,Good l w.s:=by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=YY hw;exact h w0 hw0
lemma frontR {R0 R1:ℕ->ℕ} {m T:ℕ} (hR1:∀ d a b,(R1 a=0\/R1 b=0)->Al R1 d a b) {k t:ℕ} {S:Finset ℕ} (hl:Live R0 m T k t S) (hm:NoShort m T k t (C m ({x | R1 x≠0}∪(S:Set ℕ)))):Live R1 m T k t S\/∃ k0 d a b S1,k=k0+1/\R1 a≠0/\R1 b≠0/\Bi R0 d a b S S1/\Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x | R1 x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):=by
    intro hg;apply hm k t (by omega) (by simp;omega)
    refine hl.steps.widen fun x hx=>?_
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl | hx
    . exact hg
    . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (a^^^m)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NoShort m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
    intro q u hu hq hs
    refine hm (q+1) (u+1) (by omega) (by split_ifs at hq ⊢<;>omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    . exact Or.inr (Or.inl (Or.inl hx))
    . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
      rcases hx with rfl | hx
      . exact Or.inl rfl
      . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
    . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=fun e=>hx (e ▸ hfR)
    have ny:y≠a^^^m:=fun e=>hy (e ▸ hfR)
    have hmV:a^^^m∈V:=by
      have:a^^^m∈insert x (insert y V):=by rw [<- e1];simp
      simp at this;rcases this with h | h | h
      . exact absurd h.symm nx
      . exact absurd h.symm ny
      . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
      ext z;by_cases hz:z=a^^^m
      . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
      . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):=by rw [e1]
        simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
        exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
      ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
        rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x | R1 x≠0} with hQ
  have hb0:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0/\R1 b≠0
  . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
  have hal:Al R1 d0 a b:=hR1 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
    intro hg;apply hm k t (by omega) (by simp)
    refine hl.steps.widen fun x hx=>?_
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl | hx
    . exact hg
    . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NoShort m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
    intro q u hu hq hs
    refine hm (q+1) u hu (by split_ifs at hq ⊢<;>omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    . exact Or.inr (Or.inl (Or.inl hx))
    . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
      rcases hx with rfl | hx
      . exact Or.inl rfl
      . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
    . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . exact Or.inl (.bi hab hal h)
  . set o:=op d0 a b with ho
    have nx:x≠o:=fun e=>hx (e ▸ hfR)
    have ny:y≠o:=fun e=>hy (e ▸ hfR)
    have hmV:o∈V:=by
      have:o∈insert x (insert y V):=by rw [<- e1];simp
      simp at this;rcases this with h | h | h
      . exact absurd h.symm nx
      . exact absurd h.symm ny
      . exact h
    have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o
      . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
      . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
        simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
        exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
    . ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
    . refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
        rw [Finset.insert_comm,<- ho,Finset.insert_erase hmV]
      rw [this];exact hl1
lemma mv_false (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false):node (F (k - 1) t) (Qa t) l m g (k - t - y) v.length z v pairsN=false∧∀ s,t=s+1->nots (fun q z v=>cv (Qa s) l v (tst (Qa s) l (k - s) v (fun y=>bif node (F (k - 2) s) (Qa s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true else prd s (fun s=>nots (fun q' z v=>cv (Qa s) l v (tst (Qa s) l (k - 1 - s) v (fun y=>node (F (k - 3) s) (Qa s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))) m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - s - y) v.length z 0 v v=false:=by
 change (br (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
   (br (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
    node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
    m g (k - 1 - s - y) v.length z (q+1) v v)) true
    (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)) true
   (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN):Bool)=false at h
 simp only [bR,QQ] at h
 cases h1:node (F (k - 1) t) (Qa t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1 ≤ k) (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+t=k/\NK R m T (k'+1) t S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl | ⟨rfl,h1,h2⟩
 . omega
 . have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1 ≤ k) (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+(t+1)=k/\NK R m T (k'+1) (t+1) S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl | ⟨rfl,h1,h2⟩
 . omega
 . have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma hit_u {o:ℕ} {a b:W} (h:hit (flag false l o a) (flag false l o b)=true):uF l o a≠0/\uF l o b≠0:=by
 obtain ⟨⟨s,hs1,x1,x2⟩,_⟩:=Zc h
 have hu:∀ w,∀ i,(Nat.land (sp false l w) o).testBit i=true->AA.testBit i=true:=by
   intro w i hi
   simp only [nl,Nat.testBit_and,Qi,Bool.and_eq_true] at hi
   exact (X.lg i hi.1.1).2
 obtain ⟨i1,_,_,a3⟩:=Qk Ja (hu a.s) hs1 x1
 obtain ⟨i2,_,_,b3⟩:=Qk Ja (hu b.s) hs1 x2
 refine ⟨fun e=>?_,fun e=>?_⟩
 . have e':Nat.land (sp false l a.s) o=0:=e
   rw [e'] at a3;simp at a3
 . have e':Nat.land (sp false l b.s) o=0:=e
   rw [e'] at b3;simp at b3
lemma pen_card {t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool} (hs:RG l v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S'):S'.card+t+pen l (wst (Qa t) l v) v a c ≤ k+1:=by
 have hmin:=hb.min hl hm.2
 obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=Qa t) hl hmin.2 (by
  rcases Nat.eq_zero_or_pos t with h | h
  . exact Or.inr h
  . exact Or.inl (by simp [Qa,h]))
 suffices hx:pen l (wst (Qa t) l v) v a c ≤ x by omega
 have key:∀ {w1 w2:W},w1∈v->w2∈v->w1.s≠w2.s->w1.s≠a.s->w1.s≠c.s->w2.s≠a.s->w2.s≠c.s →
   hit (flag false l (wst (Qa t) l v) w1) (flag false l (wst (Qa t) l v) w2)=true →
   f w1.s≠f w2.s/\f w1.s ≤ x/\f w2.s ≤ x:=by
  intro w1 w2 h1 h2 h12 h1a h1c h2a h2c hh
  have hH:=hit_ht X hs h1 h2 hh
  have m1:=hs.rep.mem.2 ⟨w1,h1,rfl⟩
  have m2:=hs.rep.mem.2 ⟨w2,h2,rfl⟩
  obtain ⟨hab,U,rfl,rfl,hal⟩:=hb
  have hH':=Yd hab (Or.inr rfl) hl m1 m2 (fun e=>absurd e h1a) (fun e=>absurd e h1c) (fun e=>absurd e h2a)
   (fun e=>absurd e h2c) hH
  rw [if_neg (not_or.2 ⟨h1a,h1c⟩),if_neg (not_or.2 ⟨h2a,h2c⟩)] at hH'
  have n1:w1.s∈insert (op d' a.s c.s) U:=Finset.mem_insert_of_mem (by simpa [h1a,h1c] using m1)
  have n2:w2.s∈insert (op d' a.s c.s) U:=Finset.mem_insert_of_mem (by simpa [h2a,h2c] using m2)
  exact ⟨q3 _ n1 _ n2 h12 hH',q2 _ n1,q2 _ n2⟩
 have av:∀ {e:ℕ} {w w':W},e&&&(uF l (wst (Qa t) l v) a|||uF l (wst (Qa t) l v) c)=0 →
   (∀ i,(uF l (wst (Qa t) l v) w).testBit i=true->e.testBit i=true) →
   (hit (flag false l (wst (Qa t) l v) w) (flag false l (wst (Qa t) l v) w')=true ∨
    hit (flag false l (wst (Qa t) l v) w') (flag false l (wst (Qa t) l v) w)=true)->w.s≠a.s/\w.s≠c.s:=by
  intro e w w' h0 h1 hh
  have hne:uF l (wst (Qa t) l v) w≠0:=hh.elim (fun h=>(hit_u X h).1) (fun h=>(hit_u X h).2)
  exact ⟨uF_avoid h0 h1 (fun i hi=>by simp [hi]) hne,uF_avoid h0 h1 (fun i hi=>by simp [hi]) hne⟩
 rw [pen_eq]
 cases ht:avoid (uF l (wst (Qa t) l v) a|||uF l (wst (Qa t) l v) c) (tL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v) with
 | true =>
  rw [cond_true]
  obtain ⟨e,he,h0⟩:=Jp ht
  obtain ⟨w1,w2,w3,hsub,h12,h13,h23,rfl⟩:=tL_mem he
  have hnd:=hs.rep.1.sublist (hsub.map W.s)
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
   List.nodup_nil,and_true,not_false_eq_true] at hnd
  obtain ⟨a1,c1⟩:=av h0 (fun i hi=>by simp [hi]) (Or.inl h12)
  obtain ⟨a2,c2⟩:=av h0 (fun i hi=>by simp [hi]) (Or.inr h12)
  obtain ⟨a3,c3⟩:=av h0 (fun i hi=>by simp [hi]) (Or.inr h13)
  have m1:w1∈v:=hsub.subset (by simp)
  have m2:w2∈v:=hsub.subset (by simp)
  have m3:w3∈v:=hsub.subset (by simp)
  have k12:=key m1 m2 hnd.1.1 a1 c1 a2 c2 h12
  have k13:=key m1 m3 hnd.1.2 a1 c1 a3 c3 h13
  have k23:=key m2 m3 hnd.2 a2 c2 a3 c3 h23
  omega
 | false =>
  rw [cond_false]
  cases he:avoid (uF l (wst (Qa t) l v) a|||uF l (wst (Qa t) l v) c) (eL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v) with
  | false=>exact Nat.zero_le _
  | true =>
   rw [cond_true]
   obtain ⟨e,he',h0⟩:=Jp he
   obtain ⟨w1,w2,hsub,h12,rfl⟩:=eL_mem he'
   have hnd:=hs.rep.1.sublist (hsub.map W.s)
   simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_false_eq_true] at hnd
   obtain ⟨a1,c1⟩:=av h0 (fun i hi=>by simp [hi]) (Or.inl h12)
   obtain ⟨a2,c2⟩:=av h0 (fun i hi=>by simp [hi]) (Or.inr h12)
   have k12:=key (hsub.subset (by simp)) (hsub.subset (by simp)) hnd a1 c1 a2 c2 h12
   omega
lemma Ka {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool} {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length) (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) → h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false) (hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [node_eq] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have main:(∃ e1,S'.card ≤ e1/\pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) ∨
    (∃ e1,S'.card ≤ e1/\pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false):=by
   have hn1:1 ≤ n:=by rw [hn,<- hs.rep.card];exact Finset.card_pos.2 ⟨a.s,hb.sub.1⟩
   exact guard_pick (P:=pair) (fun hh=>pair_congr hh) hn1 hSe
    (fun hle=>by have e0:=he hle;subst hd;have:=pen_card X (k:=k) hs.rg hm hk hb hl;omega)
    (fun hle=>by have e0:=he hle;subst hd;have:=pen_card X (k:=k) hs.rg hm hk hb.symm hl;omega)
    (fun h h1=>hgo h _ h1 a c ha hc rfl rfl rfl) hp
 rcases main with ⟨e1,h1,h⟩ | ⟨e1,h1,h⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=Z9 X hs hm hk hd hn h1 hb hl ha hc h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv],by rw [e,YJ]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=Z9 X hs hm hk hd hn h1 hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv,QD],by rw [e,YJ]⟩) id⟩
lemma nodeKR_bi {R':ℕ->ℕ} {rk p:ℕ} {f:ℕ->ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool} {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool} (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length) (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v))->h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false) (hcod:∀ w∈v,w.r=R' w.s) (hp_le:p ≤ rkOf rk d' (R' x) (R' y)) (hp:nodeKR rk p f d l m g e n z v go=false):∃ z' r,f (rkOf rk d' (R' x) (R' y)) z' r=false/\StOk P T l k z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [nodeKR_eq] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hn1:1 ≤ n:=by rw [hn,<- hs.rep.card];exact Finset.card_pos.2 ⟨a.s,hb.sub.1⟩
 have main:=KF (P:=pairKR rk p) (a:=a) (c:=c) (fun hh=>Kf hh) hn1 hSe
   (fun hle=>by have e0:=he hle;subst hd;have:=pen_card X (k:=k) hs.rg hm hk hb hl;omega)
   (fun hle=>by have e0:=he hle;subst hd;have:=pen_card X (k:=k) hs.rg hm hk hb.symm hl;omega)
   (fun H h1=>hgo _ _ h1 a c ha hc rfl rfl rfl) hp
 have hr_eq:rkOf rk d' a.r c.r=rkOf rk d' (R' a.s) (R' c.s):=by rw [hcod a ha,hcod c hc]
 rcases main with ⟨e1,h1,h⟩ | ⟨e1,h1,h⟩
 . have hg:=QX h (by rw [hr_eq];exact hp_le)
   rw [hr_eq] at hg
   obtain ⟨z',r,h1,h2,h3⟩:=J1 X hs hm hk hd hn h1 hb hl ha hc hg
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv],by rw [e,YJ]⟩) id⟩
 . have hg:=QX h (by rw [Jm,hr_eq];exact hp_le)
   rw [Jm,hr_eq] at hg
   obtain ⟨z',r,h1,h2,h3⟩:=J1 X hs hm hk hd hn h1 hb.symm hl hc ha hg
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv,QD],by rw [e,YJ]⟩) id⟩
lemma KK (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool} (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k z v S->Cod R v->∀ k' ≤ k,¬ Min R m T k' t S) {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:Cod R v) (hlen:2 ≤ v.length) (h:mv F l m g k t z v y=false):∀ k' ≤ k,Min R m T k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mv_false F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB:∀ {v r:List W} {o:ℕ},Cod R v->(∀ w∈r,(w.s=o/\w.r=0)\/w∈v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with ⟨_,h⟩ | h
   . exact Or.inl h
   . exact hv w h
 have codU:∀ {v r:List W} {a:W},Cod R v->(∀ w∈r,w=notW m a\/w∈v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with h | h
   . exact Or.inl (by rw [h];rfl)
   . exact hv w h
 rcases Z7 k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩ | ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . obtain ⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=Ka X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) (JV hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
    subst hxs
    refine Kh hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
    . intro e
      have:a.s=c.s:=congrArg L_meta_89179.X.s e
      exact hb.1 (by rw [<- hax,<- hcy,this])
    . by_contra hc'
      push Not at hc'
      obtain ⟨_,U,_,_,hal⟩:=hb
      have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1
      have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2
      have g1:a.r≠0:=hc'.1
      have g2:c.r≠0:=hc'.2
      rw [<- hax,<- hcy] at hal
      exact hR _ _ _ (by rw [<- h1];exact g1) (by rw [<- h2];exact g2) hal) hA
   exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 . obtain ⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1
   have h2:=hN t0 rfl
   obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=QF X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
   have hm1:=hu.min hl1 hm.2
   have hf1:=cv_ok X hst1.rg hl1 hf1
   obtain ⟨y1,hF1,hy1⟩:=tst_sound X (k:=k+1) hst1.rg hm1 (by omega)
   have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw [Bool.cond_eq_ite] at hf1
   split_ifs at hf1 with hf2
   rw [Bool.not_eq_true] at hf2
   obtain ⟨z',r,hf,hst,hmem⟩:=Ka X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) (JV hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
    subst hxs
    exact Or.inl (Jw hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw [<- hcy,<- e];rfl)))) hf2
   exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
 . obtain ⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1
   have h2:=hN (t0+1) rfl
   obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=QF X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
   have hm1:=hu.min hl2 hm.2
   have hf1:=cv_ok X hst1.rg hl2 hf1
   obtain ⟨y1,hF1,hy1⟩:=tst_sound X (k:=k+2) hst1.rg hm1 (by omega)
   have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw [Bool.cond_eq_ite] at hf1
   split_ifs at hf1 with hf2
   obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
   obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=QF X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
   have hm2:=hu'.min hl1 hm1.2
   have hf3:=cv_ok X hst2.rg hl1 hf3
   obtain ⟨y2,hF3,hy2⟩:=tst_sound X (k:=k+1) hst2.rg hm2 (by omega)
   have hf3:=(hF3 _).symm.trans hf3
   beta_reduce at hf3
   obtain ⟨z',r,hf,hst,hmem⟩:=Ka X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) (JV hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
    subst hxs
    exact Or.inl (Zi hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem Xh (hR:RR R):∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k z v S->Cod R v → ∀ k' ≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hm
  change (br (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,QQ] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2 ≤ v.length:=by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tst_sound X (k:=k) hs.rg hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact KK X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t:ℕ} {S:Finset ℕ} {Q:Set ℕ} (hl:Live R m T k t S) (hQ:(S:Set ℕ)⊆Q):Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
inductive LiveGe (R:ℕ->ℕ) (rk p m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:LiveGe R rk p m T 0 0 {T}
 | un {k t a U}:LiveGe R rk p m T k t (insert (a^^^m) U)->LiveGe R rk p m T (k+1) (t+1) (insert a U)
 | bi {k t d a b U}:a≠b->(R a≠0->R b≠0->p ≤ rkOf rk d (R a) (R b))->LiveGe R rk p m T k t (insert (op d a b) U)->LiveGe R rk p m T (k+1) t (insert a (insert b U))
lemma LiveGe.toLive {R:ℕ->ℕ} {rk p m T k t:ℕ} {S:Finset ℕ} (h:LiveGe R rk p m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (al0 _ _ _) ih
lemma Live.toGe0 (R:ℕ->ℕ) (rk:ℕ) {m T k t:ℕ} {S:Finset ℕ} (h:Live Z0 m T k t S):LiveGe R rk 0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (fun _ _=>Nat.zero_le _) ih
lemma LiveGe.mono {R:ℕ->ℕ} {rk p q m T k t:ℕ} {S:Finset ℕ} (hpq:p ≤ q) (h:LiveGe R rk q m T k t S):LiveGe R rk p m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hle _ ih=>exact .bi hab (fun ha hb=>le_trans hpq (hle ha hb)) ih
lemma Live.toGe {R:ℕ->ℕ} (hR:RR R) (rk:ℕ) {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (q:ℕ):LiveGe R rk q m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d a b _ hab hal _ ih=>exact .bi hab (fun ha hb=>absurd hal (hR d a b ha hb)) ih
lemma Z8 {R:ℕ->ℕ} {rk m T:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {p k t:ℕ} {S:Finset ℕ} (hl:LiveGe R rk p m T k t S) (hm:NoShort m T k t (C m ({x | R x≠0}∪(S:Set ℕ)))):Live R m T k t S\/∃ (k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k=k0+1/\R a≠0/\R b≠0/\p ≤ rkOf rk d (R a) (R b)/\Bi Z0 d a b S S1/\LiveGe R rk (rkOf rk d (R a) (R b)) m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x | R x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):=by
    intro hg;apply hm k t (by omega) (by simp;omega)
    refine hl.toLive.steps.widen fun x hx=>?_
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl | hx
    . exact hg
    . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (a^^^m)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NoShort m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
    intro q u hu hq hs
    refine hm (q+1) (u+1) (by omega) (by split_ifs at hq ⊢<;>omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    . exact Or.inr (Or.inl (Or.inl hx))
    . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
      rcases hx with rfl | hx
      . exact Or.inl rfl
      . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
    . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hpxy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=fun e=>hx (e ▸ hfR)
    have ny:y≠a^^^m:=fun e=>hy (e ▸ hfR)
    have hmV:a^^^m∈V:=by
      have:a^^^m∈insert x (insert y V):=by rw [<- e1];simp
      simp at this;rcases this with h | h | h
      . exact absurd h.symm nx
      . exact absurd h.symm ny
      . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
      ext z;by_cases hz:z=a^^^m
      . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
      . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):=by rw [e1]
        simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hpxy,
      ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
        rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hge_ab hl ih =>
  set Q:Set ℕ:={x | R x≠0} with hQ
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
    intro hg;apply hm k t (by omega) (by simp)
    refine hl.toLive.steps.widen fun x hx=>?_
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl | hx
    . exact hg
    . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NoShort m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
    intro q u hu hq hs
    refine hm (q+1) u hu (by split_ifs at hq ⊢<;>omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    . exact Or.inr (Or.inl (Or.inl hx))
    . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
      rcases hx with rfl | hx
      . exact Or.inl rfl
      . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
    . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hpxy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . by_cases hW:R a≠0/\R b≠0
    . exact Or.inr ⟨k,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hge_ab hW.1 hW.2,⟨hab,U,rfl,rfl,al0 _ _ _⟩,h.toGe hR rk (rkOf rk d0 (R a) (R b))⟩
    . have hal:Al R d0 a b:=hR2 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
      exact Or.inl (.bi hab hal h)
  . by_cases hW:R a≠0/\R b≠0/\rkOf rk d0 (R a) (R b) ≤ rkOf rk d (R x) (R y)
    . refine Or.inr ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2.1,hge_ab hW.1 hW.2.1,⟨hab,U,rfl,rfl,al0 _ _ _⟩,?_⟩
      rw [e1];exact .bi (d:=d) hxy (fun _ _=>hW.2.2) (hl1.mono hW.2.2)
    . set o:=op d0 a b with ho
      have nx:x≠o:=fun e=>hx (e ▸ hfR)
      have ny:y≠o:=fun e=>hy (e ▸ hfR)
      have hmV:o∈V:=by
        have:o∈insert x (insert y V):=by rw [<- e1];simp
        simp at this;rcases this with h | h | h
        . exact absurd h.symm nx
        . exact absurd h.symm ny
        . exact h
      have eU:U=insert x (insert y (V.erase o)):=by
        ext z;by_cases hz:z=o
        . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
        . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
          simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
      have hle_ab:R a≠0->R b≠0->rkOf rk d (R x) (R y) ≤ rkOf rk d0 (R a) (R b):=fun ha hb=>by by_contra hlt;exact hW ⟨ha,hb,by omega⟩
      refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hpxy,
        ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      . rw [eU];ext z;simp only [Finset.mem_insert];constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
      . ext z;simp only [Finset.mem_insert];constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
      . refine .bi (d:=d0) hab hle_ab ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
          rw [Finset.insert_comm,<- ho,Finset.insert_erase hmV]
        rw [this];exact hl1
lemma Min.Z {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel fun d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨fun d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel fun d a b _=>al0 d a b) (hl.rel fun d a b _=>al0 d a b),
  fun a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _=>al0 d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QS {rk:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->ℕ->List W->Bool} (hF:∀ (p k t z:ℕ) (v:List W) (S:Finset ℕ),f p k t z v=false->StOk P T l k z v S->(∀ w∈v,w.r=R w.s)->∀ k' ≤ k,LiveGe R rk p m T k' t S->NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))->False) {p k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:∀ w∈v,w.r=R w.s) (hlen:2 ≤ v.length) {k':ℕ} (hk:k' ≤ k) (hl:LiveGe R rk p m T k' t S) (hmW:NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S)) (h2:mv (look l m g K) l m g k t z v y=false) (h1:∀ a∈v,∀ c∈v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool,nodeKR rk p (fun p'=>f p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v go=false/\∀ h,go h (v.map (mkx (Qa t) l (wst (Qa t) l v)))=false->h (mkx (Qa t) l (wst (Qa t) l v) a) (mkx (Qa t) l (wst (Qa t) l v) c)=false\/h (mkx (Qa t) l (wst (Qa t) l v) c) (mkx (Qa t) l (wst (Qa t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl.toLive,hmW.mono (Qw Set.subset_union_right)⟩
 have hcard:=hs.rep.card
 rcases Z8 hR hR2 hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hpab,hb,hl1⟩
 . exact KK X hR (Xh X hR K) hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun ⟨q1,q2,q3⟩=>⟨q1,q2,NK.toR q3⟩)
 . obtain ⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1
   obtain ⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
   obtain ⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa];exact ha) (by rw [hcod wb hwb];exact hb')
   obtain ⟨z',r,hf,hst,hmem⟩:=nodeKR_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toLive hy) (JV hy) hb hl1.toLive (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw [hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hcod hpab hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 t le_rfl (by simp) (hl1.toLive.steps.widen fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
     rcases hx' with rfl | hx'
     . exact Or.inl (Or.inl hne)
     . exact Or.inl (Or.inr hx')
   refine hF (rkOf rk d (R wa.s) (R wb.s)) _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   . intro w hw;rcases hmem w hw with ⟨e1,e2⟩ | h;rw [e1,e2,hfr];exact hcod w h
   . intro q u hu hq hs'
     refine hmW (q+1) u hu (by split_ifs at hq ⊢<;>omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx | hx) | hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma QJ {a b:Bool} (h:(br b true a:Bool)=false):a=false/\b=false:=by
 clear X;cases a<;>simp_all
theorem Q6 {rk:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel p k t z:ℕ) (v:List W) (S:Finset ℕ),look1 rk l m g K fuel p k t z v=false->StOk P T l k z v S->(∀ w∈v,w.r=R w.s)->∀ k' ≤ k,LiveGe R rk p m T k' t S->NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel;induction fuel with
 | zero=>intro p k t z v S h;simp [look1] at h
 | succ fuel ih =>
  intro p k t z v S h hs hcod k' hk hl hmW
  change (br (tst (pos t) l (k+1 - t) v (fun y=>br (mv (look l m g K) l m g k t z v y) true
    (nodeKR rk p (fun p'=>look1 rk l m g K fuel p' (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,QQ] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toLive,hmW.mono (Qw Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tst_sound X (k:=k) hs.rg hmin hk
   have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain ⟨hy1,hy2⟩:=QJ X hy
   refine QS X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
   exact Zx hp (QL (List.mem_map_of_mem ha) har) (QL (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_89179.X.s e))
end sound
def rawP : List ℕ:=[0xfffc00e00000fffc380003bffc701504040da1411402a82ac104904da013402982bb05400000000000000001b786de0dbc95bc7b7822e5af126ef8392db396f870000c2dffe340003ffbffc50007ffa1ffc3ffbffb000aaaaaaaaaaaaaaaa,0x7ffe000000000e000000fffd807ff800007446208c414004588830934110e10a2442888a08c91190000000000000000258c9633ac60ac60d8d4e22d1a4574d8216588b1d7400618c00085ffd8003ffd17ff0002c0018003ffb7ffcccccccccccccccc,0x1fff00003ffe0000600fff8600000300003ffd00a90120922a0a25154944942a12a088ac515495122a600000000000000004235c8d511a2d1a92346449668688748b48e9246d15ff01a0000b0001bff800140000002dffdbff80037fff0f0f0f0f0f0f0f0,0x7ffc00000003ffefffd000fffb00000037ffb8000013a4c011a4b53a8265265144f24f301389a7727604e8000000000000000074d9136626c2e6cdcd9080a7b309399135373a9b021ff6c00000b5ffc000000157ff7ff80001bffbff8000ff00ff00ff00ff00,0x7ffdfff7ffe80000000000fffb6fffdb80000000001cc69ade3801c303863861573c73c2dcf03983980730000000000000000078e1e387c70b070e0e0008c7c36e3e1b8638231c001ff6dadffe00000000000157ff7ffadffc0000000000ffff0000ffff0000,0x7ffdfff7ffebffefffd6ee000000000000000000001f06da9fc0b5fc1bf83f8007c07c001f003e03e007c000000000000000007f01fc07f80bf80ff016eef8000fc00207c003e0041ff6dadffeb5ffdbffbffc0000000000000000000000ffffffff00000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ × ℕ)):List ℕ:=rawP ++ E.map xw
def six:List (ℕ × ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2 ^ 64 - 1
def FULL:ℕ:=2 ^ NN - 1
def TG : ℕ:=0x7ffdfff7ffebffefffd6eefffb6fffdbb7ffbbffd75ff6dadffeb5ffdbffbffd57ff7ffadffdbffbffb7fffeeaece8eee0e8c0
def kmGroup0 : Array Nat:=#[0x0,0x1b786de0dbc95bcfffc22e5af12fffc392db3bffc70150c2dffe341143ffbffc50497ffa1ffc3ffbffb054aaaaaaaaaaaaaaaa,0x258c9637ffe0ac60d8d4e22d1a4fffd827ff88b1d7446618c41485ffd8833ffd17ff10a2c42988a3ffb7ffcccccccccccccccc,0xffffffffffffffffffff1ffffffffffffeba7ffff8bffffffffffffb77fffeebffffffffffff7ffffb6ff6ffff3333ffff3333,0x4235fff511a3ffe9234644fff8688748b48e93ffd15ff01a0922b0a25bff944942a12a0adffdbff95137fff0f0f0f0f0f0f0f0,0x0,0x0,0xffffffffffffffffffff5ffffffffffffebefffff9fffffffffffffb7ffffeebfffffffffffffffffb7ffffffff3f3fffff3f3,0x7ffd136626c3ffefffd080fffb09399137ffba9b021ff6c011a4b5ffc265265157ff7ff81389bffbff84e8ff00ff00ff00ff00,0x0,0x7ffd9777ffe3ffefffd4e2fffb4fffd937ffbabbd75ff6d8d5b4b5ffdae73ffd57ff7ffad7a9bffbffb7ffffccffccffccffcc,0x0,0x0,0x0,0x87fe1ff83ff7ffffffffffffffffffffffffffffffe3f96561ffffffffffffffffffffffffffffffffffff0000ffffffffffff,0x9ffe7ff8ffffffffffffffffffffffffffffffffffe3f9e7ffffffffffffffffffffffffffffffffffffffaaaaffffffffffff,0x7ffdfff7ffeb070e0e0008fffb6fffdb8638231c001ff6dadffe01c30386386157ff7ffadffc3983980730ffff0000ffff0000,0x0,0x0,0x0,0x7ffdfff7ffebffef2f464cfffb6fffdbb6beb3ffd15ff6dadffeb1e35bffbc6957ff7ffadffdbffbd937fffffff0f0fffff0f0,0x0,0x0,0x0,0x7ffdfff7ffebffefffd088fffb6fffdbb7ffbb9f021ff6dadffeb5ffc3e73e7157ff7ffadffdbffbff87f8ffffff00ffffff00,0x0,0x0,0x1b006c00d809580fffc22e580006c00202c00160040100c2dffe341003ffbffc0040040001000200200040aaaaaaaa00000000,0x0,0x0,0x0,0x0,0x7ffdfff7ffebffefffd6eef8000fc00207c003e0041ff6dadffeb5ffdbffbffc07c07c001f003e03e007c0ffffffff00000000,0x0,0x7ffdfff7ffebffefffd6eefd1a4fffda27ff8bf1d75ff6dadffeb5ffdbffbffd17ff7ca2df29bea3ffb7ffffffffffcccccccc,0x0,0x7ffdfff7ffebffefffd6eefff86fc74ab7ce93ffd55ff6dadffeb5ffdbffbffd47e17e0adffdbffbf137fffffffffff0f0f0f0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def kmGroup1 : Array Nat:=#[0x0,0x0,0x0,0x7ffdfff7ffebffefffd6eefffb6fffdb87f823fc041ff6dadffeb5ffdbffbffd57ff7ffadffc3f83f807f0ffffffffffff0000,0x401100440083ffe9010000fff808010034061202001ff0000120b0220044044140a00a000281bff85000a0f000f000f000f000,0x0,0x0,0x0,0x20808207ffe0040008000005024fffd80020001000044618c41000410082082117ff1082c4200880880110cccc0000cccc0000,0x4801100208020004440040840044820048000d1400018000080001800000100000002c00180000037ffc0c0c0c0c0c0c0c0,0x0,0x0,0x0,0x0,0x871e1c7838f7ffffffffff383c91c1e47fffffffffe3396521c7fffffffffffea8c38c3d230fffffffffff0000ffff0000ffff,0x9f7e7df8fbffffffffffff7afdbfffe7ffffffffffe379e7fffffffffffffffef8cbffff3fffffffffffffaaaaffffaaaaffff,0xa79e9e7ffff7ffffffffff3d3edffffc7fffffffffe77f7de5d7ffffffffffffbfff9cbfe72fffffffffffccccffffccccffff,0x0,0x0,0x0,0x0,0x8bfffffffffd1ff23fefffffffffffffffffffffffecfb3fffff4ac7ffffffffffffffffffffffffffffff00ff00ffffffffff,0x0,0xaffffffffffdbff2ffffffffffffffffffffffffffecff3fffffcfffffffffffffffffffffffffffffffffccffccffffffffff,0x0,0x0,0x0,0x0,0x10804208840084090802208100fffc00041082187004000c010040100023ffc1008008200200083ffb0108888888888888888,0x0,0xfffffffffffffff8487ff1fffff9107c7fffc69078ffffbfbf25ebffffd57d53effffb25fecbfd67d44fff5555555555555555,0x0,0xfffffffffffffff8d8fff3fffffffffc7fffceb1ffffffbfff35efffffd77ffffffffba7feebfde7ffffffdddddddddddddddd,0x0,0x0,0x0,0x0,0x0,0xfffffffffffffffffffff1fffff939fd7ffffe9b7affffffbfa5fffffff57f53fffffffdffcbffffffcfffff55ff55ff55ff55,0x0,0xfffffffffffffffffffff3fffffffffd7ffffebbffffffffffb5fffffff77fffffffffffffebffffffffffffddffddffddffdd,0x0,0x0,0x0,0x0]
def kmGroup2 : Array Nat:=#[0x0,0xfffffffffffffffe4e7ff9ffffffffffffffe79c78ffffffffffebffffd77d73fffffffffffffde7dc4fffffff5555ffff5555,0x0,0x0,0x0,0x18606180c309030606000842c12fffc38218210c000040c2dffe00010002002050087ffa1ffc0080080010aaaa0000aaaa0000,0x0,0x0,0x0,0xfffffffffffffffffffff9ffffffffffffffff9f7afffffffffffffffff77f73ffffffffffffffffffcfffffffff55ffffff55,0x0,0x7ffdfff7ffeb000e000008c0000e000206000300001ff6dadffe01c003803800070070001c003803800700ffff000000000000,0x0,0x0,0x0,0x0,0x25009407ffe0a800d014e22800054000014000a004040618c40085ffd8803ffc0100100004000800800100cccccccc00000000,0xffffffffffffffffffffffffffffd07e7fffc7f07cffffffffffffffffffffffefffff25ffcbff67f44fffffffffff55555555,0x0,0xfffffffffffffffffffffffffffffffe7fffcff1ffffffffffffffffffffffffffffffa7ffebffe7ffffffffffffffdddddddd,0x0,0x8b27fffffffd1932326fff584cffffffcac8c7ffffec5b3fffff4ac57ffffffebb0db0cffffe588d89ffff00ff00ff00ff00ff,0x9b7ffffffffd5bffffefff5afdffffffdadbffffffed5bffffff7ed57ffffffefb4dfffffffe7fffffffffaaffaaffaaffaaff,0xafaffffffffdbd72faffff7d5effffffefffcfffffec7f3fffffcfffffffffffbfffb0efffffd8afffffffccffccffccffccff,0x0,0xcb37fffffffffffb336ffffffcfffffffeced7fffffffb3ffffffae77ffffffffbadbacffffffffdd9fffff0fff0fff0fff0ff,0x0,0x0,0x80fe03f807f407f00fe911ffffffffffffffffffffe0f925603f4a03e407c07fffffffffffffffffffffff00000000ffffffff,0x9bfe6ff8dffd5fffffeb3fffffffffffffffffffffe1f9e7ffff7e13e7ffffffffffffffffffffffffffffaaaaaaaaffffffff,0xa5fe97fffff4aff0dffdf3ffffffffffffffffffffe4ff3de43fcffffc87ffffffffffffffffffffffffffccccccccffffffff,0x0,0x0,0xffffffffffffffffffffffffffffffffffffe7fc7cffffffffffffffffffffffffffffffffffffe7fc4fffffffffffffff5555,0x0,0x0,0xffff13fe27f7fffffff991ffffffffffffffffffffffffe571bfffffe667e67fffffffffffffffffffffffff00ff00ffffffff,0xffffffffffff1f3e3e6fffffffffffffcef8e7ffffffffffffff4bc77ffffffffffffffffffe798f99ffffffff00ffffff00ff,0x0,0x1058016002c042cfffc00002b10029811013380b020100c0008034100020020050407ff801003ffbff8040aa00aa00aa00aa00,0x0,0x0,0x0,0x0,0xffffffffffff07fe0fe919ffffffffffffffffffffffffffffff4bc3e787f87fffffffffffffffffffffffffff0000ffffffff]
def kmGroup3 : Array Nat:=#[0x0,0x0,0xfffe372ffffd2e5ffff9ff69979fffffcffffdb92ff56fedffff5fffeeab7ffebfffffff753aeab7ffdd590f0f0f0f0f0f0f0f,0x0,0xfffeb73ffffdae7ffffdff6d9fdfffffeffffdb9fff56ffdffffdffffeab7fffbffffffff53beab7ffffffcfcfcfcfcfcfcfcf,0x0,0x0,0xfffffffffffffffffff999ffffffffffffffffffffffffffffffffffe7e7fe7fffffffffffffffffffffffffffff00ffffffff,0xfffffffffffffffffffffff84cffffffcfc8c7fffffffffffffffffffffffffebfcdfccffffe7e8fe9ffffffffffff00ff00ff,0x0,0x0,0x23048c0118051812302041260208700908a13ffc10010020002300043ff80084001000a1ffc3ff8013004a0a0a0a0a0a0a0a0,0xfffffffffffffffffffffffffcffffffffced7ffffffffffffffffffffffffffffedfecffffffffff9fffffffffffff0fff0ff,0x0,0x0,0xfffffffc539fffffffff1ffffffa8b27fe9a7ffff8bffdf73fffffba77fff6cbeef1fffdbfff7fff736ee63333333333333333,0x0,0x0,0x0,0xfffffffd53bfffffffff5ffffffa8f6ffe9efffff9fffdff3fffffba7ffff6cbeef1ffffffffffff737ffff3f3f3f3f3f3f3f3,0x0,0x5fff7ffe800200046e0000860005800008000504c021a8e0000c41990190003043000cc4018018007ff0055005500550055,0x0,0x0,0xffffffffffffffffffffffffffffffffcff8e7fffffffffffffffffffffffffffffffffffffe7f8ff9ffffffffffffffff00ff,0x0,0x0,0x0]
def kmAll : Array (Array Nat):=#[kmGroup0,kmGroup1,kmGroup2,kmGroup3]
def kz (Z : Nat) : Nat:=let h:=(Z % 64 + 75*(Z / 64)) % 163; (kmAll[h/45]?.getD #[])[h%45]?.getD 0
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG:AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt:TG < 2 ^ NN:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt:AA < 2 ^ NN:=by decide +kernel
lemma Jz (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i/\AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by
   simp only [lz,nl,Nat.testBit_and,Bool.and_eq_true] at h;exact h.1
 have hT:TG.testBit i=true:=by
   have:=congrArg (fun x=>x.testBit i) AA_TG
   simp [hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp [mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by
   simp only [mz,no,Nat.testBit_or,Nat.shiftLeft_eq,Bool.or_eq_true]
   right
   change (lz Z <<< NN).testBit (NN+i)=true
   rw [Nat.testBit_shiftLeft];simp [h]
 refine ⟨⟨m1,m2,?_,?_⟩,hA⟩
 . simp only [tz,nl,Nat.testBit_and,hT,m1];rfl
 . simp only [tz,nl,Nat.testBit_and]
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o:ℕ) (s:ℕ × ℕ):Bool :=
 Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good:rawG.all (fun w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:=by decide +kernel
lemma Yk {w o:ℕ} {s:ℕ × ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2):w.testBit (o+i)=w.testBit (o+j):=by
 have key:∀ i,s.1 < i->i < s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by
   intro i h1 h2
   rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i - s.1 - 1)=o+i by omega]
   simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
 rw [key i h1 h2,key j h3 h4]
 simp only [segGood,Bool.or_eq_true,Nat.beq_eq] at h
 rcases h with h | h<;>rw [h]
 . simp
 . rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega,show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma JS {w:ℕ} (hw:w∈rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):=by
 have h:=List.all_eq_true.1 raw_good w hw
 simp only [Bool.and_eq_true,List.all_eq_true] at h
 refine ⟨fun i j hij h1 h2=>?_,fun i j hij h1 h2=>?_⟩<;>obtain ⟨s,hs,a1,a2,a3,a4⟩:=hij
 . have:=Yk (h.1 s hs) a1 a2 a3 a4
   simp only [Nat.zero_add] at this
   rw [Nat.testBit_and,Nat.testBit_and,this,(Jz Z i h1).1.1,(Jz Z j h2).1.1]
 . have:=Yk (h.2 s hs) a1 a2 a3 a4
   rw [Nat.testBit_and,Nat.testBit_and,this,(Jz Z i h1).1.2.1,(Jz Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2 ^ 5 * pL L+d:=by
 change (pL L <<< 5)+d=_;rw [Nat.shiftLeft_eq];ring
lemma KP (L:List ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil=>simp [pL,pk]
 | cons d L ih =>
  rw [pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  rw [show 5 * (j+1)=5 * j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀ d∈L,d ≤ 1):∀ i,(pL L).testBit i=true↔(i % 5=0/\i / 5 < L.length/\L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp [pL]
 | cons d L ih =>
  intro i
  have hd:=h d (by simp)
  have ih:=ih fun x hx=>h x (by simp [hx])
  rw [pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with hi
  . have:i / 5=0:=by omega
    rw [this]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    . interval_cases d<;>simp
    . constructor
      . intro hb
        have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
        rw [this] at hb;simp at hb
      . intro hb;omega
  . rw [ih,show i / 5=(i - 5) / 5+1 by omega]
    simp only [List.length_cons,List.getD_cons_succ]
    constructor
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀ d∈L,d ≤ 1):isPk L.length (pL L):=fun i hi=>by
 have:=(pL_bit h i).1 hi;exact ⟨this.1,this.2.1⟩
def ZB (b:Bool):ℕ:=bif b then 1 else 0
def findTag (m s:ℕ):ℕ->List ℕ->ℕ
 | _,[]=>0
 | i,w :: t=>bif Nat.beq (Nat.land w m) s then Nat.lor (Nat.shiftLeft 4 i) 3 else findTag m s (i+1) t
def Qr:ℕ:=0x1d000000001c0001a05e60000000001b0001905a40000180562005200780000000000000000000000e000000000d0000b02080000000000c0000a01c6000009018400142000000
def mkW (P:List ℕ) (s r:ℕ):W:=⟨s,pL (P.map fun n=>ZB (Nat.beq (Nat.land s n) 0)),pL (P.map fun n=>ZB (Nat.beq (Nat.land s n) n)),
 Nat.lor (pL (P.map fun n=>ZB (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n=>ZB (Nat.beq (Nat.land s n) n))),r⟩
lemma Y8 (P:List ℕ) (s r:ℕ):WOk P (mkW P s r):=by
 have h01:∀ f:ℕ->Bool,∀ d∈P.map (fun n=>ZB (f n)),d ≤ 1:=by
  intro f d hd;simp only [List.mem_map] at hd
  obtain ⟨n,_,rfl⟩:=hd;cases f n<;>simp [ZB]
 have bt:∀ f:ℕ->Bool,∀ j < P.length,(pL (P.map fun n=>ZB (f n))).testBit (5 * j)=true->f (P.getD j 0)=true:=by
  intro f j hj h
  have h:=((pL_bit (h01 f) _).1 h).2.2
  rw [show 5 * j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢
  cases hf:f P[j]<;>simp [ZB,hf] at h ⊢
 refine ⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 . have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) 0);rwa [List.length_map] at this
 . have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) n);rwa [List.length_map] at this
 . exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) 0) j hj h)
 . exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o:W) (v:List W):List W:=List.rec (motive:=fun _=>List W) [o]
 (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avlAux (P:List ℕ) (m:ℕ) (tag:ℕ->ℕ) (L:List ℕ):List W:=List.rec (motive:=fun _=>List W) []
 (fun w _ ih=>Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land w m) (tag (Nat.land w m))) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def avl (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=avlAux P m (fun s=>findTag m s 0 L) L
def frc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [])
 (fun w _ ih h=>stR w.s fun s=>stR w.a fun a=>stR w.b fun b=>stR w.c fun c=>ih fun r=>h (⟨s,a,b,c,w.r⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ->(List W->Bool)->Bool:=List.rec (motive:=fun _=>ℕ->(List W->Bool)->Bool) (fun _ h=>h [])
 (fun w t ih c h=>br (br false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
  (st (Nat.lor c (sp d l w.s)) fun c=>ih c fun r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=37
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H:ℕ) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a r ih=>br ih true
  (scan (fun x=>br false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 br (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  br (br false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (nodeKR Qr 0 (fun p'=>look1 Qr l m g K K p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=br
 (List.rec (motive:=fun _=>Bool) false (fun w _ ih=>br ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def Jf (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 br false (br false
  (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma Jc (v:List W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change stR w.s (fun s=>stR w.a fun a=>stR w.b fun b=>stR w.c fun c=>frc v fun r=>h (⟨s,a,b,c,w.r⟩ :: r))=_
  simp only [Qt];rw [ih]
lemma QT {d:Bool} {l:ℕ} {v:List W}:∀ {c:ℕ} {h:List W->Bool},(∀ i,c.testBit i=true->l.testBit i=true)->anySub d l v c h=false → ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true\/(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil=>intro c h _ hh r hr _;rw [List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change (br (br false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) fun c=>anySub d l v c fun r=>h (w :: r)):Bool)=false at hh
  rw [bR,bR,Qs] at hh
  cases h1:anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)) with
  | true=>rw [h1] at hh;simp at hh
  | false =>
   rw [h1,Bool.cond_false] at hh
   have hc2:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by
    intro i hi
    obtain ⟨w',_,hw'⟩:=(Qu _ _ _ _).1 hi
    rw [Qi,Bool.and_eq_true] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
      rw [Nat.beq_eq]
      apply Nat.eq_of_testBit_eq;intro i
      rw [no,Nat.testBit_or]
      cases hli:l.testBit i with
      | false =>
        by_contra hc
        rw [Bool.not_eq_false,Bool.or_eq_true] at hc
        rcases hc with h | h
        . rw [hcl i h] at hli;simp at hli
        . rw [hc2 i h] at hli;simp at hli
      | true =>
        rcases hcov i hli with h | h
        . rw [h];rfl
        . obtain ⟨w',hw',h2⟩:=(Qu _ _ _ _).1 h
          rw [(Qu d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw [this,Bool.cond_true] at hh
    exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with h | h
      . exact hcl i h
      . rw [Qi,Bool.and_eq_true] at h;exact h.1
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true]
      rcases hcov i hi with h | h
      . exact Or.inl (Or.inl h)
      . change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
        rw [no,Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h | h
        . exact Or.inl (Or.inr h)
        . exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:=by
 change Bool.rec (motive:=fun _=>List W) (w :: addS o t) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (fun a b=>b.s < a.s)
lemma addS_spec {o:W} {v:List W} (hv:Srt v):Srt (addS o v)/\(∀ w∈addS o v,w=o\/w∈v)∧(∃ w∈addS o v,w.s=o.s)/\∀ w∈v,w∈addS o v:=by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [addS],⟨o,by simp [addS],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [addS_cons]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have hle:=Nat.le_of_ble_eq_true h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact ⟨hv,fun w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
   | false =>
     have hne:o.s≠x.s:=fun e=>by rw [e,Nat.beq_refl] at h2;simp at h2
     refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
     simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     . omega
     . have:=hp.1 w hw;omega
  | false =>
   have hlt:o.s < x.s:=by
     by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
   . rcases i2 w hw with rfl | h
     . exact hlt
     . exact hp.1 w h
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     . simp
     . rcases i2 w hw with h | h<;>simp [h]
   . obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     . simp
     . exact Or.inr (i4 w hw)
lemma Kr (P:List ℕ) (m:ℕ) (tag:ℕ->ℕ) (L:List ℕ):Srt (avlAux P m tag L)/\(∀ w∈avlAux P m tag L,∃ x∈L,w=mkW P (x&&&m) (tag (x&&&m)))/\∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈avlAux P m tag L,w.s=x&&&m:=by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [avlAux],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:avlAux P m tag (y :: L)=bif Nat.beq (Nat.land y m) 0 then avlAux P m tag L else bif Nat.beq (Nat.land y m) m then avlAux P m tag L else addS (mkW P (Nat.land y m) (tag (Nat.land y m))) (avlAux P m tag L):=by
   change Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land y m) (tag (Nat.land y m))) (avlAux P m tag L)) (avlAux P m tag L) (Nat.beq (Nat.land y m) m)) (avlAux P m tag L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have old:∀ w∈avlAux P m tag L,∃ x∈y :: L,w=mkW P (x&&&m) (tag (x&&&m)):=fun w hw=>by
   obtain ⟨x,hx,e⟩:=i2 w hw;exact ⟨x,by simp [hx],e⟩
  rw [e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine ⟨i1,old,fun x hx h2 h3=>?_⟩
   simp only [List.mem_cons] at hx;rcases hx with rfl | hx
   . exact absurd (Nat.eq_of_beq_eq_true h1) h2
   . exact i3 x hx h2 h3
  | false =>
   cases h1':Nat.beq (Nat.land y m) m with
   | true =>
    refine ⟨i1,old,fun x hx h2 h3=>?_⟩
    simp only [List.mem_cons] at hx;rcases hx with rfl | hx
    . exact absurd (Nat.eq_of_beq_eq_true h1') h3
    . exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW P (Nat.land y m) (tag (Nat.land y m))) i1
    refine ⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
    . rcases j2 w hw with rfl | h
      . exact ⟨y,by simp,rfl⟩
      . exact old w h
    . simp only [List.mem_cons] at hx;rcases hx with rfl | hx
      . exact j3
      . obtain ⟨w,hw,e⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e⟩
lemma J4 (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl P m L)/\(∀ w∈avl P m L,∃ x∈L,w=mkW P (x&&&m) (findTag m (x&&&m) 0 L))/\∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈avl P m L,w.s=x&&&m :=
 Kr P m (fun s=>findTag m s 0 L) L
lemma Jv {H:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsC H h xs=false):xs.Pairwise (fun a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (br (pairsC H h r) true
    (scan (fun x=>br false (h a x) (hb H (Nat.add a.s x.s))) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . intro b hbm hi
    have h1:scan (fun x=>br false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert hp
     cases scan (fun x=>br false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=Qf h1 b hbm
    beta_reduce at h2
    rw [bR] at h2
    have h3:hb H (Nat.add a.s b.s)=true:=hi
    rwa [h3,Bool.cond_true] at h2
  . apply ih;revert hp;cases pairsC H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (fun r=>M.any (fun p=>hb p.1 r))&&M.any (fun p=>Nat.beq p.2 1)
lemma hb_mod (H x:ℕ):hb H x=hb H (x % MM):=by
 unfold hb
 change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1
 rw [Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma Jx (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)} (hM:mFull M=true) (h:∀ p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k z v S) (hcod:∀ w∈v,w.r=R w.s) {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))):False:=by
 simp only [mFull,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀ p∈M,2 ≤ v.length/\tst (Qa t) l (k+1 - t) v (fun y =>
    br (br false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
    (nodeKR Qr 0 (fun p'=>look1 Qr l m g K K p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp
   have h:=h p hp
   change (br (tst (pos t) l (k+1 - t) v (fun y =>
    br (br false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
    (nodeKR Qr 0 (fun p'=>look1 Qr l m g K K p' (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw [bR,QQ] at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw [h0] at h;simp at h
   | false =>
    rw [h0,cond_false] at h
    refine ⟨?_,h⟩
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (Qw Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tst_sound X (k:=k) hs.rg hmin hk
 have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine QS X hR hR2 (rk:=Qr) (K:=K) (f:=look1 Qr l m g K K) (Q6 X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk (hl.toGe0 R Qr) hmW hyk ?_ ?_
 . have:=(QJ X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro a ha c hc hne har hcr
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide))
   rw [<- hb_mod] at hpb
   refine ⟨_,(QJ X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=Jv hp
   have:Std.Symm (fun a b:L_meta_89179.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
    ⟨fun a b h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
    (QL (List.mem_map_of_mem ha) har) (QL (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_89179.X.s e)) hpb
end sound
def WZ (E:List (ℕ × ℕ)) (Z:ℕ):Set ℕ:={x | ∃ w∈rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ)) (Z L:ℕ):Prop:=∀ q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (fun e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (fun e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ)) (Z:ℕ):ℕ:=(E.map fun e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl P m (rawL E)) (fun v=>stR l fun l=>stR m fun m=>stR g fun g=>stR B fun B=>stR p fun p =>
   anySub (pos t) l v 0 (fun r=>Jf l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma QG {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by
 simp only [tz,nl,Nat.and_assoc];rw [Nat.and_comm (mz Z),h]
lemma Kp {E:List (ℕ × ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by
 rintro x ⟨y,hy,rfl⟩
 obtain ⟨w,hw,rfl⟩:=hS hy
 exact ⟨w,hw,by simp only [Nat.and_assoc];rw [Nat.and_comm (mz Z),h]⟩
lemma ZW {P:List ℕ} {v:List W} (hw:∀ w∈v,WOk P w):sumc v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp [sumc,pk,cnt]
 | cons w v ih =>
  change w.c+sumc v=_
  rw [ih fun x hx=>hw x (by simp [hx]),JW (hw w (by simp)),Ki]
  exact Qm fun j _=>by rw [Qo]
lemma pk16 (Q:List (ℕ × ℕ)) (K:ℕ):pL (Q.map fun e=>16+(K - e.2))=pk (PZ Q).length (fun j=>16+(K - (Q.getD j (0,K)).2)):=by
 rw [KP,PZ,List.length_map,List.length_map]
 refine Qm fun j hj=>?_
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
lemma Jr (m s:ℕ):∀ (i:ℕ) (L:List ℕ),(findTag m s i L=0/\∀ w∈L,w&&&m≠s)\/((findTag m s i L).testBit 0=true/\(findTag m s i L).testBit 1=true/\∃ w∈L,w&&&m=s):=by
 intro i L;induction L generalizing i with
 | nil=>left;exact ⟨rfl,by simp⟩
 | cons w t ih =>
  simp only [findTag]
  cases h:Nat.beq (Nat.land w m) s with
  | true =>
   right;refine ⟨?_,?_,w,by simp,Nat.eq_of_beq_eq_true h⟩
   . simp only [Bool.cond_true,no,Nat.testBit_or];simp
   . simp only [Bool.cond_true,no,Nat.testBit_or,show (3:ℕ).testBit 1=true from rfl];simp
  | false =>
   simp only [Bool.cond_false]
   rcases ih (i+1) with ⟨h0,h1⟩ | ⟨b0,b1,w',hw',heq⟩
   . left;refine ⟨h0,fun x hx=>?_⟩
     simp only [List.mem_cons] at hx;rcases hx with rfl | hx
     . intro e;rw [nl,e,Nat.beq_refl] at h;simp at h
     . exact h1 x hx
   . right;exact ⟨b0,b1,w',by simp [hw'],heq⟩
def RZ (E:List (ℕ × ℕ)) (Z:ℕ):ℕ->ℕ:=fun s=>findTag (mz Z) s 0 (rawL E)
lemma Jb (E:List (ℕ × ℕ)) (Z:ℕ):{x | RZ E Z x≠0}=WZ E Z:=by
 ext x;simp only [RZ,WZ,Set.mem_setOf_eq]
 rcases Jr (mz Z) x 0 (rawL E) with ⟨h0,h1⟩ | ⟨b0,_,w,hw,heq⟩
 . simp only [h0,ne_eq,not_true_eq_false,false_iff,not_exists,not_and]
   intro w hw e;exact h1 w hw e.symm
 . have hne:findTag (mz Z) x 0 (rawL E)≠0:=fun e=>by rw [e] at b0;simp at b0
   exact ⟨fun _=>⟨w,hw,heq.symm⟩,fun _=>hne⟩
lemma RZ_R (E:List (ℕ × ℕ)) (Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 rcases Jr (mz Z) a 0 (rawL E) with ⟨h0,_⟩ | ⟨a0,a1,_⟩
 . exact absurd h0 ha
 rcases Jr (mz Z) b 0 (rawL E) with ⟨h0,_⟩ | ⟨b0,b1,_⟩
 . exact absurd h0 hb
 have ab1:(RZ E Z a&&&RZ E Z b).testBit 1=true:=by simp only [RZ,Nat.testBit_and,a1,b1];rfl
 have hge:2 ≤ RZ E Z a&&&RZ E Z b:=by
  by_contra hlt
  have:=Nat.testBit_lt_two_pow (show RZ E Z a&&&RZ E Z b < 2 ^ 1 by omega)
  rw [this] at ab1;simp at ab1
 unfold Al at h;cases d<;>simp at h<;>omega
lemma Kq (E:List (ℕ × ℕ)) (Z:ℕ):∀ d a b,(RZ E Z a=0\/RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al;rcases h with h | h<;>rw [h]<;>simp
lemma ZS {p:ℕ} {v:List W} (h:p=0\/∃ w∈v,w.s=p):hasP p v=true:=by
 unfold hasP
 rw [bR]
 rcases h with rfl | ⟨w,hw,rfl⟩
 . rfl
 . have:(List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>br ih true (Nat.beq w'.s w.s)) v:Bool)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change (br (List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>br ih true (Nat.beq w'.s w.s)) v:Bool) true (Nat.beq x.s w.s):Bool)=true
     rw [bR]
     simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     . rw [Nat.beq_refl];rfl
     . rw [ih hw];cases Nat.beq x.s w.s<;>rfl
   rw [this];cases Nat.beq w.s 0<;>rfl
lemma Zk {E:List (ℕ × ℕ)} (hE:∀ e∈E,e∈six) {w:ℕ} (hw:w∈rawL E):w∈rawG:=by
 simp only [rawG,rawL,List.mem_append,List.mem_map] at hw ⊢
 rcases hw with h | ⟨e,he,rfl⟩
 . exact Or.inl h
 . exact Or.inr ⟨e,hE e he,rfl⟩
theorem Ql {E Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ} (hE:E=[]\/∃ e∈six,E=[e]/\Imp [] Z L) (hp:pOk Z Q=true) (hL:L ≤ 15) (hI:∀ e∈Q,Imp E e.1 e.2) (hk:k < L) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z)) (hl:Live Z0 (mz Z) (tz Z) k t S) (hmin:∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))) (hb:(∃ e∈Q,L ≤ e.2)\/∃ M:List (ℕ × ℕ),mFull M=true/\∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e∈E,e∈six:=by
   rcases hE with rfl | ⟨e,he,rfl,_⟩
   . simp
   . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
   rintro x (hx | hx)
   . exact hS hx
   . exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,NoShort.of_noSol fun q' hq' hs=>hmin q' hq' (hs.mono le_rfl hCS)⟩
 have hbd:∀ x∈S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩ | h
   . rw [Nat.and_assoc,Nat.and_self]
   . simp at h;rcases h with rfl | rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:=by
   intro x hx
   rcases hS hx with h | h
   . exact h
   . simp at h;rcases h with rfl | rfl
     . exact absurd hx h0
     . exact absurd hx h1
 have hproj:∀ e∈Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he
   obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
   exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e∈Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q hq hs
   have h3:=(hproj e he).1
   rw [QG h3] at hs
   exact hI e he q hq (hs.mono le_rfl (Qw (Kp h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩ | hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [QG h3.1];exact h3.2.1) (by rw [QG h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0\/pwr E Z∈S:=by
   rcases hE with rfl | ⟨e,he,rfl,hraw⟩
   . exact Or.inl rfl
   . by_contra hc
     push Not at hc
     refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
     intro x hx
     obtain ⟨w,hw,rfl⟩:=hSW hx
     simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
     rcases hw with hw | rfl
     . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
     . have hx:xw e&&&mz Z∈S:=by simpa using hx
       exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb
 obtain ⟨a1,a2,a3⟩:=J4 (PZ Q) (mz Z) (rawL E)
 set v:=(avl (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:=by
   rw [List.Nodup,List.pairwise_map]
   exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine ⟨hnd,Finset.ext fun x=>?_⟩
   rw [List.mem_toFinset,List.mem_map]
   constructor
   . rintro ⟨w,hw,rfl⟩
     rw [hv,List.mem_filter] at hw;simpa using hw.2
   . intro hx
     obtain ⟨w,hw,rfl⟩:=hSW hx
     obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx))
     exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀ w∈v,WOk (PZ Q) w:=by
   intro w hw
   obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact Y8 _ _ _
 have hcod:∀ w∈v,w.r=RZ E Z w.s:=by
   intro w hw;obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);rfl
 have hgood:∀ w∈v,Good (lz Z) w.s:=by
   intro w hw
   obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact JS (Zk hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1)∈Q:=by
   intro j hj
   rw [hPlen] at hj
   simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine ⟨fun i hi=>Jz Z i hi,fun j hj=>?_,?_⟩
   . obtain ⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2
     rw [e1,QG h3.1];exact h3
   . rw [KP,List.length_map,hPlen]
     refine Qm fun j hj=>?_
     rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
   intro j hj q hq
   obtain ⟨e1,e2⟩:=hPget j hj
   have hq':q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq
   rw [e1];exact hno _ e2 q (by omega)
 have hle:=QE X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
   refine ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw [ZW hwok,pk16,QP]
   intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw [Qu]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=Jz Z i hli
   obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
   exact ⟨w',hw',by rw [Qi,hli,QQ,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr E Z) v=true:=ZS (hpw.imp id fun h=>hrep.mem.1 h)
 have all:∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
   intro p hpM
   have h2:=hchk p hpM
   simp only [chk,Jc,Qt,Qs] at h2
   have h3:=QT (by simp) h2 v hsub hcov
   simp only [Jf,bR,hhas,hble,Bool.cond_true] at h3
   exact Qh X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine Jx X (RZ_R E Z) (Kq E Z) hMf all hst hcod (by omega) hl (NoShort.of_noSol ?_)
 intro q hq hs
 rw [Jb] at hs
 refine hmin q hq (hs.mono le_rfl ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
theorem imp_of {E Q:List (ℕ × ℕ)} {Z L:ℕ} (hE:E=[]\/∃ e∈six,E=[e]/\Imp [] Z L) (hp:pOk Z Q=true) (hL:L ≤ 15) (hI:∀ e∈Q,Imp E e.1 e.2) (hb:(∃ e∈Q,L ≤ e.2)\/∀ t < L,∃ M:List (ℕ × ℕ),mFull M=true/\∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e∈E,e∈six:=by
   rcases hE with rfl | ⟨e,he,rfl,_⟩
   . simp
   . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hex:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩
 have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
   rintro x (hx | hx)
   . exact hS hx
   . exact Or.inr hx
 have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,NoShort.of_noSol fun q' hq' hs=>Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
 have hbd:∀ x∈S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩ | h
   . rw [Nat.and_assoc,Nat.and_self]
   . simp at h;rcases h with rfl | rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:=by
   intro x hx
   rcases hS hx with h | h
   . exact h
   . simp at h;rcases h with rfl | rfl
     . exact absurd hx h0
     . exact absurd hx h1
 have hproj:∀ e∈Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he
   obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
   exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e∈Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q hq hs
   have h3:=(hproj e he).1
   rw [QG h3] at hs
   exact hI e he q hq (hs.mono le_rfl (Qw (Kp h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩ | hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [QG h3.1];exact h3.2.1) (by rw [QG h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0\/pwr E Z∈S:=by
   rcases hE with rfl | ⟨e,he,rfl,hraw⟩
   . exact Or.inl rfl
   . by_contra hc
     push Not at hc
     refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
     intro x hx
     obtain ⟨w,hw,rfl⟩:=hSW hx
     simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
     rcases hw with hw | rfl
     . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
     . have hx:xw e&&&mz Z∈S:=by simpa using hx
       exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb t (by omega)
 obtain ⟨a1,a2,a3⟩:=J4 (PZ Q) (mz Z) (rawL E)
 set v:=(avl (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:=by
   rw [List.Nodup,List.pairwise_map]
   exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine ⟨hnd,Finset.ext fun x=>?_⟩
   rw [List.mem_toFinset,List.mem_map]
   constructor
   . rintro ⟨w,hw,rfl⟩
     rw [hv,List.mem_filter] at hw;simpa using hw.2
   . intro hx
     obtain ⟨w,hw,rfl⟩:=hSW hx
     obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx))
     exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀ w∈v,WOk (PZ Q) w:=by
   intro w hw
   obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact Y8 _ _ _
 have hcod:∀ w∈v,w.r=RZ E Z w.s:=by
   intro w hw;obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);rfl
 have hgood:∀ w∈v,Good (lz Z) w.s:=by
   intro w hw
   obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact JS (Zk hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1)∈Q:=by
   intro j hj
   rw [hPlen] at hj
   simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine ⟨fun i hi=>Jz Z i hi,fun j hj=>?_,?_⟩
   . obtain ⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2
     rw [e1,QG h3.1];exact h3
   . rw [KP,List.length_map,hPlen]
     refine Qm fun j hj=>?_
     rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
   intro j hj q hq
   obtain ⟨e1,e2⟩:=hPget j hj
   have hq':q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq
   rw [e1];exact hno _ e2 q (by omega)
 have hle:=QE X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
   refine ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw [ZW hwok,pk16,QP]
   intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw [Qu]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=Jz Z i hli
   obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
   exact ⟨w',hw',by rw [Qi,hli,QQ,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr E Z) v=true:=ZS (hpw.imp id fun h=>hrep.mem.1 h)
 have all:∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
   intro p hpM
   have h2:=hchk p hpM
   simp only [chk,Jc,Qt,Qs] at h2
   have h3:=QT (by simp) h2 v hsub hcov
   simp only [Jf,bR,hhas,hble,Bool.cond_true] at h3
   exact Qh X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine Jx X (RZ_R E Z) (Kq E Z) hMf all hst hcod (by omega) hl (NoShort.of_noSol ?_)
 intro q hq hs
 rw [Jb] at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
def FF:ℕ:=2 ^ MM - 1
lemma QA:mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (fun t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ)) (e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (fun x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:List (ℕ × ℕ)} {e:ℕ × ℕ} (hE:E=[]\/∃ e'∈six,E=[e']/\Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only [okE,okT,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
  ⟨[(FF,1)],QA,fun p hp=>?_⟩)
 simp only [List.mem_singleton] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ)) (Z:ℕ):List (ℕ × ℕ):=T.filter (fun e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:List (ℕ × ℕ)} (h:U.all (fun e=>okE [] (pr T e.1) e)=true) (hT:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=fun e he=>imp_okE
 (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h'=>hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B:List (ℕ × ℕ)} (ha:∀ e∈A,Imp E e.1 e.2) (hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A ++ B,Imp E e.1 e.2:=fun e he =>
 (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T:List (ℕ × ℕ)) (Z K:ℕ) (p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M:List (ℕ × ℕ × ℕ)) (t:ℕ):List (ℕ × ℕ):=(M.filter (fun p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ × ℕ)) (Z L:ℕ) (M:List (ℕ × ℕ × ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (fun t=>mFull (selT M t))
lemma imp_run {T:List (ℕ × ℕ)} {Z L:ℕ} (M:List (ℕ × ℕ × ℕ)) (hT:∀ e∈T,Imp [] e.1 e.2) (hp:okP T Z L M=true) (h:M.all (okS T Z (L - 1))=true):Imp [] Z L:=by
 simp only [okP,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hp
 refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he=>hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht=>⟨selT M t,hp.2 t ht,fun p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 h q hq1
 have h2:q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [<- h2];exact h1
lemma appS {T:List (ℕ × ℕ)} {Z K:ℕ} {A B:List (ℕ × ℕ × ℕ)} (ha:A.all (okS T Z K)=true) (hb:B.all (okS T Z K)=true):(A ++ B).all (okS T Z K)=true:=by
 rw [List.all_append,ha,hb];rfl
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e ∈ cut0,Imp [] e.1 e.2:=by simp [cut0]
def face1Part0 : List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def w1:{_u:Unit//face1Part0.all (fun e=>okE [] (pr cut0 e.1) e) = true}:=⟨(),by decide +kernel⟩
abbrev YS:=w1.2
def face1 : List (ℕ × ℕ):=face1Part0
lemma face1Ok : face1.all (fun e=>okE [] (pr cut0 e.1) e) = true:=by simp only [face1,List.all_append,YS,Bool.and_self]
def cut1 : List (ℕ × ℕ):=face1 ++ cut0
lemma bounds1 : ∀ e ∈ cut1,Imp [] e.1 e.2:=apI (okAll face1Ok bounds0) bounds0
def face2Part0 : List (ℕ × ℕ):=[(513,6),(1025,5),(2049,5),(10,5),(34,5),(66,5),(258,6),(514,5),(1026,6),(2050,5),(20,5),(36,5)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def w2:{_u:Unit//face2Part0.all (fun e=>okE [] (pr cut1 e.1) e) = true}:=⟨w1.1,by decide +kernel⟩
abbrev YT:=w2.2
def face2Part1 : List (ℕ × ℕ):=[(132,5),(516,5),(24,5),(72,5),(2056,5),(48,5),(80,5),(144,5),(528,5),(2064,5),(96,5),(544,5)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def w3:{_u:Unit//face2Part1.all (fun e=>okE [] (pr cut1 e.1) e) = true}:=⟨w2.1,by decide +kernel⟩
abbrev YU:=w3.2
def face2Part2 : List (ℕ × ℕ):=[(2560,5),(3072,5)]
lemma YV : face2Part2.all (fun e=>okE [] (pr cut1 e.1) e) = true:=by decide +kernel
def face2 : List (ℕ × ℕ):=(face2Part0 ++ (face2Part1 ++ face2Part2))
lemma face2Ok : face2.all (fun e=>okE [] (pr cut1 e.1) e) = true:=by simp only [face2,List.all_append,YT,YU,YV,Bool.and_self]
def cut2 : List (ℕ × ℕ):=face2 ++ cut1
lemma bounds2 : ∀ e ∈ cut2,Imp [] e.1 e.2:=apI (okAll face2Ok bounds1) bounds1
def face3Part0 : List (ℕ × ℕ):=[(1,8),(2,9),(4,8),(8,7),(16,8),(32,8),(64,6),(128,6),(256,7),(512,8),(1024,7),(2048,8)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def w4:{_u:Unit//face3Part0.all (fun e=>okE [] (pr cut2 e.1) e) = true}:=⟨w3.1,by decide +kernel⟩
abbrev YW:=w4.2
def face3 : List (ℕ × ℕ):=face3Part0
lemma face3Ok : face3.all (fun e=>okE [] (pr cut2 e.1) e) = true:=by simp only [face3,List.all_append,YW,Bool.and_self]
def cut3 : List (ℕ × ℕ):=face3 ++ cut2
lemma Qg : ∀ e ∈ cut3,Imp [] e.1 e.2:=apI (okAll face3Ok bounds2) bounds2
lemma Jk {Z q:ℕ} (h0:tz Z≠0) (h1:tz Z≠mz Z) (hs:Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))):∃ k ≤ q,∃ t,∃ S:Finset ℕ,(S:Set ℕ)⊆WZ [] Z∧Live Z0 (mz Z) (tz Z) k t S∧∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=by
 classical
 have hex:∃ j,Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=⟨q,hs⟩
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have heq:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
   fun j hj=>Nat.find_min hex (by omega)
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ [] Z):=by
   rintro x (hx | hx)
   . exact hS hx
   . exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S :=
   ⟨hl,NoShort.of_noSol fun j hj h=>lower j hj (h.mono le_rfl hCS)⟩
 have hbd:∀ x∈S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩ | h
   . rw [Nat.and_assoc,Nat.and_self]
   . simp at h;rcases h with rfl | rfl<;>simp
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨hz,ho⟩:=hm.proper hT h0 h1 hbd
 refine ⟨k,hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
 intro x hx
 rcases hS hx with h | h
 . exact h
 . simp at h;rcases h with rfl | rfl
   . exact absurd hx hz
   . exact absurd hx ho
namespace BinarySearch
lemma bR (a b c:Bool):Bool.rec (motive:=fun _=>Bool) a b c=bif c then b else a:=by cases c<;>rfl
noncomputable section core
def okK (lo lk:Nat) (a c:X):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (Nat.ble lk (Nat.add a.s c.s)) true (Nat.beq c.s lo))
  true (Nat.beq a.s lo)
def pairsK (lo lk:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a r ih=>Bool.rec (motive:=fun _=>Bool) ih true
  (scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) r)) xs
def pairsNK (lo lk:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (scan (fun a=>scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) (fs xs)) (fr xs))
  true (pairsK lo lk h (fr xs))
def childG (f:Nat->List W->Bool) (g:Nat) (ok:Bool) (mk:(List W->Bool)->Bool) (z:Nat):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (mk (f z)) ok) (Nat.beq (Nat.land z g) g)
def kidsSA (f:Nat->List W->Bool) (g z x y a c':Nat) (oa oc ok1a ok1c ok2:Bool) (mk:(List W->Bool)->Bool):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (childG f g ok2 mk (Nat.sub (Nat.sub z x) y))
   true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) oa)
    true
    (Bool.rec (motive:=fun _=>Bool) false (childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) oc)))
  true
  (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (mk (fun r=>rm a c' r (f z))) oc) oa)
def midSA (f:Nat->List W->Bool) (m g z:Nat) (v:List W) (a c:W) (da dc s x y:Nat) (ok1a ok1c ok2:Bool):Bool :=
 (fun z'=>Bool.rec (motive:=fun _=>Bool) false
  (kidsSA f g z' a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) ok1a ok1c ok2 (put m s x y v))
  (Nat.beq (Nat.land z' g) g)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y))
def hPES (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 f1 (fun a c da dc s x y=>midSA f m g z v a c da dc s x y
  (Bool.not (avoid (uF l o a) (eL (flag false l o) (uF l o) v)))
  (Bool.not (avoid (uF l o c) (eL (flag false l o) (uF l o) v)))
  false) a c da dc s x y
def hPTS (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 midSA f m g z v a c da dc s x y true true (Bool.not (avoid (Nat.lor (uF l o a) (uF l o c)) (tL (flag false l o) (uF l o) v)))
def hPS (f:Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 midSA f m g z v a c da dc s x y
  (Bool.not (avoid (uF l o a) (tL (flag false l o) (uF l o) v)))
  (Bool.not (avoid (uF l o c) (tL (flag false l o) (uF l o) v)))
  (Bool.not (avoid (Nat.lor (uF l o a) (uF l o c)) (eL (flag false l o) (uF l o) v)))
def ZE (f:Nat->Nat->Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 mid (fun z' r=>stR s fun s'=>stR (Nat.add a.s c.s) fun p'=>f s' p' z' r) m g e n z v a c da dc s x y
def hPEKO (f:Nat->Nat->Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 hPES (fun z' r=>stR s fun s'=>stR (Nat.add a.s c.s) fun p'=>f s' p' z' r) l m g e n z o v a c da dc s x y
def hPTKO (f:Nat->Nat->Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 hPTS (fun z' r=>stR s fun s'=>stR (Nat.add a.s c.s) fun p'=>f s' p' z' r) l m g e n z o v a c da dc s x y
def hPKO (f:Nat->Nat->Nat->List W->Bool) (l m g e n z o:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 hPS (fun z' r=>stR s fun s'=>stR (Nat.add a.s c.s) fun p'=>f s' p' z' r) l m g e n z o v a c da dc s x y
def nodeS (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (pair (f0 (mid f m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (pair (hPES f l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (pair (hPS f l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (pair (hPTS f l m g e n z o v)) xs)
      (go (pair (mid f m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e)) (mkX d l o v)) (wst d l v)
def nodeKRS (rk p:Nat) (f:Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (pairKR rk p (fun p'=>f0 (mid (f p') m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (pairKR rk p (fun p'=>hPES (f p') l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (pairKR rk p (fun p'=>hPS (f p') l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (pairKR rk p (fun p'=>hPTS (f p') l m g e n z o v)) xs)
      (go (pairKR rk p (fun p'=>mid (f p') m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e)) (mkX d l o v)) (wst d l v)
def nodeO (f:Nat->Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (pair (f0 (ZE f m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (pair (hPEKO f l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (pair (hPKO f l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (pair (hPTKO f l m g e n z o v)) xs)
      (go (pair (ZE f m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e)) (mkX d l o v)) (wst d l v)
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st z (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def nots0L (f:Nat->Nat->List W->Bool) (l m g e n z ms o0:Nat) (fv r:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a _ ih =>
  Bool.rec (motive:=fun _=>Bool) ih true
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     ((fun s =>
      ins ⟨s,a.b,a.a,a.c,0⟩ fv (fun v' =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
        true
        (Bool.rec (motive:=fun _=>Bool) false (rm a.s a.s v' (f s z)) (Nat.beq (Nat.land (sp false l a.s) o0) 0)))) (Nat.xor a.s m))
     (Nat.beq (Nat.land (Nat.shiftRight a.s NN) ms) ms))
    (Nat.beq (Nat.land a.s ms) 0))) r
def nots0 (f:Nat->Nat->List W->Bool) (l m g e n z:Nat) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (nots0L f l m g e n z (Nat.xor l (cov false l v)) (wst false l v) (frz v) v) (Nat.ble n e)
def mvK (F:Nat->Nat->Nat->Nat->Nat->List W->Bool) (l m g k t lo lk z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s =>
  Bool.rec (motive:=fun _=>Bool)
   (nots0 (fun q z v=>tstCore false l k v (fun y =>
    nodeO (F (Nat.sub k 2) 0) false l m g (Nat.sub (Nat.sub k 1) y) v.length z v (pairsP q)))
    l m g (Nat.sub k y) n z v)
   (nots (fun q z v=>cv true l v (tst true l (Nat.sub k s) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
      nodeS (F (Nat.sub k 3) s 0 0) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
      m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
     (nodeS (F (Nat.sub k 2) s 0 0) true l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
    m g (Nat.sub (Nat.sub k s) y) n z 0 v v)
   (pos s))) true
  (nodeO (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v (pairsNK lo lk))) v.length
def lookK (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->Nat->Nat->List W->Bool) (fun _ _ _ _ _ _=>true)
  (fun _ ih k t lo lk z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mvK ih l m g k t lo lk z v y)) true (Nat.ble v.length 1)) fuel
def look1 (rk l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->Nat->List W->Bool) (fun _ _ _ _ _=>true)
  (fun _ ih p k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mvK (lookK l m g K) l m g k t 0 0 z v y) true
    (nodeKRS rk p (fun p'=>ih p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P:List ℕ) (T k t:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop :=
 ∀ j < P.length,∀ q u,u ≤ t->q+b j+t < k+u →
  ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k t b S/\z=pk P.length (fun j=>16+b j - cnt v j)
lemma StOk.rg {P:List ℕ} {T l k t z:ℕ} {v:List W} {S:Finset ℕ} (h:StOk P T l k t z v S):RG l v S:=⟨h.rep,h.good⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QE {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w∈v,WOk P w) (hc:Cl P T k t b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3
 have hqb:¬ q+b j+t < k+u:=fun h=>hc j hj q u hu h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (5 * j))).length:=by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [Qo,ih,List.filter_cons,fl]
    cases w.c.testBit (5 * j)<;>simp;omega
  rw [e,<- List.length_map W.s,<- List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma Zb {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k):Nat.beq (Nat.land z g) g=true:=by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=QE X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,Zj];. simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma Qh {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ} {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r) (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only [child,bR,Qs,Zb X hr hm hk,cond_true,hmk] at h
 exact h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ZY {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool} (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S')) (hsh:Shape (opW d' a c) a c v ka kc r):StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S'∧Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=QE X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(opW d' a c).s∉S:=by rw [Qv];exact fun h=>hfr (Qd _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain ⟨_,U,e1,e2,_⟩:=hb
   rw [Qv] at hfS ⊢
   rw [e2,Finset.mem_insert]
   constructor
   . rintro (h | h)
     . exact Or.inl h
     . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
       . rintro rfl;rw [hka,e2];simp [h]
       . rintro rfl;rw [hkc,e2];simp [h]
   . rintro (h | ⟨h,f1,f2⟩)
     . exact Or.inl h
     . rw [e1] at h;simp only [Finset.mem_insert] at h
       rcases h with h | h | h
       . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . exact Or.inr h
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w)
 have hgood:∀ w∈r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl | h
   . rw [Qv];exact op_good _ (hs.good a ha) (hs.good c hc)
   . exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol
   have hl1:=hle j hj
   have h2:=ZR ha hc hs.rep.1 hab j
   simp only [b'] at hq
   by_cases hkill:a.c.testBit (5 * j)=true\/c.c.testBit (5 * j)=true
   . refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h | h<;>simp [fl,h]
     have:=QI a j;have:=QI c j;omega
   . push Not at hkill
     refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
     have e1:fl a j=0:=by simp [fl,hkill.1]
     have e2:fl c j=0:=by simp [fl,hkill.2]
     rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=QE X hrep hwok hcl' hmin hk
 have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j * fl c j/\fl (opW d' a c) j ≤ 1 ∧
     16 ≤ 16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j < 32 ∧
     16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj
   have q1:=hle j hj;have q2:=hle' j hj;have q3:=ZR ha hc hs.rep.1 hab j;have q4:=hb15 j hj
   have q5:=hsh.cnt j;have q6:=QI a j;have q7:=QI c j;have q8:=QI (opW d' a c) j
   simp only [b'] at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j):=by
   rw [hz,fl_and wa,JW wo,Ki,QP]
   intro j hj;have:=num j hj;omega
 refine ⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     . simp [pk]
     . exact JW wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     . simp [pk]
     . exact JW wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [QI]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp [QI]
   rw [ea,ec,QP,QP]
   . exact Qm fun j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . rw [e1,nl,X.hg,Zj];. simp
   intro j hj;have:=num j hj;omega
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma tstCore_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k):∃ y,(∀ F:ℕ->Bool,tstCore (Qa t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)) :=
 L_meta_89179.tstCore_sound X (k:=k) hs.rg hm hk
lemma tst_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k):∃ y,(∀ F:ℕ->Bool,tst (Qa t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)) :=
 L_meta_89179.tst_sound X (k:=k) hs.rg hm hk
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k t z v S) (hl:Live R m T k' t S) (h:cv (Qa t) l v b=false):b=false :=
 L_meta_89179.cv_ok X hs.rg hl h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma Yr {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool} (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S')) (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)):StOk P T l k t (z - (bif ka then a.c else 0)) r S':=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=QE X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=fun h=>hfr (Qd _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW m a):=by
   refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   . change (a.s^^^m)&&&_=_
     rw [Q3 (X.hP j hj).1,wa.cb j hj h];simp
   . change (a.s^^^m)&&&_=_
     rw [Q3 (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only [List.map_cons,List.nodup_cons]
   refine ⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw [<- hs.rep.2];simpa [notW] using hm
 have hov2:∀ x,x∈(notW m a :: v).map W.s↔x=a.s^^^m\/x∈S:=fun x=>by
   rw [<- hs.rep.2];simp [notW]
 have hS':∀ x,x∈S'↔x=a.s^^^m\/(x∈S/\(x=a.s->ka=true)):=by
   intro x
   obtain ⟨U,e1,e2⟩:=hb
   rw [e2,Finset.mem_insert]
   constructor
   . rintro (h | h)
     . exact Or.inl h
     . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
       rintro rfl;rw [hka,e2];simp [h]
   . rintro (h | ⟨h,f1⟩)
     . exact Or.inl h
     . rw [e1] at h;simp only [Finset.mem_insert] at h
       rcases h with h | h
       . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
       . exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS)
 have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw [hkk] at hsh hS'
     have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine ⟨hn,Finset.ext fun x=>?_⟩
     rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw [hkk] at hsh hS'
     have hn:=(hsh.map W.s).nodup_iff.2 hov
     simp only [List.map_cons,List.nodup_cons] at hn
     refine ⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x)
     rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
     rw [List.mem_toFinset,hS']
     constructor
     . intro h1
       rcases hx.1 (Or.inr h1) with e | e
       . exact Or.inl e
       . exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     . rintro (e | ⟨e,f1⟩)
       . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w∈r,w=notW m a\/w∈v:=by
   intro w hw
   have:w∈notW m a :: v:=by
     cases hkk:ka<;>rw [hkk] at hsh
     . exact List.Perm.subset hsh (by simp [hw])
     . exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j
   have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw [hkk] at hsh
   . have:=Qy hsh j;simp only [Qo,ef] at this;simp;omega
   . have:=Qy hsh j;simp only [Qo,ef] at this;simp;omega
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w)
 have hgood:∀ w∈r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl | h
   . have hg:=hs.good a ha
     refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   . exact hs.good w h
 let b':ℕ->ℕ:=b
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol
   by_cases hkill:a.c.testBit (5*j)=true
   . exact hcl j hj q u (by omega) (by dsimp [b'] at hq;omega)
       (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
   . exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq;omega)
       (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=QE X hrep hwok hcl' (hb.min hl hm.2) hk
 refine ⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     . simp [pk]
     . exact JW wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [QI]
   rw [ea,hz]
   rw [QP]
   . refine Qm fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=YP ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=QI a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma J3 {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW m a) v (fun v=>(bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (nots f m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
    (st (Nat.xor w.s m) (fun s=>st z (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
      (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
      (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [Qs,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) then true
      else nots f m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QF {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W} (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length) (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr) (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,w=notW m a\/w∈v:=by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀ w∈v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m∈_
   have:w.s=a.s^^^m:=e
   rw [<- this];exact Qd _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=JG (notW m a) v hosS
 have h:=J3 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:=by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀ w∈r0,w=notW m a\/w∈v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=Yr X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)=false:=by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)<;>simp
   exact ⟨_,_,Qh X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
    rw [J9];exact (Qj hnd har).trans hr0
   have hst:=Yr X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:child (f (a.s^^^m)) g (rm a.s a.s r0) z=false:=by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (rm a.s a.s r0) z<;>simp
   exact ⟨_,_,Qh X (Zl _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma Jq {f:ℕ->List W->Bool} {g:ℕ} {ok:Bool} {mk:(List W->Bool)->Bool} {z:ℕ}
  (h:childG f g ok mk z=false) (hg:Nat.beq (Nat.land z g) g=true) (hok:ok=true) :
  mk (f z)=false:=by
 unfold childG at h;rw [bR,bR,hg,Bool.cond_true,hok,Bool.cond_true] at h;exact h
lemma QV {f:ℕ->List W->Bool} {g z x y a c':ℕ} {oa oc ok1a ok1c ok2:Bool} {mk:(List W->Bool)->Bool}
   (h:kidsSA f g z x y a c' oa oc ok1a ok1c ok2 mk=false) :
   (oa=true->oc=true->mk (fun r=>rm a c' r (f z))=false) ∧
   (oc=true->childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x)=false) ∧
   (oa=true->childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (z - y)=false) ∧
   childG f g ok2 mk (z - x - y)=false:=by
 unfold kidsSA at h;simp only [bR] at h
 refine ⟨fun ha hc=>?_,fun hc=>?_,fun ha=>?_,?_⟩
 . rw [ha,hc] at h;revert h;cases mk (fun r=>rm a c' r (f z))<;>simp
 . rw [hc] at h
   have h1:(bif childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x) then true else
    (bif oa then childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (z - y) else false))=false:=by
    revert h;cases oa<;>cases mk (fun r=>rm a c' r (f z))<;>cases childG f g ok2 mk (z - x - y)<;>simp
   revert h1;cases childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x)<;>simp
 . rw [ha] at h
   have h1:(bif (bif oc then childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x) else false) then true
    else childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (z - y))=false:=by
    revert h;cases oc<;>cases mk (fun r=>rm a c' r (f z))<;>cases childG f g ok2 mk (z - x - y)<;>simp
   revert h1;cases oc<;>cases childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x) <;>
    cases childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (z - y)<;>simp
 . revert h
   cases oa<;>cases oc<;>cases mk (fun r=>rm a c' r (f z)) <;>
    cases childG f g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (z - x) <;>
    cases childG f g ok1c (fun h=>mk (fun r=>rm a a r h)) (z - y) <;>
    cases childG f g ok2 mk (z - x - y)<;>simp
lemma KH {f:ℕ->List W->Bool} {m g z:ℕ} {v:List W} {a c:W} {da dc s x y:ℕ} {ok1a ok1c ok2:Bool}
  (h:midSA f m g z v a c da dc s x y ok1a ok1c ok2=false)
  (hg:Nat.beq (Nat.land (z+(a.c &&& c.c) - (x ||| y)) g) g=true) :
  kidsSA f g (z+(a.c &&& c.c) - (x ||| y)) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) ok1a ok1c ok2 (put m s x y v)=false:=by
 unfold midSA at h
 change (Bool.rec (motive:=fun _=>Bool) false
  (kidsSA f g (z+(a.c &&& c.c) - (x ||| y)) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) ok1a ok1c ok2 (put m s x y v))
  (Nat.beq (Nat.land (z+(a.c &&& c.c) - (x ||| y)) g) g):Bool)=false at h
 rw [bR,hg,Bool.cond_true] at h;exact h
lemma nodeS_eq (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
  nodeS f d l m g e n z v go =
   bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then
    bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v)))
    else go (pair (hPTS f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pair (hPS f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pair (hPES f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
   else go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← Zv];unfold nodeS modeF
 cases Nat.ble n e;rfl;cases Nat.ble (Nat.succ n) e;rfl;cases Nat.ble (Nat.succ (Nat.succ n)) e;rfl;cases Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
lemma Xj (rk p:ℕ) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
  nodeKRS rk p f d l m g e n z v go =
   bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then
    bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (pairKR rk p (fun p'=>modeF n e (mid (f p') m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v)))
    else go (pairKR rk p (fun p'=>hPTS (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pairKR rk p (fun p'=>hPS (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pairKR rk p (fun p'=>hPES (f p') l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
   else go (pairKR rk p (fun p'=>modeF n e (mid (f p') m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← Zv];unfold nodeKRS modeF
 cases Nat.ble n e;rfl;cases Nat.ble (Nat.succ n) e;rfl;cases Nat.ble (Nat.succ (Nat.succ n)) e;rfl;cases Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
lemma nodeO_eq (f:ℕ->ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
  nodeO f d l m g e n z v go =
   bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then
    bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (pair (modeF n e (ZE f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v)))
    else go (pair (hPTKO f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pair (hPKO f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
    else go (pair (hPEKO f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
   else go (pair (modeF n e (ZE f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← Zv];unfold nodeO modeF
 cases Nat.ble n e;rfl;cases Nat.ble (Nat.succ n) e;rfl;cases Nat.ble (Nat.succ (Nat.succ n)) e;rfl;cases Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
lemma Zf {lo lk:ℕ} {a c:X} (h:a.s=lo\/c.s=lo\/lk ≤ a.s+c.s):okK lo lk a c=true:=by
 unfold okK;rw [bR,bR]
 rcases h with h1 | h2 | h3
 . rw [h1,Nat.beq_refl];rfl
 . rw [h2,Nat.beq_refl];cases Nat.beq a.s lo<;>rfl
 . rw [show Nat.add a.s c.s=a.s+c.s from rfl,Nat.ble_eq_true_of_le h3];cases Nat.beq a.s lo<;>cases Nat.beq c.s lo<;>rfl
lemma Kg {lo lk:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsK lo lk h xs=false) :
  xs.Pairwise (fun a c=>(a.s=lo\/c.s=lo\/lk ≤ a.s+c.s)->h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (pairsK lo lk h r) true
    (scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) r):Bool)=false at hp
  rw [bR] at hp;rw [List.pairwise_cons]
  constructor
  . intro c hc hok
    have h1:scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) r=false:=by
     revert hp;cases scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) r<;>simp
    have h2:=Qf h1 c hc
    beta_reduce at h2;rw [bR,Zf hok,Bool.cond_true] at h2;exact h2
  . apply ih;revert hp;cases pairsK lo lk h r<;>simp
lemma Yz {lo lk:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsNK lo lk h xs=false) {a c:X}
   (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (h0:a.w.r=0\/c.w.r=0)
   (hok:a.s=lo\/c.s=lo\/lk ≤ a.s+c.s):h a c=false\/h c a=false:=by
 change (Bool.rec (motive:=fun _=>Bool)
   (scan (fun a=>scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) (fs xs)) (fr xs))
   true (pairsK lo lk h (fr xs)):Bool)=false at hp
 rw [bR] at hp
 have h1:pairsK lo lk h (fr xs)=false:=by revert hp;cases pairsK lo lk h (fr xs)<;>simp
 have h2:scan (fun a=>scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK lo lk a c)) (fs xs)) (fr xs)=false:=by
   rw [h1,Bool.cond_false] at hp;exact hp
 by_cases ra:a.w.r=0
 . by_cases rc:c.w.r=0
   . have hp':=Kg h1
     haveI:Std.Symm (fun x y:X=>(x.s=lo\/y.s=lo\/lk ≤ x.s+y.s)->h x y=false\/h y x=false) :=
      ⟨fun x y f hf=>(f (by rcases hf with h' | h' | h';exact Or.inr (Or.inl h');exact Or.inl h';exact Or.inr (Or.inr (by omega)))).symm⟩
     exact (hp'.imp (S:=fun x y=>(x.s=lo\/y.s=lo\/lk ≤ x.s+y.s)->h x y=false\/h y x=false) fun f hf=>Or.inl (f hf)).forall
      (JF ha ra) (JF hc rc) hne hok
   . have hs1:=Qf h2 a (JF ha ra)
     have hs2:=Qf hs1 c (QL hc rc)
     beta_reduce at hs2;rw [bR,Zf hok,Bool.cond_true] at hs2;exact Or.inl hs2
 . have rc:c.w.r=0:=h0.resolve_left ra
   have hs1:=Qf h2 c (JF hc rc)
   have hs2:=Qf hs1 a (QL ha ra)
   beta_reduce at hs2
   have hok':c.s=lo\/a.s=lo\/lk ≤ c.s+a.s:=by
     rcases hok with h' | h' | h'
     . exact Or.inr (Or.inl h')
     . exact Or.inl h'
     . exact Or.inr (Or.inr (by omega))
   rw [bR,Zf hok',Bool.cond_true] at hs2;exact Or.inr hs2
lemma Zh (h:X->X->Bool) (xs:List X):pairsNK 0 0 h xs=pairsN h xs:=by
 have hok:∀ a c:X,okK 0 0 a c=true:=fun a c=>Zf (Or.inr (Or.inr (Nat.zero_le _)))
 have hsc:∀ (a:X) (ys:List X),scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) ys=scan (h a) ys:=by
  intro a ys;induction ys with
  | nil=>rfl
  | cons c r ih =>
   show Bool.rec (motive:=fun _=>Bool) (scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) r) true (Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c))=Bool.rec (motive:=fun _=>Bool) (scan (h a) r) true (h a c)
   rw [ih,hok a c]
 have hp:∀ ys:List X,pairsK 0 0 h ys=pairs h ys:=by
  intro ys;induction ys with
  | nil=>rfl
  | cons a r ih =>
   show Bool.rec (motive:=fun _=>Bool) (pairsK 0 0 h r) true (scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) r)=Bool.rec (motive:=fun _=>Bool) (pairs h r) true (scan (h a) r)
   rw [ih,hsc]
 have hsc2:∀ (ys zs:List X),scan (fun a=>scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) zs) ys=scan (fun a=>scan (h a) zs) ys:=by
  intro ys zs;induction ys with
  | nil=>rfl
  | cons a r ih =>
   show Bool.rec (motive:=fun _=>Bool) (scan (fun a=>scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) zs) r) true (scan (fun c=>Bool.rec (motive:=fun _=>Bool) false (h a c) (okK 0 0 a c)) zs)=Bool.rec (motive:=fun _=>Bool) (scan (fun a=>scan (h a) zs) r) true (scan (h a) zs)
   rw [ih,hsc]
 unfold pairsNK pairsN;rw [hp,hsc2]
lemma Kb {f:ℕ->ℕ->List W->Bool} {l m g e n z ms o0:ℕ} {fv r:List W}
  (h:nots0L f l m g e n z ms o0 fv r=false) {a:W} (ha:a∈r)
  (hc1:Nat.beq (Nat.land a.s ms) 0=true)
  (hc2:Nat.beq (Nat.land (Nat.shiftRight a.s NN) ms) ms=true) :
  ins (notW m a) fv (fun v' =>
    bif (bif Nat.beq (Nat.land (sp false l a.s) o0) 0 then rm a.s a.s v' (f (a.s ^^^ m) z) else false) then true
    else (bif Nat.ble (n+1) e then child (f (a.s ^^^ m)) g (fun h=>h v') (z - a.c) else false))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z ms o0 fv r) true
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (ins ⟨Nat.xor w.s m,w.b,w.a,w.c,0⟩ fv (fun v' =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (child (f (Nat.xor w.s m)) g (fun h=>h v') (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e))
        true
        (Bool.rec (motive:=fun _=>Bool) false (rm w.s w.s v' (f (Nat.xor w.s m) z)) (Nat.beq (Nat.land (sp false l w.s) o0) 0))))
      (Nat.beq (Nat.land (Nat.shiftRight w.s NN) ms) ms))
     (Nat.beq (Nat.land w.s ms) 0)):Bool)=false at h
  simp only [bR,nx] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [hc1,Bool.cond_true,hc2,Bool.cond_true] at h
    cases hh:ins (notW m a) fv (fun v' =>
     bif (bif Nat.beq (Nat.land (sp false l a.s) o0) 0 then rm a.s a.s v' (f (a.s ^^^ m) z) else false) then true
     else (bif Nat.ble (n+1) e then child (f (a.s ^^^ m)) g (fun h=>h v') (z - a.c) else false)) with
    | false=>rfl
    | true =>
     change (bif ins (notW m a) fv (fun v' =>
      bif (bif Nat.beq (Nat.land (sp false l a.s) o0) 0 then rm a.s a.s v' (f (a.s ^^^ m) z) else false) then true
      else (bif Nat.ble (n+1) e then child (f (a.s ^^^ m)) g (fun h=>h v') (z - a.c) else false)) then true
      else nots0L f l m g e n z ms o0 fv r)=false at h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h;cases (bif Nat.beq (Nat.land w.s ms) 0 then (bif Nat.beq (Nat.land (Nat.shiftRight w.s NN) ms) ms then _ else false) else false)<;>simp
lemma mem_frz {v:List W} {a:W} (h:a∈v):⟨a.s,a.a,a.b,a.c,3⟩∈frz v:=by
 induction v with
 | nil=>simp at h
 | cons w t ih =>
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  . change _∈(⟨a.s,a.a,a.b,a.c,3⟩ :: frz t);simp
  . change _∈(_ :: frz t);exact List.mem_cons_of_mem _ (ih h)
lemma mvK_false (F:ℕ->ℕ->ℕ->ℕ->ℕ->List W->Bool) (l m g k t lo lk z:ℕ) (v:List W) (y:ℕ)
  (h:mvK F l m g k t lo lk z v y=false) :
  nodeO (F (k - 1) t) (Qa t) l m g (k - t - y) v.length z v (pairsNK lo lk)=false ∧
  (t=1->nots0 (fun q z v=>tstCore false l k v (fun y =>
   nodeO (F (k - 2) 0) false l m g (k - 1 - y) v.length z v (pairsP q))) l m g (k - y) v.length z v=false) ∧
  ∀ s,t=s+2->nots (fun q z v=>cv true l v (tst true l (k - (s+1)) v (fun y =>
   bif nodeS (F (k - 2) (s+1) 0 0) true l m g (k - 1 - (s+1) - y) v.length z v (pairsP q) then true else
   prd (s+1) (fun s=>nots (fun q' z v=>cv (Qa s) l v (tst (Qa s) l (k - 1 - s) v (fun y =>
    nodeS (F (k - 3) s 0 0) (Qa s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
    m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - (s+1) - y) v.length z 0 v v=false:=by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s =>
  Bool.rec (motive:=fun _=>Bool)
   (nots0 (fun q z v=>tstCore false l k v (fun y =>
    nodeO (F (k - 2) 0) false l m g (k - 1 - y) v.length z v (pairsP q))) l m g (k - y) v.length z v)
   (nots (fun q z v=>cv true l v (tst true l (k - s) v (fun y =>
    (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
     nodeS (F (k - 3) s 0 0) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
     m g (k - 1 - s - y) v.length z (q+1) v v)) true
     (nodeS (F (k - 2) s 0 0) true l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)
   (pos s))) true
  (nodeO (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v (pairsNK lo lk)):Bool)=false at h
 simp only [bR,QQ] at h
 cases h1:nodeO (F (k - 1) t) (Qa t) l m g (k - t - y) v.length z v (pairsNK lo lk) with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_,?_⟩
  . rintro rfl;exact h
  . rintro s rfl;exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pen_card {t k k' z:ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool} (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S'):S'.card+t+pen l (wst (Qa t) l v) v a c ≤ k+1 :=
 L_meta_89179.pen_card X (k:=k) hs.rg hm hk hb hl
lemma JO {t k k' z:ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k)
   (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (hc_not:c.s∉S') :
   (avoid (uF l (wst (Qa t) l v) a) (eL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)=true->S'.card+t+1 ≤ k+1) ∧
   (avoid (uF l (wst (Qa t) l v) a) (tL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)=true->S'.card+t+2 ≤ k+1):=by
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 obtain ⟨hab,U,eS,eS',hal⟩:=hb
 have hcU:c.s∉U:=fun h=>hc_not (by rw [eS'];simp [h])
 have hfU:op d' a.s c.s∉U:=fun h=>hfr (Qd _ _ (by rw [eS];simp [h]))
 obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=Qa t) hl hmin.2 (by
   rcases Nat.eq_zero_or_pos t with h | h
   . exact Or.inr h
   . exact Or.inl (by simp [Qa,h]))
 let φ:ℕ->ℕ:=fun p=>if p=c.s then op d' a.s c.s else p
 have key:∀ {w1 w2:W},w1∈v->w2∈v->w1.s≠w2.s->w1.s≠a.s->w2.s≠a.s →
    hit (flag false l (wst (Qa t) l v) w1) (flag false l (wst (Qa t) l v) w2)=true →
    f (φ w1.s)≠f (φ w2.s)/\f (φ w1.s) ≤ x/\f (φ w2.s) ≤ x:=by
   intro w1 w2 h1 h2 h12 h1a h2a hh
   have hH:=hit_ht X hs.rg h1 h2 hh
   have m1:w1.s∈insert a.s (insert c.s U):=eS ▸ hs.rep.mem.2 ⟨w1,h1,rfl⟩
   have m2:w2.s∈insert a.s (insert c.s U):=eS ▸ hs.rep.mem.2 ⟨w2,h2,rfl⟩
   have hH':=Yd hab (Or.inr rfl) (eS' ▸ hl) m1 m2 (fun e=>absurd e h1a) (fun _=>hcU) (fun e=>absurd e h2a) (fun _=>hcU) (eS ▸ hH)
   have ephi:∀ p,p≠a.s->(if p=a.s\/p=c.s then op d' a.s c.s else p)=φ p:=fun p hp=>by simp [φ,hp]
   rw [ephi w1.s h1a,ephi w2.s h2a] at hH'
   have n1:φ w1.s∈S':=by
    rw [eS'];simp only [φ];split_ifs with h
    . exact Finset.mem_insert_self _ _
    . exact Finset.mem_insert_of_mem (by simpa [h1a,h] using m1)
   have n2:φ w2.s∈S':=by
    rw [eS'];simp only [φ];split_ifs with h
    . exact Finset.mem_insert_self _ _
    . exact Finset.mem_insert_of_mem (by simpa [h2a,h] using m2)
   have hne:φ w1.s≠φ w2.s:=by
    simp only [φ]
    have w1c:w1.s=c.s\/w1.s∈U:=by simp [h1a] at m1;exact m1
    have w2c:w2.s=c.s\/w2.s∈U:=by simp [h2a] at m2;exact m2
    split_ifs with r1 r2 r2
    . exact absurd (r1.trans r2.symm) h12
    . intro e;exact hfU (e ▸ w2c.resolve_left r2)
    . intro e;exact hfU (e.symm ▸ w1c.resolve_left r1)
    . exact h12
   exact ⟨q3 _ n1 _ n2 hne (eS' ▸ hH'),q2 _ n1,q2 _ n2⟩
 have av:∀ {e:ℕ} {w w':W},e &&& uF l (wst (Qa t) l v) a=0 →
    (∀ i,(uF l (wst (Qa t) l v) w).testBit i=true->e.testBit i=true) →
    (hit (flag false l (wst (Qa t) l v) w) (flag false l (wst (Qa t) l v) w')=true ∨
     hit (flag false l (wst (Qa t) l v) w') (flag false l (wst (Qa t) l v) w)=true)->w.s≠a.s:=by
   intro e w w' h0 h1 hh
   have hne:uF l (wst (Qa t) l v) w≠0:=hh.elim (fun h=>(hit_u X h).1) (fun h=>(hit_u X h).2)
   exact uF_avoid h0 h1 (fun _ hi=>hi) hne
 constructor
 . intro he
   obtain ⟨e,he',h0⟩:=Jp he
   obtain ⟨w1,w2,hsub,h12,rfl⟩:=eL_mem he'
   have hnd:=hs.rep.1.sublist (hsub.map W.s)
   simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_false_eq_true] at hnd
   have a1:=av h0 (fun i hi=>by simp [hi]) (Or.inl h12)
   have a2:=av h0 (fun i hi=>by simp [hi]) (Or.inr h12)
   have k12:=key (hsub.subset (by simp)) (hsub.subset (by simp)) hnd a1 a2 h12
   omega
 . intro ht
   obtain ⟨e,he,h0⟩:=Jp ht
   obtain ⟨w1,w2,w3,hsub,h12,h13,h23,rfl⟩:=tL_mem he
   have hnd:=hs.rep.1.sublist (hsub.map W.s)
   simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true] at hnd
   have a1:=av h0 (fun i hi=>by simp [hi]) (Or.inl h12)
   have a2:=av h0 (fun i hi=>by simp [hi]) (Or.inr h12)
   have a3:=av h0 (fun i hi=>by simp [hi]) (Or.inr h13)
   have m1:w1∈v:=hsub.subset (by simp)
   have m2:w2∈v:=hsub.subset (by simp)
   have m3:w3∈v:=hsub.subset (by simp)
   have k12:=key m1 m2 hnd.1.1 a1 a2 h12
   have k13:=key m1 m3 hnd.1.2 a1 a3 h13
   have k23:=key m2 m3 hnd.2 a2 a3 h23
   omega
lemma QM {f:ℕ->List W->Bool} {d:Bool} {z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   {ok1a ok1c ok2:Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t)
   (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
   (h1a:a.s∈S'->c.s∉S'->ok1a=true)
   (h1c:a.s∉S'->c.s∈S'->ok1c=true)
   (h2 :a.s∈S'->c.s∈S'->ok2=true)
   (hp:midSA f m g z v a c (dfc (Qa t) d' l (wst (Qa t) l v) a c) (dfc (Qa t) d' l (wst (Qa t) l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b ok1a ok1c ok2=false) :
   ∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,w=opW d' a c\/w∈v:=by
 subst hd
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀ w∈v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw [← Qv,← e];exact Qd _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw [← Qv,e];simp [C])
 have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw [← Qv,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=JG (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=YK hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:dfc (Qa t) d' l (wst (Qa t) l v) a c=da at hp
 generalize hoc:dfc (Qa t) d' l (wst (Qa t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
    dfc (Qa t) d' l (wst (Qa t) l v) x y=0:=by
   intro x y hu;unfold dfc;generalize Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)=u at *
   cases d'
   . simp only [Bool.cond_false,nl,nx] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
   . simp only [Bool.cond_true,nl,nsr] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=0:=fun h=>by rw [← hoa];exact filt fun i hi=>Q5 X hs.rep hb hl ha h hi
 have fc:c.s∉S'->dc=0:=fun h=>by rw [← hoc];exact filt fun i hi=>Q5 X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw [h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw [put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (opW d' a c) a c v ka kc r →
    StOk P T l k t (z+(a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z+(a.c &&& c.c) - (opW d' a c).c) g) g=true ∧
    ∀ w∈r,w=opW d' a c\/w∈v:=by
   intro ka kc r h1 h2 h3
   have b:=ZY X hs hm hk hb hl ha hc h1 h2 h3
   exact ⟨b.1,b.2,fun w hw=>h3.mem hw⟩
 have hzg:∀ {z':ℕ} {r:List W},StOk P T l k t z' r S'->Nat.beq (Nat.land z' g) g=true:=by
   intro z' r hst';exact Zb X hst' hmin hk
 have hmid0:∀ (hg:Nat.beq (Nat.land (z+(a.c &&& c.c) - (opW d' a c).c) g) g=true),
    kidsSA f g (z+(a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) ok1a ok1c ok2
     (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)=false:=fun hg=>by
   have heq_c:(opW d' a c).a ||| (opW d' a c).b=(opW d' a c).c:=by cases d'<;>rfl
   have hg':Nat.beq (Nat.land (z+(a.c &&& c.c) - ((opW d' a c).a ||| (opW d' a c).b)) g) g=true:=by rwa [heq_c]
   have hmf:=KH hp hg';rwa [heq_c] at hmf
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c3,hgd,c4⟩:=main (by simp [q1]) (by simp [q2]) s4
   simp only [Bool.cond_true] at c3
   have hres:=Jq (QV (hmid0 hgd)).2.2.2 (hzg c3) (h2 q1 q2)
   rw [hput] at hres;exact ⟨_,_,hres,c3,c4⟩
 . obtain ⟨c3,hgd,c4⟩:=main (by simp [q1]) (by simp [q2]) s2
   simp only [Bool.cond_true,Bool.cond_false,Nat.sub_zero] at c3
   have hres:=Jq ((QV (hmid0 hgd)).2.1 (b0 (fc q2))) (hzg c3) (h1a q1 q2)
   rw [hput,Zl] at hres;exact ⟨_,_,hres,c3,c4⟩
 . obtain ⟨c3,hgd,c4⟩:=main (by simp [q1]) (by simp [q2]) s3
   simp only [Bool.cond_true,Bool.cond_false,Nat.sub_zero] at c3
   have hres:=Jq ((QV (hmid0 hgd)).2.2.1 (b0 (fa q1))) (hzg c3) (h1c q1 q2)
   rw [hput,Zl] at hres;exact ⟨_,_,hres,c3,c4⟩
 . obtain ⟨c3,hgd,c4⟩:=main (by simp [q1]) (by simp [q2]) s1
   simp only [Bool.cond_false,Nat.sub_zero] at c3
   have hk1:=(QV (hmid0 hgd)).1 (b0 (fa q1)) (b0 (fc q2))
   rw [hput,Zl] at hk1;exact ⟨_,_,hk1,c3,c4⟩
def KU (f:ℕ->List W->Bool) (l m g e n z o:ℕ) (v:List W):W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then
  bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then modeF n e (mid f m g e (Nat.pred n) z v)
  else hPTS f l m g e n z o v
  else hPS f l m g e n z o v
  else hPES f l m g e n z o v
 else modeF n e (mid f m g e (Nat.pred n) z v)
lemma Zd (f:ℕ->List W->Bool) (m g e n z:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ) :
  mid f m g e n z v a c da dc s x y =
   midSA f m g z v a c da dc s x y (Nat.ble (Nat.succ n) e) (Nat.ble (Nat.succ n) e) (Nat.ble (Nat.succ (Nat.succ n)) e):=by
 have hkids:∀ (z':ℕ) (oa oc:Bool) (mk:(List W->Bool)->Bool),
   Nat.beq (Nat.land z' g) g=true →
   kids (child f g) e n z' a.c c.c a.s c.s oa oc mk =
    kidsSA f g z' a.c c.c a.s c.s oa oc (Nat.ble (Nat.succ n) e) (Nat.ble (Nat.succ n) e) (Nat.ble (Nat.succ (Nat.succ n)) e) mk:=by
  intro z' oa oc mk hg;unfold kids kidsSA childG child;simp only [bR,Qs,hg]
  generalize Nat.ble (Nat.succ n) e=p1;generalize Nat.ble (Nat.succ (Nat.succ n)) e=p2
  generalize Nat.beq (Nat.land (Nat.sub (Nat.sub z' a.c) c.c) g) g=g2
  generalize Nat.beq (Nat.land (Nat.sub z' a.c) g) g=g1a
  generalize Nat.beq (Nat.land (Nat.sub z' c.c) g) g=g1c
  cases p1<;>cases p2<;>cases oa<;>cases oc<;>cases g2<;>cases g1a<;>cases g1c<;>simp
 unfold mid midSA;simp only [Qs]
 cases hg:Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g
 . rfl
 . exact hkids _ _ _ _ hg
lemma Jl {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
  (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
  (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
  (ha:a∈v) (hc:c∈v)
  (hp:KU f l m g e n z (wst d l v) v a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false) :
  ∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,w=opW d' a c\/w∈v:=by
 unfold KU at hp
 have hcard:S.card=n:=by rw [hn,hs.rep.card]
 have hfr:=hb.fresh hl hm.2
 have hn1:1 ≤ n:=by rw [← hcard];exact Finset.card_pos.2 ⟨a.s,hb.sub.1⟩
 have hcard_case:(a.s∈S'->c.s∉S'->S'.card=n)/\(a.s∉S'->c.s∈S'->S'.card=n)/\(a.s∈S'->c.s∈S'->S'.card=n+1):=by
  obtain ⟨hab,U,eS,eS',_⟩:=hb
  have hfU:op d' a.s c.s∉U:=fun h=>hfr (Qd _ _ (by rw [eS];simp [h]))
  have hS':S'.card=U.card+1:=by rw [eS',Finset.card_insert_of_notMem hfU]
  refine ⟨fun ha' hc'=>?_,fun ha' hc'=>?_,fun ha' hc'=>?_⟩
  . have haU:a.s∈U:=by rw [eS',Finset.mem_insert] at ha';exact ha'.resolve_left fun e=>hfr (Qd _ _ (by rw [eS,← e];simp))
    have hcU:c.s∉U:=fun h=>hc' (by rw [eS'];simp [h])
    have:S.card=U.card+1:=by rw [eS,Finset.insert_eq_of_mem (by simp [haU]),Finset.card_insert_of_notMem hcU]
    omega
  . have hcU:c.s∈U:=by rw [eS',Finset.mem_insert] at hc';exact hc'.resolve_left fun e=>hfr (Qd _ _ (by rw [eS,← e];simp))
    have haU:a.s∉U:=fun h=>ha' (by rw [eS'];simp [h])
    have:S.card=U.card+1:=by rw [eS,Finset.insert_comm,Finset.insert_eq_of_mem (by simp [hcU]),Finset.card_insert_of_notMem haU]
    omega
  . have haU:a.s∈U:=by rw [eS',Finset.mem_insert] at ha';exact ha'.resolve_left fun e=>hfr (Qd _ _ (by rw [eS,← e];simp))
    have hcU:c.s∈U:=by rw [eS',Finset.mem_insert] at hc';exact hc'.resolve_left fun e=>hfr (Qd _ _ (by rw [eS,← e];simp))
    have:S.card=U.card:=by rw [eS,Finset.insert_eq_of_mem (by simp [haU]),Finset.insert_eq_of_mem hcU]
    omega
 subst hd
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
    dfc (Qa t) d' l (wst (Qa t) l v) x y=0:=by
  intro x y hu;unfold dfc;generalize Nat.land (sp (Qa t) l x.s) (wst (Qa t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_xor,Nat.testBit_and];cases h1':u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1':u.testBit i<;>simp_all
 cases h0:Nat.ble n e with
 | false =>
  rw [h0,Bool.cond_false] at hp
  have hgt:e < n:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hna:a.s∉S':=fun ha'=>by
    by_cases hc':c.s∈S'
    . have:=hcard_case.2.2 ha' hc';omega
    . have:=hcard_case.1 ha' hc';omega
  have hnc:c.s∉S':=fun hc'=>by have:=hcard_case.2.1 hna hc';omega
  have hda:dfc (Qa t) d' l (wst (Qa t) l v) a c=0:=filt fun i hi=>Q5 X hs.rep hb hl ha hna hi
  have hdc:dfc (Qa t) d' l (wst (Qa t) l v) c a=0:=filt fun i hi=>Q5 X hs.rep hb.symm hl hc hnc hi
  unfold modeF f0 at hp;simp only [bR,h0,Bool.cond_false,hda,hdc,show Nat.beq 0 0=true from rfl,Bool.cond_true] at hp
  rw [Zd X] at hp
  exact QM X hs hm hk rfl hb hl ha hc (fun ha' _=>absurd ha' hna) (fun _ hc'=>absurd hc' hnc) (fun ha' _=>absurd ha' hna) (by rwa [hda,hdc])
 | true =>
  rw [h0,Bool.cond_true] at hp
  have hnle:=Nat.le_of_ble_eq_true h0
  have heq:=he hnle
  cases h1:Nat.ble (Nat.succ n) e with
  | false =>
    rw [h1,Bool.cond_false] at hp
    have hne_eq:e=n:=by have:¬ n+1 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h1;simp at h1 };omega
    have hoa_oc:dfc (Qa t) d' l (wst (Qa t) l v) a c=0\/dfc (Qa t) d' l (wst (Qa t) l v) c a=0:=by
     by_cases q1:a.s∈S'
     . right;have q2:c.s∉S':=fun h=>by have:=hcard_case.2.2 q1 h;omega
       exact filt fun i hi=>Q5 X hs.rep hb.symm hl hc q2 hi
     . left;exact filt fun i hi=>Q5 X hs.rep hb hl ha q1 hi
    have hmid_f:midSA f m g z v a c (dfc (Qa t) d' l (wst (Qa t) l v) a c) (dfc (Qa t) d' l (wst (Qa t) l v) c a)
       (opW d' a c).s (opW d' a c).a (opW d' a c).b
       (Bool.not (avoid (uF l (wst (Qa t) l v) a) (eL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)))
       (Bool.not (avoid (uF l (wst (Qa t) l v) c) (eL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v))) false=false:=by
     unfold hPES f1 at hp;simp only [bR] at hp
     rcases hoa_oc with hda | hdc
     . rw [hda] at hp ⊢;simpa using hp
     . rw [hdc] at hp ⊢;cases Nat.beq (dfc (Qa t) d' l (wst (Qa t) l v) a c) 0<;>simpa using hp
    exact QM X hs hm hk rfl hb hl ha hc
     (fun q1 q2=>by rw [Bool.not_eq_true'];by_contra hc';rw [Bool.not_eq_false] at hc';have h1':=(JO X hs hm hk hb hl q2).1 hc';have:=hcard_case.1 q1 q2;omega)
     (fun q1 q2=>by rw [Bool.not_eq_true'];by_contra hc';rw [Bool.not_eq_false] at hc';have h1':=(JO X hs hm hk hb.symm hl q1).1 hc';have:=hcard_case.2.1 q1 q2;omega)
     (fun q1 q2=>by have:=hcard_case.2.2 q1 q2;omega) hmid_f
  | true =>
    rw [h1,Bool.cond_true] at hp
    have h1le:=Nat.le_of_ble_eq_true h1
    cases h2:Nat.ble (Nat.succ (Nat.succ n)) e with
    | false =>
     rw [h2,Bool.cond_false] at hp
     have he1:e=n+1:=by have:¬ n+2 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h2;simp at h2 };omega
     unfold hPS at hp
     exact QM X hs hm hk rfl hb hl ha hc
       (fun q1 q2=>by
        cases hc':avoid (uF l (wst (Qa t) l v) a) (tL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)
        . rfl
        . have h1':=(JO X hs hm hk hb hl q2).2 hc';have:=hcard_case.1 q1 q2;omega)
       (fun q1 q2=>by
        cases hc':avoid (uF l (wst (Qa t) l v) c) (tL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)
        . rfl
        . have h1':=(JO X hs hm hk hb.symm hl q1).2 hc';have:=hcard_case.2.1 q1 q2;omega)
       (fun q1 q2=>by
        cases hc':avoid (Nat.lor (uF l (wst (Qa t) l v) a) (uF l (wst (Qa t) l v) c)) (eL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)
        . rfl
        . have hpc:=pen_card X hs hm hk hb hl
          have hle_e:=JI l (wst (Qa t) l v) v a c
          rw [show uF l (wst (Qa t) l v) a ||| uF l (wst (Qa t) l v) c=Nat.lor (uF l (wst (Qa t) l v) a) (uF l (wst (Qa t) l v) c) from rfl,hc',Bool.cond_true] at hle_e
          have:=hcard_case.2.2 q1 q2;omega) hp
    | true =>
     rw [h2,Bool.cond_true] at hp
     have h2le:=Nat.le_of_ble_eq_true h2
     cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e with
     | false =>
       rw [h3,Bool.cond_false] at hp
       have he2:e=n+2:=by have:¬ n+3 ≤ e:=fun h=>by { rw [Nat.ble_eq_true_of_le h] at h3;simp at h3 };omega
       unfold hPTS at hp
       exact QM X hs hm hk rfl hb hl ha hc (fun _ _=>rfl) (fun _ _=>rfl)
        (fun q1 q2=>by
          cases hc':avoid (Nat.lor (uF l (wst (Qa t) l v) a) (uF l (wst (Qa t) l v) c)) (tL (flag false l (wst (Qa t) l v)) (uF l (wst (Qa t) l v)) v)
          . rfl
          . have hpc:=pen_card X hs hm hk hb hl
            have hle_t:=JJ l (wst (Qa t) l v) v a c
            rw [show uF l (wst (Qa t) l v) a ||| uF l (wst (Qa t) l v) c=Nat.lor (uF l (wst (Qa t) l v) a) (uF l (wst (Qa t) l v) c) from rfl,hc',Bool.cond_true] at hle_t
            have:=hcard_case.2.2 q1 q2;omega) hp
     | true =>
       rw [h3,Bool.cond_true] at hp
       have h3le:n+3 ≤ e:=Nat.le_of_ble_eq_true h3
       unfold modeF f2 at hp;rw [h0,h1,Bool.cond_true,Bool.cond_true,Zd X] at hp
       have hpn1:Nat.succ (Nat.pred n) ≤ e:=by show n - 1+1 ≤ e;omega
       have hpn2:Nat.succ (Nat.succ (Nat.pred n)) ≤ e:=by show n - 1+2 ≤ e;omega
       exact QM X hs hm hk rfl hb hl ha hc
        (fun _ _=>Nat.ble_eq_true_of_le hpn1) (fun _ _=>Nat.ble_eq_true_of_le hpn1)
        (fun _ _=>Nat.ble_eq_true_of_le hpn2) hp
lemma Kj {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
   (h:KU f l m g e n z (wst d l v) v a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false ∨
    KU f l m g e n z (wst d l v) v c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b=false) :
   ∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,(w.s=op d' a.s c.s/\w.r=0)\/w∈v:=by
 rcases h with h | h
 . obtain ⟨z',r,h1,h2,h3⟩:=Jl X hs hm hk hd hn hSe he hb hl ha hc h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv],by rw [e,YJ]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=Jl X hs hm hk hd hn hSe he hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,Qv,QD],by rw [e,YJ]⟩) id⟩
lemma KN {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:nodeS f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [nodeS_eq] at hp;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have sp:∀ H,go (pair H) (v.map (mkx d l (wst d l v)))=false →
     H a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false ∨
     H c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b=false :=
   fun H h1=>(hgo (pair H) _ h1 a c ha hc rfl rfl rfl).imp (fun h=>Q1 h d') (fun h=>Q1 h d')
 refine Kj X hs hm hk hd hn hSe he hb hl ha hc ?_;unfold KU
 cases h0:Nat.ble n e<;>simp only [h0,Bool.cond_false,Bool.cond_true] at hp ⊢
 . exact sp _ hp
 . cases h1:Nat.ble (Nat.succ n) e<;>simp only [h1,Bool.cond_false,Bool.cond_true] at hp ⊢
   . exact sp _ hp
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e<;>simp only [h2,Bool.cond_false,Bool.cond_true] at hp ⊢
     . exact sp _ hp
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>simp only [h3,Bool.cond_false,Bool.cond_true] at hp ⊢<;>exact sp _ hp
lemma Xi {R':ℕ->ℕ} {rk p:ℕ} {f:ℕ->ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hcod:∀ w∈v,w.r=R' w.s) (hp_le:p ≤ rkOf rk d' (R' x) (R' y))
   (hp:nodeKRS rk p f d l m g e n z v go=false) :
   ∃ z' r,f (rkOf rk d' (R' x) (R' y)) z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [Xj] at hp;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hr_eq:rkOf rk d' a.r c.r=rkOf rk d' (R' a.s) (R' c.s):=by rw [hcod a ha,hcod c hc]
 have sp:∀ {H:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool},go (pairKR rk p H) (v.map (mkx d l (wst d l v)))=false →
     H (rkOf rk d' (R' a.s) (R' c.s)) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false ∨
     H (rkOf rk d' (R' a.s) (R' c.s)) c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b=false:=by
   intro H h1;rcases hgo _ _ h1 a c ha hc rfl rfl rfl with h | h
   . have hg:=QX h (by rw [hr_eq];exact hp_le);rw [hr_eq] at hg;exact Or.inl hg
   . have hg:=QX h (by rw [Jm,hr_eq];exact hp_le);rw [Jm,hr_eq] at hg;exact Or.inr hg
 refine Kj X hs hm hk hd hn hSe he hb hl ha hc ?_;unfold KU
 cases h0:Nat.ble n e<;>simp only [h0,Bool.cond_false,Bool.cond_true] at hp ⊢
 . exact sp hp
 . cases h1:Nat.ble (Nat.succ n) e<;>simp only [h1,Bool.cond_false,Bool.cond_true] at hp ⊢
   . exact sp hp
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e<;>simp only [h2,Bool.cond_false,Bool.cond_true] at hp ⊢
     . exact sp hp
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>simp only [h3,Bool.cond_false,Bool.cond_true] at hp ⊢<;>exact sp hp
lemma KM {f:ℕ->ℕ->ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:nodeO f d l m g e n z v go=false) :
   ∃ z' r,f (op d' x y) (x+y) z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [nodeO_eq] at hp;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 let f':ℕ->List W->Bool:=f (op d' a.s c.s) (a.s+c.s)
 have hf1:(fun z' r=>stR (opW d' a c).s fun s'=>stR (Nat.add a.s c.s) fun p'=>f s' p' z' r)=f':=by funext z' r;simp only [Qt,Qv,f'];rfl
 have hf2:(fun z' r=>stR (opW d' c a).s fun s'=>stR (Nat.add c.s a.s) fun p'=>f s' p' z' r)=f':=by funext z' r;simp only [Qt,Qv,QD,f',show Nat.add c.s a.s=a.s+c.s from Nat.add_comm c.s a.s]
 have sp:∀ {H:(ℕ->List W->Bool)->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool},
     go (pair (fun a0 c0 da dc s0 x0 y0=>H (fun z' r=>stR s0 fun s'=>stR (Nat.add a0.s c0.s) fun p'=>f s' p' z' r) a0 c0 da dc s0 x0 y0)) (v.map (mkx d l (wst d l v)))=false →
     H f' a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false ∨
     H f' c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b=false:=by
   intro H h1;rcases hgo _ _ h1 a c ha hc rfl rfl rfl with h | h
   . have h':=Q1 h d';rw [hf1] at h';exact Or.inl h'
   . have h':=Q1 h d';rw [hf2] at h';exact Or.inr h'
 have hmode:modeF n e (ZE f m g e (Nat.pred n) z v) =
     fun a0 c0 da dc s0 x0 y0=>modeF n e (mid (fun z' r=>stR s0 fun s'=>stR (Nat.add a0.s c0.s) fun p'=>f s' p' z' r) m g e (Nat.pred n) z v) a0 c0 da dc s0 x0 y0:=by
   funext a0 c0 da dc s0 x0 y0;unfold modeF ZE f0 f1;cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>cases Nat.beq da 0<;>cases Nat.beq dc 0<;>rfl
 refine Kj X hs hm hk hd hn hSe he hb hl ha hc ?_;unfold KU
 cases h0:Nat.ble n e<;>simp only [h0,Bool.cond_false,Bool.cond_true] at hp ⊢
 . rw [hmode] at hp;exact sp (H:=fun g'=>modeF n e (mid g' m g e (Nat.pred n) z v)) hp
 . cases h1:Nat.ble (Nat.succ n) e<;>simp only [h1,Bool.cond_false,Bool.cond_true] at hp ⊢
   . exact sp (H:=fun g'=>hPES g' l m g e n z (wst d l v) v) hp
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e<;>simp only [h2,Bool.cond_false,Bool.cond_true] at hp ⊢
     . exact sp (H:=fun g'=>hPS g' l m g e n z (wst d l v) v) hp
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>simp only [h3,Bool.cond_false,Bool.cond_true] at hp ⊢
       . exact sp (H:=fun g'=>hPTS g' l m g e n z (wst d l v) v) hp
       . rw [hmode] at hp;exact sp (H:=fun g'=>modeF n e (mid g' m g e (Nat.pred n) z v)) hp
lemma StOk.frzBS {k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,b,h1,h2,?_⟩
 rw [h3];exact Qm fun j _=>by rw [frz_cnt]
lemma Yx {k k' z:ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) 1 z v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') :
   Nat.beq (Nat.land a.s (Nat.xor l (cov false l v))) 0=true ∧
   Nat.beq (Nat.land (Nat.shiftRight a.s NN) (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have hcov_sub:∀ i,l.testBit i=false->(cov false l v).testBit i=false:=fun i hli=>by
   by_contra hc;obtain ⟨w,_,hw⟩:=(Qu false l i v).1 (by simpa using hc)
   rw [Qi,hli] at hw;simp at hw
 have hms:∀ i,(Nat.xor l (cov false l v)).testBit i=true->a.s.testBit i=false/\a.s.testBit (NN+i)=true:=by
   intro i hi
   rw [nx,Nat.testBit_xor] at hi
   have hli:l.testBit i=true:=by
     cases h:l.testBit i
     . rw [h,hcov_sub i h] at hi;simp at hi
     . rfl
   have hc0:(cov false l v).testBit i=false:=by rw [hli] at hi;simpa using hi
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   have hs1':sepb NN false w i=true:=by simpa [Qa] using hs1
   have hsub:=hb.sub.2 hw;simp only [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   . simp only [sepb,Bool.cond_false,Nat.testBit_xor,m1,m2,Bool.xor_true] at hs1'
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp_all
   . obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hwS
     have h1:(cov false l v).testBit i=true:=(Qu false l i v).2 ⟨w',hw',by rw [Qi,hli,hs1'];rfl⟩
     rw [h1] at hc0;simp at hc0
 constructor
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro i
   simp only [nl,Nat.testBit_and,Nat.zero_testBit]
   cases hm':(Nat.xor l (cov false l v)).testBit i with
   | false=>simp
   | true=>simp [(hms i hm').1]
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro i
   simp only [nl,nsr,Nat.testBit_and,Nat.testBit_shiftRight]
   cases hm':(Nat.xor l (cov false l v)).testBit i with
   | false=>simp
   | true=>simp [(hms i hm').2]
lemma KO {f:ℕ->ℕ->List W->Bool} {e n z k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) 1 z v S) (hm:Min R m T (k'+1) 1 S) (hk:k' ≤ k) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') (ha:a∈v)
   (hp:nots0 f l m g e n z v=false) :
   ∃ z' r,f (a.s ^^^ m) z' r=false/\StOk P T l k 0 z' r S'/\∀ w∈r,w=notW m a\/w∈frz v:=by
 subst hn
 have hsF:=StOk.frzBS X hs
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hcardS':v.length ≤ S'.card:=by
   obtain ⟨U,rfl,rfl⟩:=hb
   have hfr':a.s ^^^ m∉U:=fun h=>hfr (Qd _ _ (by simp [h]))
   have h1:=hs.rep.card;have h2:=Finset.card_insert_le a.s U
   rw [Finset.card_insert_of_notMem hfr'];omega
 have hle:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
 change (Bool.rec (motive:=fun _=>Bool) false (nots0L f l m g e v.length z (Nat.xor l (cov false l v)) (wst false l v) (frz v) v) (Nat.ble v.length e):Bool)=false at hp
 rw [bR,hle,Bool.cond_true] at hp
 obtain ⟨hc1,hc2⟩:=Yx X hs hb hl
 let aF:W:=⟨a.s,a.a,a.b,a.c,3⟩
 have haF:aF∈frz v:=mem_frz ha
 have hfa:∀ w∈frz v,w.s≠(notW m aF).s:=fun w hw e=>hfr (by
   change a.s ^^^ m∈_;have:w.s=a.s ^^^ m:=e;rw [← this];exact Qd _ _ (by simpa using hsF.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=JG (notW m aF) (frz v) hfa
 have h:=Kb hp ha hc1 hc2
 change ins (notW m aF) (frz v) _=false at h
 rw [hins] at h
 have hl0:r0.length=v.length+1:=by rw [hr0.length_eq,List.length_cons,frz_len]
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>hfa w hw,hsF.rep.1⟩
 have har:aF∈r0:=hr0.symm.subset (by simp [haF])
 have hmem:∀ w∈r0,w=notW m a\/w∈frz v:=fun w hw=>by simpa [aF,notW] using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=Yr X (a:=aF) hsF hm hk hb hl haF (ka:=true) (by simp [aF,q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:child (f (a.s ^^^ m)) g (fun h=>h r0) (z - a.c)=false:=by
    revert h;simp only [Bool.cond_true];cases child (f (a.s ^^^ m)) g (fun h=>h r0) (z - a.c)<;>simp
   exact ⟨_,_,Qh X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hu0:Nat.beq (Nat.land (sp false l a.s) (wst false l v)) 0=true:=by
    rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.zero_testBit]
    by_contra hc
    have hbi:(Nat.land (sp false l a.s) (wst false l v)).testBit i=true:=by simpa using hc
    obtain ⟨hli,ha_sep,ha_uq⟩:=JX hs.rep ha hbi
    obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
    obtain ⟨w,hw,hws⟩:=hl.cov m1 m2 t1 t2
    have hws':sepb NN false w i=true:=by simpa [Qa] using hws
    have hsub:=hb.sub.2 hw;simp only [Finset.mem_insert] at hsub
    rcases hsub with rfl | hwS
    . revert ha_sep hws';simp [sepb,m1,m2];cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>simp
    . have hne:w≠a.s:=fun e=>q1 (e ▸ hw)
      rw [ha_uq w hwS hne] at hws';simp at hws'
   rw [hu0,Bool.cond_true] at h
   have hrm:rm a.s a.s r0 (f (a.s ^^^ m) z)=false:=by revert h;cases rm a.s a.s r0 (f (a.s ^^^ m) z)<;>simp
   have hperm:(aF :: r0.filter (fun w=>!(Nat.beq w.s aF.s||Nat.beq w.s aF.s))).Perm (notW m aF :: frz v):=by
    rw [J9];exact (Qj hnd har).trans hr0
   have hst:=Yr X (a:=aF) hsF hm hk hb hl haF (ka:=false) (by simp [aF,q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   rw [Zl] at hrm
   exact ⟨_,_,hrm,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
omit X in
lemma bi_comm {R:ℕ->ℕ} {m T k1 t:ℕ} {d1 d2:Bool} {a b x y:ℕ} {S S1 S2:Finset ℕ}
   (hb1:Bi R d1 a b S S1) (hb2:Bi R d2 x y S1 S2) (hl2:Live R m T k1 t S2)
   (hm:NoShort m T (k1+2) t (C m S)) (hx:x≠op d1 a b) (hy:y≠op d1 a b) :
   ∃ S1',Bi R d2 x y S S1'/\Live R m T (k1+1) t S1':=by
 have hl1:Live R m T (k1+1) t S1:=hb2.live hl2
 have hfr:=hb1.fresh hl1 hm
 obtain ⟨hab,U,eS,eS1,hal1⟩:=hb1
 obtain ⟨hxy,V,eS1',eS2,hal2⟩:=hb2
 have hfU:op d1 a b∉U:=fun h=>hfr (Qd _ _ (by rw [eS];simp [h]))
 have hmV:op d1 a b∈V:=by
   have:op d1 a b∈insert x (insert y V):=by rw [← eS1',eS1];simp
   simp at this;rcases this with h | h | h
   . exact absurd h.symm hx
   . exact absurd h.symm hy
   . exact h
 have eU:U=insert x (insert y (V.erase (op d1 a b))):=by
   ext z;by_cases hz:z=op d1 a b
   . subst hz;simp [hfU,Ne.symm hx,Ne.symm hy]
   . have:z∈insert (op d1 a b) U↔z∈insert x (insert y V):=by rw [← eS1,eS1']
     simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
     exact this
 refine ⟨insert a (insert b (insert (op d2 x y) (V.erase (op d1 a b)))),
   ⟨hxy,insert a (insert b (V.erase (op d1 a b))),?_,?_,hal2⟩,.bi hab hal1 ?_⟩
 . rw [eS,eU];ext z;simp only [Finset.mem_insert];constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
 . ext z;simp only [Finset.mem_insert];constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
 . have:insert (op d1 a b) (insert (op d2 x y) (V.erase (op d1 a b)))=S2:=by rw [eS2,Finset.insert_comm,Finset.insert_erase hmV]
   rw [this];exact hl2
def MinK (R:ℕ->ℕ) (m T lo lk k t:ℕ) (S:Finset ℕ):Prop :=
 Min R m T k t S ∧
 ∀ {k0 d x y S1},k=k0+1->Bi R d x y S S1->Live R m T k0 t S1->(x=lo\/y=lo\/lk ≤ x+y)
omit X in
lemma QW {R:ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):MinK R m T 0 0 k t S :=
 ⟨h,fun _ _ _=>Or.inr (Or.inr (Nat.zero_le _))⟩
omit X in
lemma JH {R:ℕ->ℕ} {m T k0 t:ℕ} {S:Finset ℕ} (hm:NoShort m T (k0+1) t (C m S))
  (hex:∃ d a b S1,Bi R d a b S S1/\Live R m T k0 t S1) :
  ∃ d a b S1,Bi R d a b S S1/\Live R m T k0 t S1/\MinK R m T (op d a b) (a+b) k0 t S1:=by
 classical
 have hexP:∃ p,∃ d a b S1,a+b=p/\Bi R d a b S S1/\Live R m T k0 t S1:=by
  obtain ⟨d,a,b,S1,hb,hl⟩:=hex;exact ⟨a+b,d,a,b,S1,rfl,hb,hl⟩
 obtain ⟨d,a,b,S1,hp,hb,hl⟩:=Nat.find_spec hexP
 refine ⟨d,a,b,S1,hb,hl,hb.min hl hm,fun {k1 d2 x y S2} hk1 hb2 hl2=>?_⟩
 by_cases hx:x=op d a b
 . exact Or.inl hx
 by_cases hy:y=op d a b
 . exact Or.inr (Or.inl hy)
 right;right;subst hk1
 obtain ⟨S1',hb2',hl2'⟩:=bi_comm hb hb2 hl2 hm hx hy
 have hle:=Nat.find_min' hexP ⟨d2,x,y,S1',rfl,hb2',hl2'⟩
 omega
lemma Zw {R:ℕ->ℕ} (hR:RR R) {F:ℕ->ℕ->ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t lo lk z:ℕ) (v:List W) (S:Finset ℕ),
    F k t lo lk z v=false->StOk P T l k t z v S->Cod R' v->∀ k' ≤ k,¬ MinK R' m T lo lk k' t S)
   {k t lo lk z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:Cod R v) (hlen:2 ≤ v.length)
   (h:mvK F l m g k t lo lk z v y=false) :
   ∀ k' ≤ k,MinK R m T lo lk k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hmK hy
 have hm:=hmK.1
 obtain ⟨hA,hN0,hN⟩:=mvK_false F l m g k t lo lk z v y h
 have hcard:=hs.rep.card
 have codB:∀ {R':ℕ->ℕ} {v r:List W} {o:ℕ},Cod R' v->(∀ w∈r,(w.s=o/\w.r=0)\/w∈v)->Cod R' r:=by
   intro R' v r o hv hr w hw;rcases hr w hw with ⟨_,h⟩ | h;exact Or.inl h;exact hv w h
 have codU:∀ {R':ℕ->ℕ} {v r:List W} {a:W},Cod R' v->(∀ w∈r,w=notW m a\/w∈v)->Cod R' r:=by
   intro R' v r o hv hr w hw;rcases hr w hw with h | h;exact Or.inl (by rw [h];rfl);exact hv w h
 have hnoBi:∀ {k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
   intro k0 d0 a0 b0 S10 hk' hb0 hl0
   subst hk'
   obtain ⟨d,a,b,S1,hb,hl,hmK1⟩:=JH hm.2 ⟨d0,a0,b0,S10,hb0,hl0⟩
   have hok:=hmK.2 rfl hb hl
   obtain ⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=KM X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) (JV hy) hb hl (fun h xs hp a' c' ha hc hax hcy hxs=>by
    subst hxs
    refine Yz hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_ (by simp only [mkx,hax,hcy];exact hok)
    . intro e;have:a'.s=c'.s:=congrArg L_meta_89179.X.s e;exact hb.1 (by rw [← hax,← hcy,this])
    . by_contra hc';push Not at hc';obtain ⟨_,U,_,_,hal⟩:=hb
      have h1:a'.r=R a'.s:=(hcod a' ha).resolve_left hc'.1
      have h2:c'.r=R c'.s:=(hcod c' hc).resolve_left hc'.2
      rw [← hax,← hcy] at hal;exact hR _ _ _ (by rw [← h1];exact hc'.1) (by rw [← h2];exact hc'.2) hal) hA
   exact hF hR _ _ _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) hmK1
 rcases Z7 k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩ | ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . exact hnoBi rfl hb hl
 . obtain ⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl
   cases t0 with
   | zero =>
    classical
    let R1:ℕ->ℕ:=fun x=>if x∈S then 3 else 0
    have hR1:RR R1:=by
      intro d' x y hx hy hal
      have hx':x∈S:=by by_contra h';simp [R1,h'] at hx
      have hy':y∈S:=by by_contra h';simp [R1,h'] at hy
      simp only [Al,R1,if_pos hx',if_pos hy'] at hal;cases d'<;>simp at hal
    have hR1_2:∀ d' x y,(R1 x=0\/R1 y=0)->Al R1 d' x y:=by
      intro d' x y hxy;unfold Al;rcases hxy with h | h<;>rw [h]<;>cases d'<;>simp
    have hmW1:NoShort m T (k0+1) 0 (C m ({x | R1 x≠0}∪(S1:Set ℕ))):=by
      intro q u hu' hq hsol
      refine hm.2 (q+1) (u+1) (by omega) (by split_ifs at hq ⊢<;>omega) (.un (a:=a) (Qd _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
      rintro x ((hx | hx) | hx)
      . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
        exact Or.inr (Or.inl hxS)
      . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
        rcases hsub with rfl | hsub;exact Or.inl rfl;exact Or.inr (Or.inl hsub)
      . exact Or.inr (Or.inr hx)
    rcases frontR hR1_2 hl1 hmW1 with hl1' | ⟨k1,d',x,y,S1',hk1,hx,hy',⟨hxy,V,e1,rfl,hal'⟩,hl'⟩
    . cases hl1' with
      | @bi _ _ d1 u1 u2 U1 hu12 hal1 hl2' =>
        have hmin1_ns:=(hu.min hl1 hm.2).2
        obtain ⟨d_m,u1_m,u2_m,S2_m,hb_m,hl2_m,hmK2⟩:=JH hmin1_ns ⟨d1,u1,u2,insert (op d1 u1 u2) U1,⟨hu12,U1,rfl,rfl,hal1⟩,hl2'⟩
        have hfa:a ^^^ m∉S:=fun h=>hu.fresh hl1 hm.2 (Qd _ _ (by simpa using h))
        have hor:u1_m∉S\/u2_m∉S:=by
          by_contra hc;push Not at hc;obtain ⟨_,_,_,_,hal_m⟩:=hb_m
          exact hR1 d_m u1_m u2_m (by simp [R1,hc.1]) (by simp [R1,hc.2]) hal_m
        have hu1_in:u1_m∈insert (a ^^^ m) S:=hu.sub.2 hb_m.sub.1
        have hu2_in:u2_m∈insert (a ^^^ m) S:=hu.sub.2 hb_m.sub.2.1
        obtain ⟨c1,hb1,hmK2'⟩:∃ c1,Bi R1 d_m (a ^^^ m) c1 (insert u1 (insert u2 U1)) S2_m/\MinK R1 m T (op d_m (a ^^^ m) c1) ((a ^^^ m)+c1) k0 0 S2_m:=by
          rcases hor with h1 | h2
          . have eu:u1_m=a ^^^ m:=by simp [h1] at hu1_in;exact hu1_in
            subst eu;exact ⟨u2_m,hb_m,hmK2⟩
          . have eu:u2_m=a ^^^ m:=by simp [h2] at hu2_in;exact hu2_in
            subst eu;exact ⟨u1_m,hb_m.symm,by rw [QD,Nat.add_comm];exact hmK2⟩
        obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1
        have h2:=hN0 rfl
        obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=KO X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa h2
        have hm1:Min R1 m T (k0+1) 0 (insert u1 (insert u2 U1)):=⟨hb1.live hl2_m,hmin1_ns⟩
        obtain ⟨y1,hF1,hy1⟩:=tstCore_sound X hst1 hm1 (by omega)
        have hf2:=(hF1 _).symm.trans hf1
        have hcodF:Cod R1 (frz v):=by
          intro w hw;right;obtain ⟨w0,hw0,rfl⟩:=YY hw
          have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩;simp [R1,hws]
        obtain ⟨z',r,hf,hst,hmem⟩:=KM X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl2_m hy1) (JV hy1) hb1 hl2_m (fun h xs hp a' c' ha hc hax hcy hxs=>by
          subst hxs
          exact Or.inl (Jw hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
        exact hF hR1 _ _ _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) hmK2'
    . have hfS:a ^^^ m∉S:=fun h=>hu.fresh hl1 hm.2 (Qd _ _ (by simpa using h))
      obtain ⟨U,eS,eS1⟩:=hu
      have hfU:a ^^^ m∉U:=fun h=>hfS (by rw [eS];simp [h])
      have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
      have hyS:y∈S:=by by_contra h';simp [R1,h'] at hy'
      have nx:x≠a ^^^ m:=fun e=>hfS (e ▸ hxS)
      have ny:y≠a ^^^ m:=fun e=>hfS (e ▸ hyS)
      have hmV:a ^^^ m∈V:=by
        have:a ^^^ m∈insert x (insert y V):=by rw [← e1,eS1];simp
        simp at this;rcases this with h | h | h
        . exact absurd h.symm nx
        . exact absurd h.symm ny
        . exact h
      have eU:U=insert x (insert y (V.erase (a ^^^ m))):=by
        ext z;by_cases hz:z=a ^^^ m
        . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
        . have:z∈insert (a ^^^ m) U↔z∈insert x (insert y V):=by rw [← eS1,e1]
          simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
      have hbC:Bi R d' x y S (insert a (insert (op d' x y) (V.erase (a ^^^ m)))):=by
        refine ⟨hxy,insert a (V.erase (a ^^^ m)),?_,?_,hal'⟩
        . rw [eS,eU];ext z;simp only [Finset.mem_insert];tauto
        . ext z;simp only [Finset.mem_insert];tauto
      have hlC:Live R m T (k1+1) 1 (insert a (insert (op d' x y) (V.erase (a ^^^ m)))):=by
        refine .un ?_
        have:insert (a ^^^ m) (insert (op d' x y) (V.erase (a ^^^ m)))=insert (op d' x y) V:=by rw [Finset.insert_comm,Finset.insert_erase hmV]
        rw [this];exact hl'
      exact hnoBi (by omega) hbC hlC
   | succ t0' =>
    obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1
    have h2:=hN t0' rfl
    obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=QF X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1:=hu.min hl1 hm.2
    have hf1:=cv_ok X hst1 hl1 hf1
    obtain ⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega)
    have hf1:=(hF1 _).symm.trans hf1
    beta_reduce at hf1;rw [Bool.cond_eq_ite] at hf1;split_ifs at hf1 with hf2;rw [Bool.not_eq_true] at hf2
    obtain ⟨z',r,hf,hst,hmem⟩:=KN X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) (JV hy1) hb hl (fun h xs hp a' c' ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (Jw hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw [← hcy,← e];rfl)))) hf2
    exact hF hR _ _ _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (QW (hb.min hl hm1.2))
 . obtain ⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1
   have h2:=hN t0 rfl
   obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=QF X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
   have hm1:=hu.min hl2 hm.2
   have hf1:=cv_ok X hst1 hl2 hf1
   obtain ⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega)
   have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1;rw [Bool.cond_eq_ite] at hf1;split_ifs at hf1 with hf2
   obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
   obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=QF X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
   have hm2:=hu'.min hl1 hm1.2
   have hf3:=cv_ok X hst2 hl1 hf3
   obtain ⟨y2,hF3,hy2⟩:=tst_sound X hst2 hm2 (by omega)
   have hf3:=(hF3 _).symm.trans hf3;beta_reduce at hf3
   obtain ⟨z',r,hf,hst,hmem⟩:=KN X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) (JV hy2) hb hl (fun h xs hp a' c' ha hc hax hcy hxs=>by
    subst hxs
    exact Or.inl (Zi hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF hR _ _ _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (QW (hb.min hl hm2.2))
theorem ZD:∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t lo lk z:ℕ) (v:List W) (S:Finset ℕ),
  lookK l m g fuel k t lo lk z v=false->StOk P T l k t z v S->Cod R v->∀ k' ≤ k,¬ MinK R m T lo lk k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t lo lk z v S h;simp [lookK] at h
 | succ fuel ih =>
  intro R hR k t lo lk z v S h hs hcod k' hk hmK
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mvK (lookK l m g fuel) l m g k t lo lk z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,QQ] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tst_sound X hs hmK.1 hk
   have hy:=(hFy _).symm.trans h;beta_reduce at hy
   exact Zw X hR (fun hR'=>ih hR') hs hcod hlen hy k' hk hmK hyk
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma QS {rk:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->ℕ->List W->Bool} (hF:∀ (p k t z:ℕ) (v:List W) (S:Finset ℕ),f p k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s)->∀ k' ≤ k,LiveGe R rk p m T k' t S->NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))->False) {p k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀ w∈v,w.r=R w.s) (hlen:2 ≤ v.length) {k':ℕ} (hk:k' ≤ k) (hl:LiveGe R rk p m T k' t S) (hmW:NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S)) (h2:mvK (lookK l m g K) l m g k t 0 0 z v y=false) (h1:∀ a∈v,∀ c∈v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool,nodeKRS rk p (fun p'=>f p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v go=false/\∀ h,go h (v.map (mkx (Qa t) l (wst (Qa t) l v)))=false->h (mkx (Qa t) l (wst (Qa t) l v) a) (mkx (Qa t) l (wst (Qa t) l v) c)=false\/h (mkx (Qa t) l (wst (Qa t) l v) c) (mkx (Qa t) l (wst (Qa t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl.toLive,hmW.mono (Qw Set.subset_union_right)⟩
 have hcard:=hs.rep.card
 rcases Z8 hR hR2 hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hpab,hb,hl1⟩
 . exact Zw X hR (fun hR'=>ZD X K hR') hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk (QW ⟨hlR,hmin.2⟩) (hy.imp id fun ⟨q1,q2,q3⟩=>⟨q1,q2,NK.toR q3⟩)
 . obtain ⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1
   obtain ⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
   obtain ⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa];exact ha) (by rw [hcod wb hwb];exact hb')
   obtain ⟨z',r,hf,hst,hmem⟩:=Xi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toLive hy) (JV hy) hb hl1.toLive (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw [hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hcod hpab hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 t le_rfl (by simp) (hl1.toLive.steps.widen fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
     rcases hx' with rfl | hx'
     . exact Or.inl (Or.inl hne)
     . exact Or.inl (Or.inr hx')
   refine hF (rkOf rk d (R wa.s) (R wb.s)) _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   . intro w hw;rcases hmem w hw with ⟨e1,e2⟩ | h;rw [e1,e2,hfr];exact hcod w h
   . intro q u hu hq hs'
     refine hmW (q+1) u hu (by split_ifs at hq ⊢<;>omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx | hx) | hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
theorem Q6 {rk:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel p k t z:ℕ) (v:List W) (S:Finset ℕ),look1 rk l m g K fuel p k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s)->∀ k' ≤ k,LiveGe R rk p m T k' t S->NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel;induction fuel with
 | zero=>intro p k t z v S h;simp [look1] at h
 | succ fuel ih =>
  intro p k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mvK (lookK l m g K) l m g k t 0 0 z v y) true
    (nodeKRS rk p (fun p'=>look1 rk l m g K fuel p' (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,QQ] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toLive,hmW.mono (Qw Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk
   have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain ⟨hy1,hy2⟩:=QJ X hy
   refine QS X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
   exact Zx hp (QL (List.mem_map_of_mem ha) har) (QL (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_89179.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq ph 1)) true
   (nodeKRS Qr 0 (fun p'=>look1 Qr l m g K K p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def Jf (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma Jx (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)} (hM:mFull M=true) (h:∀ p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀ w∈v,w.r=R w.s) {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))):False:=by
 simp only [mFull,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀ p∈M,2 ≤ v.length/\tst (Qa t) l (k+1 - t) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq p.2 1)) true
    (nodeKRS Qr 0 (fun p'=>look1 Qr l m g K K p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp
   have h:=h p hp
   change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq p.2 1)) true
    (nodeKRS Qr 0 (fun p'=>look1 Qr l m g K K p' (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw [bR,QQ] at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw [h0] at h;simp at h
   | false =>
    rw [h0,cond_false] at h
    refine ⟨?_,h⟩
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (Qw Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk
 have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine QS X hR hR2 (rk:=Qr) (K:=K) (f:=look1 Qr l m g K K) (Q6 X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk (hl.toGe0 R Qr) hmW hyk ?_ ?_
 . have:=(QJ X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro a ha c hc hne har hcr
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide))
   rw [<- hb_mod] at hpb
   refine ⟨_,(QJ X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=Jv hp
   have:Std.Symm (fun a b:L_meta_89179.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
    ⟨fun a b h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
    (QL (List.mem_map_of_mem ha) har) (QL (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_89179.X.s e)) hpb
end sound
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl P m (rawL E)) (fun v=>stR l fun l=>stR m fun m=>stR g fun g=>stR B fun B=>stR p fun p =>
   anySub (pos t) l v 0 (fun r=>Jf l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumNoShort {Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ} (hp:pOk Z Q=true) (hL:L ≤ 15) (hk:k < L) (hI:∀ e∈Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z) (hl:Live Z0 (mz Z) (tz Z) k t S) (lower:NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z))) (M:List (ℕ × ℕ)) (hMf:mFull M=true) (hchk:∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 classical
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e∈([]:List (ℕ × ℕ)),e∈six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (Qw hSW)⟩
 have hbd:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  obtain ⟨w,_,rfl⟩:=hSW hx
  rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj:∀ e∈Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e∈Q,∀ q u,u ≤ t->q < e.2+u →
    ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q u hu hq hs
  have h3:=(hproj e he).1
  rw [QG h3] at hs
  exact hI e he q u hu hq (hs.widen (Qw (Kp h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr [] Z=0\/pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=J4 (PZ Q) (mz Z) (rawL [])
 set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:=by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
  refine ⟨hnd,Finset.ext fun x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀ w∈v,WOk (PZ Q) w:=by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact Y8 _ _ _
 have hcod:∀ w∈v,w.r=RZ [] Z w.s:=by
  intro w hw;obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);rfl
 have hgood:∀ w∈v,Good (lz Z) w.s:=by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact JS (Zk hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1)∈Q:=by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
  refine ⟨fun i hi=>Jz Z i hi,fun j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,QG h3.1];exact h3
  . rw [KP,List.length_map,hPlen]
    refine Qm fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
  intro j hj q u hu hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have memj:j < Q.length:=by simpa [PZ] using hj
  have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq
  rw [eqj] at hq
  rw [e1]
  exact hno _ e2 q u hu (by omega)
 have hle:=QE X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v S:=by
  refine ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
  rw [ZW hwok,pk16,QP]
  intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
  intro i hli
  right
  rw [Qu]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=Jz Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [Qi,hli,QQ,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr [] Z) v=true:=ZS (hpw.imp id fun h=>hrep.mem.1 h)
 have all:∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v=false:=by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,Jc,Qt,Qs] at h2
  have h3:=QT (by simp) h2 v hsub hcov
  simp only [Jf,bR,hhas,hble,Bool.cond_true] at h3
  exact Qh X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine Jx X (RZ_R [] Z) (Kq [] Z) hMf all hst hcod (by omega) hl ?_
 intro q u hu hq hs
 rw [Jb] at hs
 refine lower q u hu hq (hs.widen ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
lemma rejectMinimum {Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ} (hp:pOk Z Q=true) (hL:L ≤ 15) (hk:k < L) (hI:∀ e∈Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z) (hl:Live Z0 (mz Z) (tz Z) k t S) (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z))) (M:List (ℕ × ℕ)) (hMf:mFull M=true) (hchk:∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False :=
 rejectMinimumNoShort hp hL hk hI hSW hl (NoShort.of_noSol lower) M hMf hchk
end BinarySearch
def gradedRow (t:ℕ) (e:ℕ × ℕ):ℕ × ℕ:=(e.1,e.2+1-t)
def HasGrade (t:ℕ) (g:ℕ × ℕ):Prop :=
 ∀ q u,u ≤ t->q < g.2+u->¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma Yb {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z) (no:∀ S:Finset ℕ,(S:Set ℕ)⊆WZ [] z->Live Z0 (mz z) (tz z) h t S->False):HasGrade t (gradedRow t (z,h)):=by
 intro q u hu hq steps
 change q < h+1-t+u at hq
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 have huq:=steps.signCount
 by_cases cap:t ≤ h+1
 . obtain ⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.liveCount
   have hlow:h ≤ k:=by
     by_contra short
     exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:=by omega
   have ev:v=t:=by omega
   subst k v
   have hm:Min Z0 (mz z) (tz z) h t S:=by
     refine ⟨hl,NoShort.of_noSol fun j hj hs=>floor j hj (hs.mono le_rfl ?_)⟩
     rintro x (hx | hx)
     . exact hS hx
     . exact Or.inr hx
   have hbd:∀ x∈S,x&&&mz z=x:=by
     intro x hx
     rcases hS hx with ⟨w,_,rfl⟩ | c
     . rw [Nat.and_assoc,Nat.and_self]
     . simp at c;rcases c with rfl | rfl<;>simp
   obtain ⟨ha,hb⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
   apply no S _ hl
   intro x hx
   rcases hS hx with h | c
   . exact h
   . simp at c;rcases c with rfl | rfl
     . exact absurd hx ha
     . exact absurd hx hb
 . omega
lemma YH {z h t:ℕ} (floor:Imp [] z h):HasGrade t (z,h-t):=by
 intro q u hu hq st
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
 change q < h-t+u at hq
 have huq:=st.signCount
 obtain ⟨k,v,S,hk,_,_,hS,hl⟩:=st.liveCount
 exact floor k (by omega) (hl.sol.mono le_rfl hS)
lemma HasGrade.mono {t z g1 g2:ℕ} (h:HasGrade t (z,g2)) (hle:g1 ≤ g2):HasGrade t (z,g1) :=
 fun q u hu hq st=>h q u hu (by omega) st
lemma Zs {z h:ℕ} (floor:Imp [] z h):HasGrade 0 (z,h) :=
 fun q u hu hq st=>floor q (by omega) st.sol
noncomputable def Jd (t:ℕ) (Q:List (ℕ × ℕ)) (z g:ℕ):Bool :=
 pOk z Q&&decide (g+t ≤ 15)&&decide (1 ≤ g)&&!BinarySearch.chk [] Q z (g - 1+t) t FF 1
lemma gradeStep {z g t:ℕ} {Q:List (ℕ × ℕ)} (ht:1 ≤ t) (hprev:HasGrade (t - 1) (z,g)) (hcur:HasGrade t (z,g - 1)) (hQ:∀ e∈Q,HasGrade t e) (htest:Jd t Q z g=true):HasGrade t (z,g):=by
 simp only [Jd,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at htest
 obtain ⟨⟨⟨hp,hlim⟩,hg1⟩,hchk⟩:=htest
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 intro q u hu hq st
 by_cases hut:u < t
 . exact hprev q u (by omega) hq st
 . have hue:u=t:=by omega
   subst u
   by_cases hql:q < g - 1+t
   . exact hcur q t le_rfl hql st
   . have hqe:q=g - 1+t:=by omega
     subst q
     obtain ⟨k,v,S,hk,hv,hkv,hS,hl⟩:=st.liveCount
     by_cases hvt:v < t
     . exact hprev k v (by omega) (by omega) (hl.steps.widen hS)
     . have hve:v=t:=by omega
       subst v
       by_cases hkl:k < g - 1+t
       . exact hcur k t le_rfl hkl (hl.steps.widen hS)
       . have hke:k=g - 1+t:=by omega
         subst k
         have hns:NoShort (mz z) (tz z) (g - 1+t) t (C (mz z) (WZ [] z)):=by
          intro q' u' hu' hq' st'
          by_cases hlt:u' < t
          . rw [if_pos hlt] at hq';exact hprev q' u' (by omega) (by omega) st'
          . rw [if_neg hlt] at hq';exact hcur q' t le_rfl (by omega) (by rwa [show u'=t by omega] at st')
         have hCS:C (mz z) (S:Set ℕ)⊆C (mz z) (WZ [] z):=by
          rintro x (hx | hx);exact hS hx;exact Or.inr hx
         have hm:Min Z0 (mz z) (tz z) (g - 1+t) t S:=⟨hl,hns.mono hCS⟩
         have hbd:∀ x∈S,x&&&mz z=x:=by
          intro x hx
          rcases hS hx with ⟨w,_,rfl⟩ | c
          . rw [Nat.and_assoc,Nat.and_self]
          . simp at c;rcases c with rfl | rfl<;>simp
         obtain ⟨ha,hb⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) (nb p0) (nb p1) hbd
         have hSW:(S:Set ℕ)⊆WZ [] z:=by
          intro x hx
          rcases hS hx with h | c
          . exact h
          . simp at c;rcases c with rfl | rfl
            . exact absurd hx ha
            . exact absurd hx hb
         refine BinarySearch.rejectMinimumNoShort (Q:=Q) (L:=g+t) hp hlim (by omega) hQ hSW hl hns [(FF,1)] QA ?_
         intro p hpM;simp only [List.mem_singleton] at hpM;subst hpM
         simpa [show g+t - 1=g - 1+t by omega] using hchk
noncomputable def QR (t:ℕ) (Q:List (ℕ × ℕ)) (z:ℕ):ℕ->ℕ->Bool
 | _,0=>true
 | g,k+1=>Jd t Q z (g+1)&&QR t Q z (g+1) k
lemma gradeLift {z t:ℕ} {Q:List (ℕ × ℕ)} (ht:1 ≤ t) (hQ:∀ e∈Q,HasGrade t e):∀ (k g:ℕ),HasGrade (t - 1) (z,g+k)->HasGrade t (z,g) → QR t Q z g k=true->HasGrade t (z,g+k):=by
 intro k
 induction k with
 | zero=>intro g _ hcur _;simpa using hcur
 | succ k ih =>
  intro g hprev hcur htest
  simp only [QR,Bool.and_eq_true] at htest
  have h1:HasGrade t (z,g+1) :=
   gradeStep ht (hprev.mono (by omega)) (by simpa using hcur) hQ htest.1
  have heq:g+1+k=g+(k+1):=by omega
  have h2:=ih (g+1) (heq ▸ hprev) h1 htest.2
  exact heq ▸ h2
namespace BinarySearch
noncomputable section
def unaryCase (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v:List W) (a:W):Bool:=(Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st z (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))
lemma Z4 {α} (P:α->Bool) (xs:List α):List.rec (motive:=fun _=>Bool) false (fun a _ ih=>Bool.rec ih true (P a)) xs=xs.any P:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>change Bool.rec _ true (P a)=(P a||xs.any P);rw [ih];cases P a<;>rfl
lemma unaryAny (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):nots f m g e n z q v r=r.any (unaryCase f m g e n z q v):=Z4 _ _
lemma unarySplit {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):nots f m g e n z q v (r.filter U)=(nots f m g e n z q v (r.filter A)||nots f m g e n z q v (r.filter B)):=by
 apply Bool.eq_iff_iff.2
 simp only [unaryAny,List.any_eq_true,List.mem_filter,Bool.or_eq_true]
 constructor
 . rintro ⟨w,⟨hm,hu⟩,hp⟩
   rw [h,Bool.or_eq_true] at hu
   exact hu.elim (fun ha=>Or.inl ⟨w,⟨hm,ha⟩,hp⟩) (fun hb=>Or.inr ⟨w,⟨hm,hb⟩,hp⟩)
 . rintro (⟨w,⟨hw,ha⟩,hp⟩ | ⟨w,⟨hw,hb⟩,hp⟩)
   . exact ⟨w,⟨hw,by simp [h,ha]⟩,hp⟩
   . exact ⟨w,⟨hw,by simp [h,hb]⟩,hp⟩
lemma Qc (flag a b c d:Bool):(Bool.rec (motive:=fun _=>Bool) a b flag||Bool.rec (motive:=fun _=>Bool) c d flag) =
 Bool.rec (motive:=fun _=>Bool) (a||c) (b||d) flag:=by cases flag<;>rfl
lemma JR (d:Bool) (l e:Nat) (v:List W) (F G:Nat->Bool):(tst d l e v F||tst d l e v G)=tst d l e v (fun y=>F y||G y):=by
 simp only [tst,tstCore,Qc,Bool.or_self]
def nots0S (U:W->Bool) (f:Nat->Nat->List W->Bool) (l m g e n z:Nat) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (nots0L f l m g e n z (Nat.xor l (cov false l v)) (wst false l v) (frz v) (v.filter U)) (Nat.ble n e)
lemma Kc {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (f:ℕ->ℕ->List W->Bool) (l m g e n z c0 o0:ℕ) (fv r:List W):(nots0L f l m g e n z c0 o0 fv (r.filter A)||nots0L f l m g e n z c0 o0 fv (r.filter B))=nots0L f l m g e n z c0 o0 fv (r.filter U):=by
 have hct (a b:Bool):(Bool.rec (motive:=fun _=>Bool) a true b:Bool)=(b||a):=by cases b<;>rfl
 have hds (a b c d:Bool):((a||b)||(c||d))=((a||c)||(b||d)):=by cases a<;>cases b<;>cases c<;>cases d<;>rfl
 induction r with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons,h a]
  cases A a<;>cases B a<;>simp only [Bool.false_or,Bool.true_or,Bool.cond_false,Bool.cond_true]
  . exact ih
  . change (nots0L f l m g e n z c0 o0 fv (t.filter A)||Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter B)) true _) =
     Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter U)) true _
    rw [hct,hct,<- ih,Bool.or_left_comm]
  . change (Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter A)) true _||nots0L f l m g e n z c0 o0 fv (t.filter B)) =
     Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter U)) true _
    rw [hct,hct,<- ih,Bool.or_assoc]
  . change (Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter A)) true _||Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter B)) true _) =
     Bool.rec (motive:=fun _=>Bool) (nots0L f l m g e n z c0 o0 fv (t.filter U)) true _
    rw [hct,hct,hct,hds,Bool.or_self,ih]
lemma Kd {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (f:ℕ->ℕ->List W->Bool) (l m g e n z:ℕ) (v:List W):(nots0S A f l m g e n z v||nots0S B f l m g e n z v)=nots0S U f l m g e n z v:=by
 unfold nots0S;cases Nat.ble n e;rfl;exact Kc h f l m g e n z (Nat.xor l (cov false l v)) (wst false l v) (frz v) v
def sliceMove (U:W->Bool) (F:Nat->Nat->Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s =>
  Bool.rec (motive:=fun _=>Bool)
   (nots0S U (fun q z v=>tstCore false l k v (fun y =>
    nodeO (F (Nat.sub k 2) 0) false l m g (Nat.sub (Nat.sub k 1) y) v.length z v (pairsP q)))
    l m g (Nat.sub k y) n z v)
   (nots (fun q z v=>cv true l v (tst true l (Nat.sub k s) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
      nodeS (F (Nat.sub k 3) s 0 0) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
      m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
     (nodeS (F (Nat.sub k 2) s 0 0) true l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
    m g (Nat.sub (Nat.sub k s) y) n z 0 v (v.filter U))
   (pos s))) true
  (nodeO (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
lemma YB (F:ℕ->ℕ->ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) :
  sliceMove (fun _=>true) F l m g k t z v y=mvK F l m g k t 0 0 z v y:=by
 have h0:pairsNK 0 0=pairsN:=funext₂ Zh
 simp only [sliceMove,mvK,nots0S,nots0,List.filter_true,h0]
lemma ZQ {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (F:ℕ->ℕ->ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) :
  (sliceMove A F l m g k t z v y||sliceMove B F l m g k t z v y)=sliceMove U F l m g k t z v y:=by
 cases t with
 | zero=>simp only [sliceMove,prd,Qc,Bool.or_self]
 | succ s =>
  cases s with
  | zero=>simp only [sliceMove,prd,pos,Qc,Bool.or_self,Kd h]
  | succ s'=>simp only [sliceMove,prd,pos,Qc,Bool.or_self,← unarySplit h]
def sliceTop (U:W->Bool) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (sliceMove U (lookK l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (nodeKRS Qr 0 (fun p'=>look1 Qr l m g K K p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def sliceStart (U:W->Bool) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>sliceTop U l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
lemma Kk (l m g K H ph k t z:ℕ) (v:List W):sliceTop (fun _=>true) l m g K H ph k t z v=topC l m g K H ph k t z v:=by
 simp only [sliceTop,topC,YB]
lemma Ym {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (l m g K H ph k t z:ℕ) (v:List W):(sliceTop A l m g K H ph k t z v||sliceTop B l m g K H ph k t z v)=sliceTop U l m g K H ph k t z v:=by
 simp only [sliceTop,Qc,JR,Bool.or_self,ZQ h]
lemma Yl (l m g B K t p H ph:ℕ) (v:List W):sliceStart (fun _=>true) l m g B K t p H ph v=Jf l m g B K t p H ph v:=by
 simp only [sliceStart,Jf,Kk]
lemma Zy {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (l m g b K t p H ph:ℕ) (v:List W):(sliceStart A l m g b K t p H ph v||sliceStart B l m g b K t p H ph v)=sliceStart U l m g b K t p H ph v:=by
 simp only [sliceStart,child,Qs,Qc,Bool.or_self,Ym h]
lemma sub_step (d:Bool) (l c:ℕ) (w:W) (v:List W) (h:List W->Bool):anySub d l (w :: v) c h=(anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r))||(Nat.beq (Nat.lor c (cov d l v)) l&&anySub d l v c h)):=by
 change Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l))
  true (anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)))=_
 cases e:anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)) <;>
  cases f:Nat.beq (Nat.lor c (cov d l v)) l<;>rfl
lemma Ke (a b c d e:Bool):((a||(e&&b))||(c||(e&&d)))=((a||c)||(e&&(b||d))):=by
 cases a<;>cases b<;>cases c<;>cases d<;>cases e<;>rfl
lemma Yn (d:Bool) (l:ℕ) (v:List W):∀ c (F G:List W->Bool),(anySub d l v c F||anySub d l v c G)=anySub d l v c (fun r=>F r||G r):=by
 induction v with
 | nil=>intro c F G;rfl
 | cons w r ih =>
  intro c F G
  simp only [sub_step,Ke,ih]
noncomputable def sliceCheck (U:W->Bool) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl P m (rawL E)) (fun v=>stR l fun l=>stR m fun m=>stR g fun g=>stR B fun B=>stR p fun p =>
   anySub (pos t) l v 0 (fun r=>sliceStart U l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma sliceCheck_all (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):sliceCheck (fun _=>true) E Q Z K t H ph=chk E Q Z K t H ph:=by
 simp only [sliceCheck,chk,Jc,Qs,Yl]
lemma sliceCheck_union {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):(sliceCheck A E Q Z K t H ph||sliceCheck B E Q Z K t H ph)=sliceCheck U E Q Z K t H ph:=by
 simp only [sliceCheck,Jc,Qt,Qs,Yn,Zy h]
def ZA (w:W):=(w.s % 73) % 6
def unaryBucket (k:ℕ) (w:W):Bool:=(ZA w == k)
lemma sliceJoin {U A B:W->Bool} (h:∀ w,U w=(A w||B w)) {E Q:List (ℕ × ℕ)} {Z K t H ph:ℕ} (hA:sliceCheck A E Q Z K t H ph=false) (hB:sliceCheck B E Q Z K t H ph=false):sliceCheck U E Q Z K t H ph=false:=by rw [←sliceCheck_union h,hA,hB];rfl
lemma allUnaryBuckets (w:W):true=((unaryBucket 0 w||(unaryBucket 1 w||unaryBucket 2 w))||(unaryBucket 3 w||(unaryBucket 4 w||unaryBucket 5 w))):=by
 have cap:ZA w < 6:=Nat.mod_lt _ (by decide)
 unfold unaryBucket
 generalize eq:ZA w=j at cap ⊢
 interval_cases j<;>decide
end
end BinarySearch
namespace BinarySearch
noncomputable section
lemma ZC (a b:Bool):Bool.rec (motive:=fun _=>Bool) a true b=(b||a):=by cases b<;>rfl
lemma KX (a b c d x y:Bool):(((a&&x)||(b&&y))||((c&&x)||(d&&y)))=(((a||c)&&x)||((b||d)&&y)):=by
 cases a<;>cases b<;>cases c<;>cases d<;>cases x<;>cases y<;>rfl
lemma Jn (p q:X->Bool) (xs:List X):(scan p xs||scan q xs)=scan (fun x=>p x||q x) xs:=by
 have asAny (f:X->Bool):scan f xs=xs.any f:=Z4 f xs
 apply Bool.eq_iff_iff.2
 simp only [asAny,Bool.or_eq_true,List.any_eq_true]
 constructor
 . rintro (⟨w,hw,h⟩ | ⟨w,hw,h⟩)
   . exact ⟨w,hw,Or.inl h⟩
   . exact ⟨w,hw,Or.inr h⟩
 . rintro ⟨w,hw,h | h⟩
   . exact Or.inl ⟨w,hw,h⟩
   . exact Or.inr ⟨w,hw,h⟩
lemma pairsCStep (H:ℕ) (f:X->X->Bool) (a:X) (r:List X):pairsC H f (a :: r)=(scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (f a x) (hb H (Nat.add a.s x.s))) r||pairsC H f r):=by
 exact ZC _ _
lemma YQ (a b c d:Bool):((a||b)||(c||d))=((a||c)||(b||d)):=by
 cases a<;>cases b<;>cases c<;>cases d<;>rfl
lemma QO (H:ℕ) (f g:X->X->Bool) (xs:List X):(pairsC H f xs||pairsC H g xs)=pairsC H (fun a b=>f a b||g a b) xs:=by
 induction xs with
 | nil=>rfl
 | cons a r ih =>
  simp only [pairsCStep]
  rw [YQ,Jn,ih]
  simp only [Qc,Bool.or_self]
def binaryPairR (rk:ℕ) (P:Bool->Bool) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u' =>
  (Bool.rec (motive:=fun _=>Bool) false
   (stR (rkOf rk false a.r c.r) (fun r0=>h r0 a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))) (P false)) ||
  (Bool.rec (motive:=fun _=>Bool) false
   (stR (rkOf rk true a.r c.r) (fun r1=>h r1 a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))) (P true))) c) a
lemma ZJ (rk:ℕ) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):binaryPairR rk (fun _=>true) h a c=pairKR rk 0 h a c:=by
 have h0:∀ n,Nat.ble 0 n=true:=fun n=>by cases n<;>rfl
 cases a;cases c;simp only [binaryPairR,pairKR,h0,bR,Bool.cond_true,Qt]
 cases h (rkOf rk false _ _) _ _ _ _ _ _ _<;>rfl
lemma J5 (rk:ℕ) {U A B:Bool->Bool} (u:∀ d,U d=(A d||B d)) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):(binaryPairR rk A h a c||binaryPairR rk B h a c)=binaryPairR rk U h a c:=by
 have hb (p q x:Bool):((bif p then x else false)||(bif q then x else false))=bif (p||q) then x else false:=by cases p<;>cases q<;>cases x<;>rfl
 cases a;cases c;simp only [binaryPairR,u,bR,Qt]
 rw [Bool.or_assoc,Bool.or_left_comm (bif A true then _ else false),<- Bool.or_assoc,hb,hb]
def binaryNode (rk:ℕ) (P:Bool->Bool) (f:Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (binaryPairR rk P (fun p=>f0 (mid (f p) m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (binaryPairR rk P (fun p=>hPES (f p) l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (binaryPairR rk P (fun p=>hPS (f p) l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (binaryPairR rk P (fun p=>hPTS (f p) l m g e n z o v)) xs)
      (go (binaryPairR rk P (fun p=>mid (f p) m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l o v)) (wst d l v)
lemma Z1 (rk:ℕ) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool):binaryNode rk (fun _=>true) f d l m g e n z v go=nodeKRS rk 0 f d l m g e n z v go:=by
 have eq (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool):binaryPairR rk (fun _=>true) h=pairKR rk 0 h:=funext₂ (ZJ rk h)
 simp only [binaryNode,nodeKRS,eq]
lemma Zo (rk:ℕ) {U A B:Bool->Bool} (u:∀ d,U d=(A d||B d)) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z H:ℕ) (v:List W):(binaryNode rk A f d l m g e n z v (fun h xs=>pairsC H h (fs xs))||binaryNode rk B f d l m g e n z v (fun h xs=>pairsC H h (fs xs)))=binaryNode rk U f d l m g e n z v (fun h xs=>pairsC H h (fs xs)):=by
 simp only [binaryNode,Qc,QO,J5 rk u]
def binaryTop (rk:ℕ) (P:Bool->Bool) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq ph 1)) true
   (binaryNode rk P (fun p'=>look1 rk l m g K K p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def binaryStart (rk:ℕ) (P:Bool->Bool) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>binaryTop rk P l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def binaryCheck (rk:ℕ) (P:Bool->Bool) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun cuts=>(fun g=>(fun B=>(fun p =>
  frc (avl cuts m (rawL E)) (fun v=>stR l fun l=>stR m fun m=>stR g fun g=>stR B fun B=>stR p fun p =>
   anySub (pos t) l v 0 (fun r=>binaryStart rk P l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma Yt (l m g K H ph k t z:ℕ) (v:List W):binaryTop Qr (fun _=>true) l m g K H ph k t z v=topC l m g K H ph k t z v:=by
 simp only [binaryTop,topC,Z1]
lemma orFlag (x a b:Bool):(Bool.rec (motive:=fun _=>Bool) x true a||Bool.rec (motive:=fun _=>Bool) x true b) =
 Bool.rec (motive:=fun _=>Bool) x true (a||b):=by cases a<;>cases b<;>cases x<;>rfl
lemma ZM (rk:ℕ) {U A B:Bool->Bool} (h:∀ w,U w=(A w||B w)) (l m g K H ph k t z:ℕ) (v:List W):(binaryTop rk A l m g K H ph k t z v||binaryTop rk B l m g K H ph k t z v)=binaryTop rk U l m g K H ph k t z v:=by
 simp only [binaryTop,Qc,JR,Bool.or_self,orFlag,Zo rk h]
lemma ZL (l m g B K t p H ph:ℕ) (v:List W):binaryStart Qr (fun _=>true) l m g B K t p H ph v=Jf l m g B K t p H ph v:=by
 simp only [binaryStart,Jf,Yt]
lemma J7 (rk:ℕ) {U A B:Bool->Bool} (h:∀ w,U w=(A w||B w)) (l m g b K t p H ph:ℕ) (v:List W):(binaryStart rk A l m g b K t p H ph v||binaryStart rk B l m g b K t p H ph v)=binaryStart rk U l m g b K t p H ph v:=by
 simp only [binaryStart,child,Qs,Qc,Bool.or_self,ZM rk h]
lemma binaryCheck_all (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):binaryCheck Qr (fun _=>true) E Q Z K t H ph=chk E Q Z K t H ph:=by
 simp only [binaryCheck,chk,Jc,Qt,Qs,ZL]
lemma binaryCheck_union (rk:ℕ) {U A B:Bool->Bool} (h:∀ w,U w=(A w||B w)) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):(binaryCheck rk A E Q Z K t H ph||binaryCheck rk B E Q Z K t H ph)=binaryCheck rk U E Q Z K t H ph:=by
 simp only [binaryCheck,Jc,Qt,Qs,Yn,J7 rk h]
def binaryPairS (P:Bool->ℕ->ℕ->Bool) (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 (P false a.s c.s&&h a.w c.w (Nat.xor (Nat.land a.u c.s) a.u) (Nat.xor (Nat.land c.u a.s) c.u)
  (Nat.land a.s c.s) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) ||
 (P true a.s c.s&&h a.w c.w (Nat.land a.u c.q) (Nat.land c.u a.q)
  (Nat.lor a.s c.s) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b))
lemma ZK (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):binaryPairS (fun _ _ _=>true) h a c=pair h a c:=by
 cases a;cases c;simp only [pair,binaryPairS,Bool.true_and,ZC]
lemma J6 {U A B:Bool->ℕ->ℕ->Bool} (u:∀ d x y,U d x y=(A d x y||B d x y)) (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):(binaryPairS A h a c||binaryPairS B h a c)=binaryPairS U h a c:=by
 simp only [binaryPairS,u,KX]
def binaryPairSR (rk p:ℕ) (P:Bool->ℕ->ℕ->Bool) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u' =>
  (fun r0=>Bool.rec (motive:=fun _=>Bool)
   ((fun r1=>Bool.rec (motive:=fun _=>Bool) false
    (stR r1 (fun r1=>h r1 a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)))
    (P true s s'&&Nat.ble p r1)) (rkOf rk true a.r c.r))
   true
   (Bool.rec (motive:=fun _=>Bool) false
    (stR r0 (fun r0=>h r0 a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))
    (P false s s'&&Nat.ble p r0))) (rkOf rk false a.r c.r)) c) a
lemma Zp (rk p:ℕ) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):binaryPairSR rk p (fun _ _ _=>true) h a c=pairKR rk p h a c:=by
 cases a;cases c;simp only [binaryPairSR,pairKR,Bool.true_and]
lemma J0 (rk p:ℕ) {U A B:Bool->ℕ->ℕ->Bool} (u:∀ d x y,U d x y=(A d x y||B d x y)) (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X):(binaryPairSR rk p A h a c||binaryPairSR rk p B h a c)=binaryPairSR rk p U h a c:=by
 have hb (p1 p2 c1 x:Bool):((bif p1&&c1 then x else false)||(bif p2&&c1 then x else false))=bif (p1||p2)&&c1 then x else false:=by
  cases p1<;>cases p2<;>cases c1<;>cases x<;>rfl
 have hc (a1 b1 a2 b2:Bool):((bif a1 then true else b1)||(bif a2 then true else b2))=bif (a1||a2) then true else (b1||b2):=by
  cases a1<;>cases a2<;>cases b1<;>cases b2<;>rfl
 cases a;cases c;simp only [binaryPairSR,u,bR,Qt]
 rw [hc,hb,hb]
def binaryNodeSO (P:Bool->ℕ->ℕ->Bool) (f:Nat->Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (binaryPairS P (f0 (ZE f m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (binaryPairS P (hPEKO f l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (binaryPairS P (hPKO f l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (binaryPairS P (hPTKO f l m g e n z o v)) xs)
      (go (binaryPairS P (ZE f m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l o v)) (wst d l v)
def binaryNodeSR (rk p:ℕ) (P:Bool->ℕ->ℕ->Bool) (f:Nat->Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun o=>(fun xs =>
  Bool.rec (motive:=fun _=>Bool) (go (binaryPairSR rk p P (fun p'=>f0 (mid (f p') m g e (Nat.pred n) z v))) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (binaryPairSR rk p P (fun p'=>hPES (f p') l m g e n z o v)) xs)
    (Bool.rec (motive:=fun _=>Bool) (go (binaryPairSR rk p P (fun p'=>hPS (f p') l m g e n z o v)) xs)
     (Bool.rec (motive:=fun _=>Bool) (go (binaryPairSR rk p P (fun p'=>hPTS (f p') l m g e n z o v)) xs)
      (go (binaryPairSR rk p P (fun p'=>mid (f p') m g e (Nat.pred n) z v)) xs)
      (Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e))
     (Nat.ble (Nat.succ (Nat.succ n)) e))
    (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l o v)) (wst d l v)
lemma Zm (f:ℕ->ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool):binaryNodeSO (fun _ _ _=>true) f d l m g e n z v go=nodeO f d l m g e n z v go:=by
 have eq (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool):binaryPairS (fun _ _ _=>true) h=pair h:=funext₂ (ZK h)
 simp only [binaryNodeSO,nodeO,eq]
lemma Zn (rk p:ℕ) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool):binaryNodeSR rk p (fun _ _ _=>true) f d l m g e n z v go=nodeKRS rk p f d l m g e n z v go:=by
 have eq (h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool):binaryPairSR rk p (fun _ _ _=>true) h=pairKR rk p h:=funext₂ (Zp rk p h)
 simp only [binaryNodeSR,nodeKRS,eq]
lemma KR (f g:X->X->Bool) (xs:List X):(pairsS f xs||pairsS g xs)=pairsS (fun a b=>f a b||g a b) xs:=by
 have hp:∀ (ys:List X),(pairs f ys||pairs g ys)=pairs (fun a c=>f a c||g a c) ys:=by
  intro ys;induction ys with
  | nil=>rfl
  | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairs f r) true (scan (f a) r) ||
     Bool.rec (motive:=fun _=>Bool) (pairs g r) true (scan (g a) r)) =
    Bool.rec (motive:=fun _=>Bool) (pairs (fun a c=>f a c||g a c) r) true (scan (fun c=>f a c||g a c) r)
   rw [<- ih,<- Jn];cases scan (f a) r<;>cases scan (g a) r<;>cases pairs f r<;>cases pairs g r<;>rfl
 exact hp (fs xs)
lemma JZ (rk p:ℕ) {U A B:Bool->ℕ->ℕ->Bool} (u:∀ d x y,U d x y=(A d x y||B d x y)) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W):(binaryNodeSR rk p A f d l m g e n z v pairsS||binaryNodeSR rk p B f d l m g e n z v pairsS)=binaryNodeSR rk p U f d l m g e n z v pairsS:=by
 simp only [binaryNodeSR,Qc,KR,J0 rk p u]
lemma KQ (h1 h2:X->X->Bool) (xs:List X):(pairsN h1 xs||pairsN h2 xs)=pairsN (fun a c=>h1 a c||h2 a c) xs:=by
 have hsc:∀ (ys zs:List X),(scan (fun a=>scan (h1 a) zs) ys||scan (fun a=>scan (h2 a) zs) ys) =
   scan (fun a=>scan (fun c=>h1 a c||h2 a c) zs) ys:=fun ys zs=>by
  rw [Jn];congr 1;funext a;exact Jn (h1 a) (h2 a) zs
 have hp:∀ (ys:List X),(pairs h1 ys||pairs h2 ys)=pairs (fun a c=>h1 a c||h2 a c) ys:=by
  intro ys;induction ys with
  | nil=>rfl
  | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairs h1 r) true (scan (h1 a) r) ||
     Bool.rec (motive:=fun _=>Bool) (pairs h2 r) true (scan (h2 a) r)) =
    Bool.rec (motive:=fun _=>Bool) (pairs (fun a c=>h1 a c||h2 a c) r) true (scan (fun c=>h1 a c||h2 a c) r)
   rw [<- ih,<- Jn];cases scan (h1 a) r<;>cases scan (h2 a) r<;>cases pairs h1 r<;>cases pairs h2 r<;>rfl
 unfold pairsN
 have hcomb (b1 b2 c1 c2:Bool):((Bool.rec (motive:=fun _=>Bool) b1 true c1)||(Bool.rec (motive:=fun _=>Bool) b2 true c2)) =
   Bool.rec (motive:=fun _=>Bool) (b1||b2) true (c1||c2):=by cases c1<;>cases c2<;>cases b1<;>cases b2<;>rfl
 rw [hcomb,hsc,hp]
lemma JT {U A B:Bool->ℕ->ℕ->Bool} (u:∀ d x y,U d x y=(A d x y||B d x y)) (f:ℕ->ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W):(binaryNodeSO A f d l m g e n z v pairsN||binaryNodeSO B f d l m g e n z v pairsN)=binaryNodeSO U f d l m g e n z v pairsN:=by
 simp only [binaryNodeSO,Qc,KQ,J6 u]
def mvNots (F:Nat->Nat->Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 prd t (fun s =>
  Bool.rec (motive:=fun _=>Bool)
   (nots0 (fun q z v=>tstCore false l k v (fun y =>
    nodeO (F (Nat.sub k 2) 0) false l m g (Nat.sub (Nat.sub k 1) y) v.length z v (pairsP q)))
    l m g (Nat.sub k y) v.length z v)
   (nots (fun q z v=>cv true l v (tst true l (Nat.sub k s) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
      nodeS (F (Nat.sub k 3) s 0 0) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
      m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
     (nodeS (F (Nat.sub k 2) s 0 0) true l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
    m g (Nat.sub (Nat.sub k s) y) v.length z 0 v v)
   (pos s))
def look1S (rk:ℕ) (M:Bool) (P2:Bool->ℕ->ℕ->Bool) (l m g K p k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvNots (lookK l m g K) l m g k t z v y) M) true
    (binaryNodeSO P2 (lookK l m g K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsN)) true
   (binaryNodeSR rk p P2 (fun p'=>look1 rk l m g K (Nat.sub K 1) p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)
lemma Xg (rk l m g K p k t z:ℕ) (v:List W):look1S rk true (fun _ _ _=>true) l m g (K+1) p k t z v=look1 rk l m g (K+1) (K+1) p k t z v:=by
 have h0:pairsNK 0 0=pairsN:=funext₂ Zh
 have h1:Nat.sub (K+1) 1=K:=rfl
 unfold look1S look1 mvK mvNots;dsimp only;simp only [h1,Zm,Zn,h0]
lemma Y3 (rk:ℕ) {M M1 M2:Bool} {U A B:Bool->ℕ->ℕ->Bool} (hm:M=(M1||M2)) (hu:∀ d x y,U d x y=(A d x y||B d x y)) (l m g K p k t z:ℕ) (v:List W):(look1S rk M1 A l m g K p k t z v||look1S rk M2 B l m g K p k t z v)=look1S rk M U l m g K p k t z v:=by
 have hmv (x:Bool):(Bool.rec (motive:=fun _=>Bool) false x M1||Bool.rec (motive:=fun _=>Bool) false x M2) =
  Bool.rec (motive:=fun _=>Bool) false x M:=by subst hm;cases M1<;>cases M2<;>cases x<;>rfl
 have hor (x1 x2 a b:Bool):(Bool.rec (motive:=fun _=>Bool) x1 true a||Bool.rec (motive:=fun _=>Bool) x2 true b) =
  Bool.rec (motive:=fun _=>Bool) (x1||x2) true (a||b):=by cases a<;>cases b<;>cases x1<;>cases x2<;>rfl
 simp only [look1S,Qc,JR,Bool.or_self,hor,hmv,JZ rk p hu,JT hu]
lemma rm_or (x y:ℕ) (v:List W) (h1 h2:List W->Bool):(rm x y v h1||rm x y v h2)=rm x y v (fun r=>h1 r||h2 r):=by
 induction v generalizing h1 h2 with
 | nil=>rfl
 | cons w t ih =>
  change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y t (fun r=>h1 (w :: r))) (rm x y t h1) (Nat.beq w.s y)) (rm x y t h1) (Nat.beq w.s x) ||
      Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y t (fun r=>h2 (w :: r))) (rm x y t h2) (Nat.beq w.s y)) (rm x y t h2) (Nat.beq w.s x)) =
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y t (fun r=>h1 (w :: r)||h2 (w :: r))) (rm x y t (fun r=>h1 r||h2 r)) (Nat.beq w.s y)) (rm x y t (fun r=>h1 r||h2 r)) (Nat.beq w.s x)
  cases Nat.beq w.s x
  . cases Nat.beq w.s y
    . exact ih (fun r=>h1 (w :: r)) (fun r=>h2 (w :: r))
    . exact ih h1 h2
  . exact ih h1 h2
lemma ins_or (o:W) (v:List W) (h1 h2:List W->Bool):(ins o v h1||ins o v h2)=ins o v (fun r=>h1 r||h2 r):=by
 induction v generalizing h1 h2 with
 | nil=>rfl
 | cons w t ih =>
  change (Bool.rec (motive:=fun _=>Bool) (ins o t (fun r=>h1 (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h1 (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) ||
    Bool.rec (motive:=fun _=>Bool) (ins o t (fun r=>h2 (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h2 (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) =
   Bool.rec (motive:=fun _=>Bool) (ins o t (fun r=>h1 (w :: r)||h2 (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h1 (o :: w :: t)||h2 (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s
  . exact ih (fun r=>h1 (w :: r)) (fun r=>h2 (w :: r))
  . cases Nat.beq o.s w.s<;>rfl
lemma put_or (m s x y:ℕ) (v:List W) (h1 h2:List W->Bool):(put m s x y v h1||put m s x y v h2)=put m s x y v (fun r=>h1 r||h2 r):=by
 unfold put;simp only [Qs];cases Nat.beq s 0;cases Nat.beq s m;exact ins_or _ _ _ _;rfl;rfl
lemma Ks (f1 f2:ℕ->List W->Bool) (g z:ℕ) (mk:(List W->Bool)->Bool) (hmk:∀ h1 h2,(mk h1||mk h2)=mk (fun r=>h1 r||h2 r)):(child f1 g mk z||child f2 g mk z)=child (fun z r=>f1 z r||f2 z r) g mk z:=by
 unfold child;cases Nat.beq (Nat.land z g) g;rfl;simp only [Qs];exact hmk _ _
lemma kids_or (f1 f2:ℕ->List W->Bool) (g e n z x y a c':ℕ) (oa oc:Bool) (mk:(List W->Bool)->Bool) (hmk:∀ h1 h2,(mk h1||mk h2)=mk (fun r=>h1 r||h2 r)):(kids (child f1 g) e n z x y a c' oa oc mk||kids (child f2 g) e n z x y a c' oa oc mk)=kids (child (fun z r=>f1 z r||f2 z r) g) e n z x y a c' oa oc mk:=by
 have h1:∀ z',(child f1 g mk z'||child f2 g mk z')=child (fun z r=>f1 z r||f2 z r) g mk z':=fun z'=>Ks f1 f2 g z' mk hmk
 have h2:∀ p q z',(child f1 g (fun h=>mk (fun r=>rm p q r h)) z'||child f2 g (fun h=>mk (fun r=>rm p q r h)) z') =
   child (fun z r=>f1 z r||f2 z r) g (fun h=>mk (fun r=>rm p q r h)) z':=fun p q z' =>
  Ks f1 f2 g z' _ (fun a b=>by rw [hmk];congr 1;funext r;exact rm_or p q r a b)
 unfold kids
 have hcomb (b1 b2 c1 c2:Bool):((Bool.rec (motive:=fun _=>Bool) b1 true c1)||(Bool.rec (motive:=fun _=>Bool) b2 true c2)) =
   Bool.rec (motive:=fun _=>Bool) (b1||b2) true (c1||c2):=by cases c1<;>cases c2<;>cases b1<;>cases b2<;>rfl
 have hif (p x1 x2:Bool):(Bool.rec (motive:=fun _=>Bool) false x1 p||Bool.rec (motive:=fun _=>Bool) false x2 p) =
   Bool.rec (motive:=fun _=>Bool) false (x1||x2) p:=by cases p<;>rfl
 simp only [hcomb,hif,h1,h2]
lemma mid_or (f1 f2:ℕ->List W->Bool) (m g e n z:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ):(mid f1 m g e n z v a c da dc s x y||mid f2 m g e n z v a c da dc s x y)=mid (fun z r=>f1 z r||f2 z r) m g e n z v a c da dc s x y:=by
 unfold mid;simp only [Qs]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g
 . rfl
 . exact kids_or f1 f2 g e n _ a.c c.c a.s c.s _ _ _ (put_or m s x y v)
lemma f0_or (h1 h2:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:W) (da dc s x y:ℕ):(f0 h1 a c da dc s x y||f0 h2 a c da dc s x y)=f0 (fun a c da dc s x y=>h1 a c da dc s x y||h2 a c da dc s x y) a c da dc s x y:=by
 unfold f0;cases Nat.beq da 0<;>cases Nat.beq dc 0<;>rfl
lemma f1_or (h1 h2:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:W) (da dc s x y:ℕ):(f1 h1 a c da dc s x y||f1 h2 a c da dc s x y)=f1 (fun a c da dc s x y=>h1 a c da dc s x y||h2 a c da dc s x y) a c da dc s x y:=by
 unfold f1;cases Nat.beq da 0<;>cases Nat.beq dc 0<;>rfl
lemma Zr (f1 f2:ℕ->List W->Bool) (g:ℕ) (ok:Bool) (mk:(List W->Bool)->Bool) (z:ℕ)
  (hmk:∀ h1 h2,(mk h1||mk h2)=mk (fun r=>h1 r||h2 r)) :
  (childG f1 g ok mk z||childG f2 g ok mk z)=childG (fun z r=>f1 z r||f2 z r) g ok mk z:=by
 unfold childG;cases Nat.beq (Nat.land z g) g;rfl;cases ok;rfl;exact hmk _ _
lemma kidsSA_or (f1 f2:ℕ->List W->Bool) (g z x y a c':ℕ) (oa oc ok1a ok1c ok2:Bool) (mk:(List W->Bool)->Bool)
  (hmk:∀ h1 h2,(mk h1||mk h2)=mk (fun r=>h1 r||h2 r)) :
  (kidsSA f1 g z x y a c' oa oc ok1a ok1c ok2 mk||kidsSA f2 g z x y a c' oa oc ok1a ok1c ok2 mk) =
   kidsSA (fun z r=>f1 z r||f2 z r) g z x y a c' oa oc ok1a ok1c ok2 mk:=by
 have h0:(mk (fun r=>rm a c' r (f1 z))||mk (fun r=>rm a c' r (f2 z)))=mk (fun r=>rm a c' r (fun r'=>f1 z r'||f2 z r')):=by
  rw [hmk];congr 1;funext r;exact rm_or a c' r (f1 z) (f2 z)
 have h1:=Zr f1 f2 g ok2 mk (Nat.sub (Nat.sub z x) y) hmk
 have h2:=Zr f1 f2 g ok1a (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x) (fun u v=>by rw [hmk];congr 1;funext r;exact rm_or c' c' r u v)
 have h3:=Zr f1 f2 g ok1c (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y) (fun u v=>by rw [hmk];congr 1;funext r;exact rm_or a a r u v)
 have hcomb (b1 b2 c1 c2:Bool):((Bool.rec (motive:=fun _=>Bool) b1 true c1)||(Bool.rec (motive:=fun _=>Bool) b2 true c2))=Bool.rec (motive:=fun _=>Bool) (b1||b2) true (c1||c2):=by cases c1<;>cases c2<;>cases b1<;>cases b2<;>rfl
 have hif (p x1 x2:Bool):(Bool.rec (motive:=fun _=>Bool) false x1 p||Bool.rec (motive:=fun _=>Bool) false x2 p)=Bool.rec (motive:=fun _=>Bool) false (x1||x2) p:=by cases p<;>rfl
 unfold kidsSA;simp only [hcomb,hif,h0,h1,h2,h3]
lemma Ye (f1 f2:ℕ->List W->Bool) (m g z:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ) (ok1a ok1c ok2:Bool) :
  (midSA f1 m g z v a c da dc s x y ok1a ok1c ok2||midSA f2 m g z v a c da dc s x y ok1a ok1c ok2) =
   midSA (fun z r=>f1 z r||f2 z r) m g z v a c da dc s x y ok1a ok1c ok2:=by
 unfold midSA;dsimp only;cases Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g;rfl
 exact kidsSA_or f1 f2 g _ a.c c.c a.s c.s _ _ ok1a ok1c ok2 _ (put_or m s x y v)
lemma hPS_or (f1 f2:ℕ->List W->Bool) (l m g e n z o:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ) :
  (hPS f1 l m g e n z o v a c da dc s x y||hPS f2 l m g e n z o v a c da dc s x y)=hPS (fun z r=>f1 z r||f2 z r) l m g e n z o v a c da dc s x y :=
 Ye f1 f2 m g z v a c da dc s x y _ _ _
lemma Qx (rk:ℕ) (P:Bool->Bool) (h1 h2:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool) (a c:X) :
  (binaryPairR rk P h1 a c||binaryPairR rk P h2 a c)=binaryPairR rk P (fun p a c da dc s x y=>h1 p a c da dc s x y||h2 p a c da dc s x y) a c:=by
 cases a;cases c;simp only [binaryPairR,bR,Qt];cases P false<;>cases P true<;>simp [Bool.or_assoc,Bool.or_left_comm]
lemma hPES_or (f1 f2:ℕ->List W->Bool) (l m g e n z o:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ) :
  (hPES f1 l m g e n z o v a c da dc s x y||hPES f2 l m g e n z o v a c da dc s x y)=hPES (fun z r=>f1 z r||f2 z r) l m g e n z o v a c da dc s x y:=by
 unfold hPES;rw [f1_or];congr 1;funext a' c' da' dc' s' x' y';exact Ye f1 f2 m g z v a' c' da' dc' s' x' y' _ _ _
lemma hPTS_or (f1 f2:ℕ->List W->Bool) (l m g e n z o:ℕ) (v:List W) (a c:W) (da dc s x y:ℕ) :
  (hPTS f1 l m g e n z o v a c da dc s x y||hPTS f2 l m g e n z o v a c da dc s x y)=hPTS (fun z r=>f1 z r||f2 z r) l m g e n z o v a c da dc s x y :=
 Ye f1 f2 m g z v a c da dc s x y _ _ _
lemma Ys (rk:ℕ) (P:Bool->Bool) (f1 f2:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z H:ℕ) (v:List W) :
   (binaryNode rk P f1 d l m g e n z v (fun h xs=>pairsC H h (fs xs))||binaryNode rk P f2 d l m g e n z v (fun h xs=>pairsC H h (fs xs))) =
     binaryNode rk P (fun p z r=>f1 p z r||f2 p z r) d l m g e n z v (fun h xs=>pairsC H h (fs xs)):=by
 unfold binaryNode;dsimp only
 cases Nat.ble n e
 . rw [QO];congr 1;funext a c;rw [Qx];congr 1;funext p a' c' da' dc' s' x' y';rw [f0_or];congr 1;funext a'' c'' da'' dc'' s'' x'' y'';exact mid_or (f1 p) (f2 p) m g e (Nat.pred n) z v a'' c'' da'' dc'' s'' x'' y''
 . cases Nat.ble (Nat.succ n) e
   . rw [QO];congr 1;funext a c;rw [Qx];congr 1;funext p a' c' da' dc' s' x' y';exact hPES_or (f1 p) (f2 p) l m g e n z (wst d l v) v a' c' da' dc' s' x' y'
   . cases Nat.ble (Nat.succ (Nat.succ n)) e
     . rw [QO];congr 1;funext a c;rw [Qx];congr 1;funext p a' c' da' dc' s' x' y';exact hPS_or (f1 p) (f2 p) l m g e n z (wst d l v) v a' c' da' dc' s' x' y'
     . cases Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e
       . rw [QO];congr 1;funext a c;rw [Qx];congr 1;funext p a' c' da' dc' s' x' y';exact hPTS_or (f1 p) (f2 p) l m g e n z (wst d l v) v a' c' da' dc' s' x' y'
       . rw [QO];congr 1;funext a c;rw [Qx];congr 1;funext p a' c' da' dc' s' x' y';exact mid_or (f1 p) (f2 p) m g e (Nat.pred n) z v a' c' da' dc' s' x' y'
def binaryTop2 (rk:ℕ) (P:Bool->Bool) (M:Bool) (P2:Bool->ℕ->ℕ->Bool) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq ph 1)) true
   (binaryNode rk P (fun p'=>look1S rk M P2 l m g K p' (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def Qz (rk:ℕ) (P:Bool->Bool) (M:Bool) (P2:Bool->ℕ->ℕ->Bool) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>binaryTop2 rk P M P2 l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def binaryCheck2 (rk:ℕ) (P:Bool->Bool) (M:Bool) (P2:Bool->ℕ->ℕ->Bool) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun cuts=>(fun g=>(fun B=>(fun p =>
  frc (avl cuts m (rawL E)) (fun v=>stR l fun l=>stR m fun m=>stR g fun g=>stR B fun B=>stR p fun p =>
   anySub (pos t) l v 0 (fun r=>Qz rk P M P2 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma Z2 (rk:ℕ) (P:Bool->Bool) (l m g K H ph k t z:ℕ) (v:List W):binaryTop2 rk P true (fun _ _ _=>true) l m g (K+1) H ph k t z v=binaryTop rk P l m g (K+1) H ph k t z v:=by
 have heq:(fun p'=>look1S rk true (fun _ _ _=>true) l m g (K+1) p' (Nat.sub k 1) t) =
   (fun p'=>look1 rk l m g (K+1) (K+1) p' (Nat.sub k 1) t):=by
  funext p' z' v';exact Xg rk l m g K p' (Nat.sub k 1) t z' v'
 simp only [binaryTop2,binaryTop,heq]
lemma Zq (rk:ℕ) (P:Bool->Bool) {M M1 M2:Bool} {U A B:Bool->ℕ->ℕ->Bool} (hm:M=(M1||M2)) (hu:∀ d x y,U d x y=(A d x y||B d x y)) (l m g K H ph k t z:ℕ) (v:List W):(binaryTop2 rk P M1 A l m g K H ph k t z v||binaryTop2 rk P M2 B l m g K H ph k t z v)=binaryTop2 rk P M U l m g K H ph k t z v:=by
 have heq:(fun p' z' v'=>look1S rk M1 A l m g K p' (Nat.sub k 1) t z' v'||look1S rk M2 B l m g K p' (Nat.sub k 1) t z' v') =
   (fun p'=>look1S rk M U l m g K p' (Nat.sub k 1) t):=by
  funext p' z' v';exact Y3 rk hm hu l m g K p' (Nat.sub k 1) t z' v'
 simp only [binaryTop2,Qc,JR,Bool.or_self,orFlag,Ys,heq]
lemma binaryCheck2_all (rk:ℕ) (P:Bool->Bool) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):binaryCheck2 rk P true (fun _ _ _=>true) E Q Z (K+1) t H ph=binaryCheck rk P E Q Z (K+1) t H ph:=by
 simp only [binaryCheck2,binaryCheck,Qz,binaryStart,Jc,Qt,Qs,Z2]
lemma binaryCheck2_union (rk:ℕ) (P:Bool->Bool) {M M1 M2:Bool} {U A B:Bool->ℕ->ℕ->Bool} (hm:M=(M1||M2)) (hu:∀ d x y,U d x y=(A d x y||B d x y)) (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):(binaryCheck2 rk P M1 A E Q Z K t H ph||binaryCheck2 rk P M2 B E Q Z K t H ph)=binaryCheck2 rk P M U E Q Z K t H ph:=by
 have hs:∀ l m g b p v,(Qz rk P M1 A l m g b K t p H ph v||Qz rk P M2 B l m g b K t p H ph v) =
   Qz rk P M U l m g b K t p H ph v:=fun l m g b p v=>by
  unfold Qz;simp only [Qc,Bool.or_self]
  cases hasP p v;rfl;cases Nat.ble v.length (Nat.sub (Nat.succ K) t);rfl
  simp only [child,Qc,Bool.or_self,Qs,Zq rk P hm hu]
 unfold binaryCheck2;simp only [Jc,Qt,Qs,Yn];congr 1;funext r;exact hs _ _ _ _ _ r
def par0 (x y:ℕ):Bool:=Nat.ble (Nat.mod (Nat.xor x y) 7) 3
lemma JM {rk:ℕ} {P:Bool->Bool} {M M1 M2:Bool} {U A B:Bool->ℕ->ℕ->Bool} {E Q:List (ℕ × ℕ)} {Z K t H ph:ℕ} (hm:M=(M1||M2)) (hu:∀ d x y,U d x y=(A d x y||B d x y)) (h1:binaryCheck2 rk P M1 A E Q Z K t H ph=false) (h2:binaryCheck2 rk P M2 B E Q Z K t H ph=false):binaryCheck2 rk P M U E Q Z K t H ph=false:=by
 rw [←binaryCheck2_union rk P hm hu,h1,h2];rfl
lemma binaryJoin3 {rk:ℕ} {P:Bool->Bool} {E Q:List (ℕ × ℕ)} {Z K t H ph:ℕ} (hu0:binaryCheck2 rk P true (fun _ _ _=>false) E Q Z (K+1) t H ph=false) (h0:binaryCheck2 rk P false (fun d _ _=>!d) E Q Z (K+1) t H ph=false) (h1:binaryCheck2 rk P false (fun d _ _=>d) E Q Z (K+1) t H ph=false):binaryCheck rk P E Q Z (K+1) t H ph=false:=by
 have hb:=JM (M:=false) (U:=fun _ _ _=>true) rfl (fun d _ _=>by cases d<;>rfl) h0 h1
 rw [←binaryCheck2_all]
 exact JM (M:=true) (U:=fun _ _ _=>true) rfl (fun _ _ _=>rfl) hu0 hb
lemma binaryJoin5 {rk:ℕ} {P:Bool->Bool} {E Q:List (ℕ × ℕ)} {Z K t H ph:ℕ} (hu0:binaryCheck2 rk P true (fun _ _ _=>false) E Q Z (K+1) t H ph=false) (h0:binaryCheck2 rk P false (fun d x y=>!d&&par0 x y) E Q Z (K+1) t H ph=false) (h1:binaryCheck2 rk P false (fun d x y=>!d&&!par0 x y) E Q Z (K+1) t H ph=false) (h2:binaryCheck2 rk P false (fun d x y=>d&&par0 x y) E Q Z (K+1) t H ph=false) (h3:binaryCheck2 rk P false (fun d x y=>d&&!par0 x y) E Q Z (K+1) t H ph=false):binaryCheck rk P E Q Z (K+1) t H ph=false:=by
 have ha:=JM (M:=false) (U:=fun d _ _=>!d) rfl (fun d x y=>by cases d<;>cases par0 x y<;>rfl) h0 h1
 have ho:=JM (M:=false) (U:=fun d _ _=>d) rfl (fun d x y=>by cases d<;>cases par0 x y<;>rfl) h2 h3
 exact binaryJoin3 hu0 ha ho
def par1 (x y:ℕ):Bool:=Nat.ble (Nat.mod (Nat.xor x y) 5) 2
lemma binaryJoin7 {rk:ℕ} {P:Bool->Bool} {E Q:List (ℕ × ℕ)} {Z K t H ph:ℕ} (hu0:binaryCheck2 rk P true (fun _ _ _=>false) E Q Z (K+1) t H ph=false) (h0:binaryCheck2 rk P false (fun d x y=>!d&&par0 x y&&par1 x y) E Q Z (K+1) t H ph=false) (h1:binaryCheck2 rk P false (fun d x y=>!d&&par0 x y&&!par1 x y) E Q Z (K+1) t H ph=false) (h2:binaryCheck2 rk P false (fun d x y=>!d&&!par0 x y&&par1 x y) E Q Z (K+1) t H ph=false) (h3:binaryCheck2 rk P false (fun d x y=>!d&&!par0 x y&&!par1 x y) E Q Z (K+1) t H ph=false) (h4:binaryCheck2 rk P false (fun d x y=>d&&par0 x y) E Q Z (K+1) t H ph=false) (h5:binaryCheck2 rk P false (fun d x y=>d&&!par0 x y) E Q Z (K+1) t H ph=false):binaryCheck rk P E Q Z (K+1) t H ph=false:=by
 have ha0:=JM (M:=false) (U:=fun d x y=>!d&&par0 x y) rfl (fun d x y=>by cases d<;>cases par0 x y<;>cases par1 x y<;>rfl) h0 h1
 have ha1:=JM (M:=false) (U:=fun d x y=>!d&&!par0 x y) rfl (fun d x y=>by cases d<;>cases par0 x y<;>cases par1 x y<;>rfl) h2 h3
 exact binaryJoin5 hu0 ha0 ha1 h4 h5
end
end BinarySearch
namespace InversionFree
def bitsAt:List ℕ->ℕ->ℕ
 | [],_=>0
 | i :: is,x=>Nat.bit (x.testBit i) (bitsAt is x)
lemma bitsAt_zero (is:List ℕ):bitsAt is 0=0:=by
 induction is with
 | nil=>simp [bitsAt,op]
 | cons i is ih=>simp [bitsAt,ih,Nat.bit]
lemma bitsAt_xor (is:List ℕ) (a b:ℕ):bitsAt is (a^^^b)=bitsAt is a^^^bitsAt is b:=by
 induction is with
 | nil=>simp [bitsAt,op]
 | cons i is ih=>simp only [bitsAt,Nat.testBit_xor,Nat.xor_bit,ih]
lemma bitsAt_op (is:List ℕ) (d:Bool) (a b:ℕ):bitsAt is (op d a b)=op d (bitsAt is a) (bitsAt is b):=by
 cases d<;>induction is with
 | nil=>simp [bitsAt,op]
 | cons i is ih =>
  simp only [op,Bool.cond_false,Bool.cond_true,bitsAt,Nat.land_bit,Nat.lor_bit,
   Nat.testBit_and,Nat.testBit_or] at ih ⊢
  rw [ih]
def wireOptions (ws:List ℕ):List ℕ :=
 ws.flatMap (fun a=>ws.flatMap (fun b=>[a&&&b,a|||b]))
lemma ZO {ws:List ℕ} {a b:ℕ} (ha:a∈ws) (hb:b∈ws) (d:Bool):op d a b∈wireOptions ws:=by
 rw [wireOptions,List.mem_flatMap]
 refine ⟨a,ha,List.mem_flatMap.2 ⟨b,hb,?_⟩⟩
 cases d<;>simp [op]
def Jg (m:ℕ) (S:List ℕ):Prop:=∀ x∈S,x^^^m∈S
lemma Yw {m:ℕ} {S:List ℕ} (cl:Jg m S) (y:ℕ):Jg m (y :: (y^^^m) :: S):=by
 intro x hx
 rcases List.mem_cons.1 hx with rfl | hx
 . simp
 rcases List.mem_cons.1 hx with rfl | hx
 . simp [Nat.xor_assoc]
 exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cl x hx))
def winPair (m T a b:ℕ):Bool :=
 (a&&&b == T)||(a|||b == T)||(a&&&b == T^^^m)||(a|||b == T^^^m)
def oneMore (m T:ℕ) (S:List ℕ):Bool :=
 S.any fun a=>S.any fun b=>winPair m T a b
lemma ZF {m T a b:ℕ} {S:List ℕ} (ha:a∈S) (hb:b∈S) (d:Bool) (hit:op d a b=T\/op d a b^^^m=T):oneMore m T S=true:=by
 have eq:op d a b=T\/op d a b=T^^^m:=hit.imp_right fun h=>by simp [<- h]
 unfold oneMore
 refine List.any_eq_true.2 ⟨a,ha,List.any_eq_true.2 ⟨b,hb,?_⟩⟩
 rcases eq with eq | eq<;>cases d<;>simp_all [op,winPair]
def cleanWire (m y:ℕ):ℕ:=min y (y^^^m)
lemma QC (m y:ℕ):cleanWire m y=y\/cleanWire m y=y^^^m:=by
 unfold cleanWire
 rw [Nat.min_def]
 split<;>simp
def cleanOptions (m:ℕ) (S:List ℕ) :=
 ((wireOptions S).map (cleanWire m)).eraseDups
lemma Z5 {m a b:ℕ} {S:List ℕ} (ha:a∈S) (hb:b∈S) (d:Bool) :
 cleanWire m (op d a b)∈cleanOptions m S:=by
 simp only [cleanOptions,List.mem_eraseDups,List.mem_map]
 exact ⟨_,ZO ha hb d,rfl⟩
def shortScan (m T:ℕ):ℕ->List ℕ->Bool
 | 0,S=>S.contains T
 | 1,S=>S.contains T||oneMore m T S
 | k+2,S=>S.contains T||(cleanOptions m S).any (fun y =>
  !S.contains y&&shortScan m T (k+1) (y :: (y^^^m) :: S))
lemma YA {m T:ℕ} {S:List ℕ} (h:T∈S) (k:ℕ):shortScan m T k S=true:=by
 cases k with
 | zero=>simp [shortScan,h]
 | succ k=>cases k<;>simp [shortScan,h]
lemma Yu {m y:ℕ} {S:List ℕ} (cl:Jg m S) (h:cleanWire m y∈S):y∈S:=by
 rcases QC m y with e | e<;>rw [e] at h
 . exact h
 . simpa using cl _ h
lemma Yv (m y:ℕ) (S:List ℕ):y∈cleanWire m y :: (cleanWire m y^^^m) :: S:=by
 rcases QC m y with h | h<;>simp [h]
lemma Steps.projectShort {m T q u A} (st:Steps m T q u A) (rows:List ℕ):∀ (S:List ℕ) (k:ℕ),Jg (bitsAt rows m) S → (∀ x∈A,bitsAt rows x∈S)->q ≤ k+u->shortScan (bitsAt rows m) (bitsAt rows T) k S=true:=by
 induction st with
 | done h=>intro S k _ cover _;exact YA (cover _ h) k
 | @un q u A a ha h ih =>
  intro S k cl cover cap
  apply ih S k cl _ (by omega)
  intro x hx
  rcases hx with rfl | hx
  . rw [bitsAt_xor];exact cl _ (cover a ha)
  . exact cover _ hx
 | @bi q u A d a b ha hb h ih =>
  intro S k cl cover cap
  let mask:=bitsAt rows m
  let v:=op d (bitsAt rows a) (bitsAt rows b)
  let y:=cleanWire mask v
  have ev:bitsAt rows (op d a b)=v:=bitsAt_op _ _ _ _
  by_cases used:y∈S
  . apply ih S k cl _ (by omega)
    intro x hx
    rcases hx with rfl | hx
    . rw [ev];exact Yu cl used
    . exact cover _ hx
  . have sign:=h.signCount
    have cov:∀ x∈insert (op d a b) A,bitsAt rows x∈y :: (y^^^mask) :: S:=by
     intro x hx
     rcases hx with rfl | hx
     . rw [ev];exact Yv _ _ _
     . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cover x hx))
    cases k with
    | zero=>omega
    | succ k =>
     have child:=ih _ k (Yw cl y) cov (by omega)
     cases k with
     | zero =>
      simp only [shortScan,List.contains_iff_mem,List.mem_cons] at child
      simp only [shortScan,Bool.or_eq_true,List.contains_iff_mem]
      rcases child with e | e | e
      . right;apply ZF (cover _ ha) (cover _ hb) d
        rcases QC mask v with ee | ee<;>dsimp [y] at e<;>rw [ee] at e
        . exact Or.inl e.symm
        . exact Or.inr e.symm
      . right;apply ZF (cover _ ha) (cover _ hb) d
        rcases QC mask v with ee | ee<;>dsimp [y] at e<;>rw [ee] at e
        . exact Or.inr e.symm
        . exact Or.inl (by simpa [v,mask] using e.symm)
      . exact Or.inl e
     | succ k =>
      simp only [shortScan,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
      exact Or.inr ⟨y,Z5 (cover _ ha) (cover _ hb) d,by simpa using used,child⟩
lemma ZP {m T k:ℕ} {S cover:List ℕ} (hT:T∉S) (hc:(cleanOptions m S).all (fun y=>S.contains y||cover.contains y)=true) (reject:∀ y∈cover,shortScan m T (k+1) (y :: (y^^^m) :: S)=false):shortScan m T (k+2) S=false:=by
 simp only [shortScan,Bool.or_eq_false_iff,List.any_eq_false]
 constructor
 . simpa using hT
 . intro y hy hnew
   have cases:=List.all_eq_true.1 hc y hy
   simp only [Bool.or_eq_true,List.contains_iff_mem] at cases
   rcases cases with old | h
   . simp [old] at hnew
   . simp [reject y h] at hnew
def smallBank:List Nat:=[0,255,170,85,204,51,240,15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first0:shortScan 255 23 2 (3 :: (3^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first1:shortScan 255 23 2 (5 :: (5^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first2:shortScan 255 23 2 (10 :: (10^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first3:shortScan 255 23 2 (12 :: (12^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first4:shortScan 255 23 2 (17 :: (17^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first5:shortScan 255 23 2 (34 :: (34^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first6:shortScan 255 23 2 (48 :: (48^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first7:shortScan 255 23 2 (63 :: (63^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first8:shortScan 255 23 2 (68 :: (68^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first9:shortScan 255 23 2 (80 :: (80^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first10:shortScan 255 23 2 (95 :: (95^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first11:shortScan 255 23 2 (119 :: (119^^^255) :: smallBank)=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ZN:shortScan 255 23 3 smallBank=false:=by
 apply ZP (cover:=[3,5,10,12,17,34,48,63,68,80,95,119]) (by decide +kernel) (by decide +kernel)
 intro y hy
 simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
 rcases hy with h | h | h | h | h | h | h | h | h | h | h | h
 . subst y;exact first0
 . subst y;exact first1
 . subst y;exact first2
 . subst y;exact first3
 . subst y;exact first4
 . subst y;exact first5
 . subst y;exact first6
 . subst y;exact first7
 . subst y;exact first8
 . subst y;exact first9
 . subst y;exact first10
 . subst y;exact first11
def Q2 (z:ℕ) (rows:List ℕ):Bool :=
 (bitsAt rows (mz z) == 255)&&(bitsAt rows (tz z) == 23) &&
 (rawL []).all (fun w=>smallBank.contains (bitsAt rows (w&&&mz z)))
lemma JU {z:ℕ} {rows:List ℕ} (check:Q2 z rows=true) (t:ℕ):HasGrade t (z,4):=by
 simp only [Q2,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at check
 obtain ⟨⟨hm,ht⟩,hw⟩:=check
 have fixed:smallBank.all (fun w=>smallBank.contains (w^^^255))=true:=by decide +kernel
 have cl:Jg (bitsAt rows (mz z)) smallBank:=by
  rw [hm]
  intro x hx
  exact List.contains_iff_mem.1 (List.all_eq_true.1 fixed x hx)
 intro q u _ hq st
 change q < 4+u at hq
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
 have cover:∀ x∈C (mz z) (WZ [] z),bitsAt rows x∈smallBank:=by
  intro x hx
  rcases hx with ⟨w,hw0,rfl⟩ | h
  . exact hw w hw0
  . simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    . rw [bitsAt_zero];decide
    . rw [hm];decide
 have done:=Steps.projectShort st rows smallBank 3 cl cover (by omega)
 rw [hm,ht,ZN] at done
 contradiction
def minorPart0 : List (ℕ × List ℕ):=[(1,[62,60,58,56,54,52,50,48]),(2,[61,60,57,56,45,44,41,40]),(4,[27,26,25,24,11,10,9,8]),(8,[39,38,37,36,35,34,33,32]),(10,[53,49,37,33,21,17,5,1]),(16,[15,14,13,12,11,10,9,8]),(20,[43,42,35,34,11,10,3,2]),(24,[39,38,37,36,35,34,33,32]),(32,[15,14,13,12,11,10,9,8]),(34,[29,25,21,17,13,9,5,1]),(36,[27,26,25,24,11,10,9,8]),(48,[15,14,13,12,11,10,9,8])]
lemma Y4 : minorPart0.all (fun p=>Q2 p.1 p.2) = true:=by decide +kernel
def minorPart1 : List (ℕ × List ℕ):=[(64,[15,13,11,9,7,5,3,1]),(66,[29,25,21,17,13,9,5,1]),(72,[39,37,35,33,7,5,3,1]),(74,[53,49,37,33,21,17,5,1]),(80,[15,13,11,9,7,5,3,1]),(88,[39,37,35,33,7,5,3,1]),(96,[15,13,11,9,7,5,3,1]),(98,[29,25,21,17,13,9,5,1]),(112,[15,13,11,9,7,5,3,1]),(128,[43,42,35,34,11,10,3,2]),(132,[43,42,35,34,11,10,3,2]),(144,[43,42,35,34,11,10,3,2])]
lemma Y5 : minorPart1.all (fun p=>Q2 p.1 p.2) = true:=by decide +kernel
def minorPart2 : List (ℕ × List ℕ):=[(148,[43,42,35,34,11,10,3,2]),(512,[15,14,13,12,11,10,9,8]),(514,[61,60,57,56,45,44,41,40]),(516,[27,26,25,24,11,10,9,8]),(528,[15,14,13,12,11,10,9,8]),(544,[15,14,13,12,11,10,9,8]),(548,[27,26,25,24,11,10,9,8]),(560,[15,14,13,12,11,10,9,8]),(1024,[62,60,58,56,54,52,50,48]),(1025,[62,60,58,56,54,52,50,48]),(2048,[39,38,37,36,35,34,33,32]),(2049,[62,60,58,56,54,52,50,48])]
lemma Y6 : minorPart2.all (fun p=>Q2 p.1 p.2) = true:=by decide +kernel
def minorPart3 : List (ℕ × List ℕ):=[(2050,[61,60,57,56,45,44,41,40]),(2056,[39,38,37,36,35,34,33,32]),(2064,[39,38,37,36,35,34,33,32]),(2072,[39,38,37,36,35,34,33,32]),(2560,[61,60,57,56,45,44,41,40]),(2562,[61,60,57,56,45,44,41,40]),(3072,[62,60,58,56,54,52,50,48]),(3073,[62,60,58,56,54,52,50,48])]
lemma Y7 : minorPart3.all (fun p=>Q2 p.1 p.2) = true:=by decide +kernel
def minorRows:=((minorPart0 ++ minorPart1) ++ (minorPart2 ++ minorPart3))
lemma KI : minorRows.all (fun p=>Q2 p.1 p.2) = true:=by simp only [minorRows,List.all_append,Y4,Y5,Y6,Y7,Bool.and_self]
def hasMinor (z:ℕ):Bool:=minorRows.any (fun p=>p.1 == z)
lemma minorGrade {z:ℕ} (h:hasMinor z=true) (t:ℕ):HasGrade t (z,4):=by
 obtain ⟨⟨f,rows⟩,hf,eq⟩:=List.any_eq_true.1 h
 have fe:f=z:=beq_iff_eq.1 eq
 subst f
 exact JU (List.all_eq_true.1 KI _ hf) t
end InversionFree
lemma Steps.applyMap {m n T q u S} (h:Steps m T q u S) (F:ℕ->ℕ) (transpose:Bool->Bool) (hneg:∀ x,F (x^^^m)=F x^^^n) (hop:∀ d x y,F (op d x y)=op (transpose d) (F x) (F y)):∀ {S':Set ℕ},(∀ x∈S,F x∈S')->Steps n (F T) q u S':=by
 induction h with
 | done hx=>intro _ hs;exact .done (hs _ hx)
 | un h _ ih =>
  intro S' hs
  refine .un (hs _ h) (ih ?_)
  rintro x (rfl | hx)
  . exact Or.inl (hneg _)
  . exact Or.inr (hs _ hx)
 | @bi _ _ _ d _ _ ha hb _ ih =>
  intro S' hs
  refine .bi (d:=transpose d) (hs _ ha) (hs _ hb) (ih ?_)
  rintro x (rfl | hx)
  . exact Or.inl (hop _ _ _)
  . exact Or.inr (hs _ hx)
def symMap (flip:Bool) (rows:List ℕ) (n x:ℕ):ℕ :=
 if flip then (InversionFree.bitsAt rows x&&&n)^^^n else InversionFree.bitsAt rows x&&&n
lemma dualMasks (d:Bool) (a b n:ℕ):((op d a b&&&n)^^^n)=op (!d) ((a&&&n)^^^n) ((b&&&n)^^^n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>cases ha:a.testBit i<;>cases hb:b.testBit i<;>cases hn:n.testBit i <;>
  simp [op,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,ha,hb,hn]
lemma posMasks (d:Bool) (a b n:ℕ):(op d a b&&&n)=op d (a&&&n) (b&&&n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>cases ha:a.testBit i<;>cases hb:b.testBit i<;>cases hn:n.testBit i <;>
  simp [op,Nat.testBit_or,Nat.testBit_and,ha,hb,hn]
lemma Jo (flip:Bool) (rows:List ℕ) (n:ℕ) (d:Bool) (a b:ℕ):symMap flip rows n (op d a b)=op (xor d flip) (symMap flip rows n a) (symMap flip rows n b):=by
 cases flip
 . simp only [symMap,Bool.false_eq_true,ite_false,Bool.bne_false,InversionFree.bitsAt_op,posMasks]
 . simp only [symMap,ite_true,Bool.bne_true,InversionFree.bitsAt_op,dualMasks]
lemma Zz (flip:Bool) {rows:List ℕ} {m n:ℕ} (incl:InversionFree.bitsAt rows m&&&n=n) (x:ℕ):symMap flip rows n (x^^^m)=symMap flip rows n x^^^n:=by
 have h1:(InversionFree.bitsAt rows x^^^InversionFree.bitsAt rows m)&&&n =
    (InversionFree.bitsAt rows x&&&n)^^^n:=by
  apply Nat.eq_of_testBit_eq;intro i
  have hi:=congrArg (fun k=>k.testBit i) incl
  simp only [Nat.testBit_and] at hi
  cases hn:n.testBit i
  . simp [Nat.testBit_and,Nat.testBit_xor,hn]
  . rw [hn,Bool.and_true] at hi
    simp [Nat.testBit_and,Nat.testBit_xor,hn,hi]
 cases flip
 . simp only [symMap,Bool.false_eq_true,ite_false,InversionFree.bitsAt_xor,h1]
 . simp only [symMap,ite_true,InversionFree.bitsAt_xor,h1]
def YL (flip:Bool) (rows:List ℕ) (src dest:ℕ):Bool :=
 let F:=symMap flip rows (mz dest)
 ((InversionFree.bitsAt rows (mz src)&&&mz dest) == mz dest)&&(F (tz src) == tz dest) &&
 (rawL []).all (fun x=>((rawL []).map (fun w=>w&&&mz dest)).contains (F (x&&&mz src)))
lemma HasGrade.of_imp {z h:ℕ} (hi:Imp [] z h):HasGrade 0 (z,h):=by
 intro q u hu hq hs
 have hu0:u=0:=by omega
 subst hu0
 exact hi q (by omega) hs.sol
lemma transferGrade {t h src dest:ℕ} {flip:Bool} {rows:List ℕ} (pass:YL flip rows src dest=true) (gr:HasGrade t (dest,h)):HasGrade t (src,h):=by
 let F:=symMap flip rows (mz dest)
 change (((InversionFree.bitsAt rows (mz src)&&&mz dest) == mz dest)&&(F (tz src) == tz dest) &&
   (rawL []).all (fun x=>((rawL []).map (fun w=>w&&&mz dest)).contains (F (x&&&mz src))))=true at pass
 simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at pass
 obtain ⟨⟨hm,ht⟩,hh⟩:=pass
 intro q u hu hq hs
 change Steps (mz src) (tz src) q u (C (mz src) (WZ [] src)) at hs
 apply gr q u hu hq
 rw [<- ht]
 refine hs.applyMap F (fun d=>xor d flip) (Zz flip hm) (Jo flip rows (mz dest)) ?_
 rintro x (hx | hx)
 . rcases hx with ⟨w,hw,rfl⟩
   rcases List.mem_map.1 (hh w hw) with ⟨w',hw',eq⟩
   exact Or.inl ⟨w',hw',eq.symm⟩
 . rcases hx with hx | hx
   . change x=0 at hx
     subst hx
     cases flip
     . exact Or.inr (Or.inl (by simp [F,symMap,InversionFree.bitsAt_zero]))
     . exact Or.inr (Or.inr (by simp [F,symMap,InversionFree.bitsAt_zero]))
   . change x=mz src at hx
     subst hx
     cases flip
     . exact Or.inr (Or.inr (by simp [F,symMap,hm]))
     . exact Or.inr (Or.inl (by simp [F,symMap,hm]))
lemma Jh {z Z k t h a b:ℕ} {d:Bool} {S S':Finset ℕ} (hn:mz z&&&mz Z=mz z) (hp:tz z≠0) (hnp:tz z≠mz z) (hg:HasGrade t (z,h)) (enough:k ≤ h+t) (hc:Cst (mz z) (op d a b)) (hSW:(S:Set ℕ)⊆WZ [] Z) (hb:Bi Z0 d a b S S') (hl:Live Z0 (mz Z) (tz Z) k t S') (hm:∀ j < k+1,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) S)):False:=by
 classical
 obtain ⟨q,u,hu,hq,hs⟩:=(hb.min hl (NoShort.of_noSol hm)).projectCount hn
  (by rw [QG hn];exact hp) (by rw [QG hn];exact hnp)
 have mem:op d a b∈S':=by
  obtain ⟨_,U,_,rfl,_⟩:=hb
  exact Finset.mem_insert_self _ _
 have pos:0 < (S'.filter (Cst (mz z))).card :=
  Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,hc⟩⟩
 have orig:Steps (mz z) (tz Z&&&mz z) q u (C (mz z) (Im (mz z) S)) :=
  hs.widen (QK hb.sub.2.2 (YM hc) subset_rfl)
 rw [QG hn] at orig
 exact hg q u hu (by change q < h+u;omega) (orig.widen (Qw (Kp hn hSW)))
namespace BinarySearch
lemma Q4 {rk:ℕ} {G:Bool->Bool} {h:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d d':Bool} {l o:ℕ} {a c:W} (allowed:G d'=true) (hp:binaryPairR rk G h (mkx d l o a) (mkx d l o c)=false):h (rkOf rk d' a.r c.r) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false:=by
 change ((Bool.rec (motive:=fun _=>Bool) false
  (stR (rkOf rk false a.r c.r) (fun r0=>h r0 a c (dfc d false l o a c) (dfc d false l o c a) (opW false a c).s (opW false a c).a (opW false a c).b)) (G false)) ||
  (Bool.rec (motive:=fun _=>Bool) false
  (stR (rkOf rk true a.r c.r) (fun r1=>h r1 a c (dfc d true l o a c) (dfc d true l o c a) (opW true a c).s (opW true a c).a (opW true a c).b)) (G true)))=false at hp
 simp only [bR,Qt,Bool.or_eq_false_iff] at hp
 cases d'
 . have h0:=hp.1;rwa [allowed,Bool.cond_true] at h0
 . have h1:=hp.2;rwa [allowed,Bool.cond_true] at h1
lemma K1 (rk:ℕ) (U:Bool->Bool) (f:ℕ->ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
   binaryNode rk U f d l m g e n z v go =
   bif Nat.ble n e then bif Nat.ble (Nat.succ n) e then bif Nat.ble (Nat.succ (Nat.succ n)) e then
     bif Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e then go (binaryPairR rk U (fun p=>modeF n e (mid (f p) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v)))
     else go (binaryPairR rk U (fun p=>hPTS (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
     else go (binaryPairR rk U (fun p=>hPS (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
     else go (binaryPairR rk U (fun p=>hPES (f p) l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
     else go (binaryPairR rk U (fun p=>modeF n e (mid (f p) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← Zv];unfold binaryNode modeF
 cases h0:Nat.ble n e
 . rfl
 . cases h1:Nat.ble (Nat.succ n) e
   . rfl
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e
     . rfl
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma node_sign {R':ℕ->ℕ} {rk:ℕ} {G:Bool->Bool} {f:ℕ->ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool} {go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=Qa t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (he:n ≤ e->e=k+1 - t) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hcod:∀ w∈v,w.r=R' w.s) (allowed:G d'=true) (hp:binaryNode rk G f d l m g e n z v go=false) :
   ∃ z' r,f (rkOf rk d' (R' x) (R' y)) z' r=false/\StOk P T l k t z' r S'/\∀ w∈r,(w.s=op d' x y/\w.r=0)\/w∈v:=by
 rw [K1] at hp;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hr_eq:rkOf rk d' a.r c.r=rkOf rk d' (R' a.s) (R' c.s):=by rw [hcod a ha,hcod c hc]
 have sp:∀ {H:ℕ->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool},go (binaryPairR rk G H) (v.map (mkx d l (wst d l v)))=false →
     H (rkOf rk d' (R' a.s) (R' c.s)) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false ∨
     H (rkOf rk d' (R' a.s) (R' c.s)) c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b=false:=by
   intro H h1;rcases hgo _ _ h1 a c ha hc rfl rfl rfl with h | h
   . have hg:=Q4 allowed h;rw [hr_eq] at hg;exact Or.inl hg
   . have hg:=Q4 allowed h;rw [Jm,hr_eq] at hg;exact Or.inr hg
 refine Kj X hs hm hk hd hn hSe he hb hl ha hc ?_;unfold KU
 cases h0:Nat.ble n e<;>simp only [h0,Bool.cond_false,Bool.cond_true] at hp ⊢
 . exact sp hp
 . cases h1:Nat.ble (Nat.succ n) e<;>simp only [h1,Bool.cond_false,Bool.cond_true] at hp ⊢
   . exact sp hp
   . cases h2:Nat.ble (Nat.succ (Nat.succ n)) e<;>simp only [h2,Bool.cond_false,Bool.cond_true] at hp ⊢
     . exact sp hp
     . cases h3:Nat.ble (Nat.succ (Nat.succ (Nat.succ n))) e<;>simp only [h3,Bool.cond_false,Bool.cond_true] at hp ⊢<;>exact sp hp
end sound
def SignedChoice (rk:ℕ) (R:ℕ->ℕ) (m T k t:ℕ) (S:Finset ℕ) (U:Prop) (A:Bool->ℕ->ℕ->Prop):Prop :=
 (Live R m T k t S/\U)\/∃ j d a b S1,k=j+1/\R a≠0/\R b≠0/\Bi Z0 d a b S S1/\LiveGe R rk (rkOf rk d (R a) (R b)) m T j t S1/\A d a b
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma JA {rk:ℕ} (hR:RR R) {U:Prop} {A:Bool->ℕ->ℕ->Prop} {K:ℕ} {f:ℕ->ℕ->ℕ->ℕ->List W->Bool} (hF:∀ (p k t z:ℕ) (v:List W) (S:Finset ℕ),f p k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s)->∀ k' ≤ k,LiveGe R rk p m T k' t S->NoShort m T k' t (C m ({x | R x≠0}∪(S:Set ℕ)))->False) {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀ w∈v,w.r=R w.s) (hlen:2 ≤ v.length) {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x | R x≠0}∪(S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S)) (choice:SignedChoice rk R m T k' t S U A) (h2:U->mvK (lookK l m g K) l m g k t 0 0 z v y=false) (h1:∀ d,∀ a∈v,∀ c∈v,a.s≠c.s->a.r≠0->c.r≠0->A d a.s c.s->∃ (G:Bool->Bool),∃ go:(L_meta_89179.X->L_meta_89179.X->Bool)->List L_meta_89179.X->Bool,G d=true/\binaryNode rk G (fun p'=>f p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v go=false/\∀ h,go h (v.map (mkx (Qa t) l (wst (Qa t) l v)))=false->h (mkx (Qa t) l (wst (Qa t) l v) a) (mkx (Qa t) l (wst (Qa t) l v) c)=false\/h (mkx (Qa t) l (wst (Qa t) l v) c) (mkx (Qa t) l (wst (Qa t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl,NoShort.of_noSol fun q hq hs=>hmW q hq (hs.mono le_rfl (Qw Set.subset_union_right))⟩
 have hcard:=hs.rep.card
 rcases choice with ⟨hlR,allow⟩ | ⟨k0,d,a,b,S1,rfl,ha,hb',hb,hl1,pairOk⟩
 . exact Zw X hR (fun hR'=>ZD X K hR') hs (fun w hw=>Or.inr (hcod w hw)) hlen (h2 allow) k' hk (QW ⟨hlR,hmin.2⟩) (hy.imp id fun ⟨q1,q2,q3⟩=>⟨q1,q2,NK.toR q3⟩)
 . obtain ⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1
   obtain ⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
   obtain ⟨G,go,allow,hg1,hg2⟩:=h1 d wa hwa wb hwb hb.1 (by rw [hcod wa hwa];exact ha) (by rw [hcod wb hwb];exact hb') pairOk
   obtain ⟨z',r,hf,hst,hmem⟩:=node_sign X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toLive hy) (JV hy) hb hl1.toLive (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw [hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hcod allow hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.toLive.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
     rcases hx' with rfl | hx'
     . exact Or.inl (Or.inl hne)
     . exact Or.inl (Or.inr hx')
   refine hF (rkOf rk d (R wa.s) (R wb.s)) _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 (NoShort.of_noSol ?_)
   . intro w hw;rcases hmem w hw with ⟨e1,e2⟩ | h;rw [e1,e2,hfr];exact hcod w h
   . intro q hq hs'
     refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx | hx) | hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma JB {rk:ℕ} (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ × Bool)} (h:∀ p∈M,binaryTop rk (fun d=>d == p.2.2) l m g K p.1 p.2.1 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀ w∈v,w.r=R w.s) {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x | R x≠0}∪(S:Set ℕ)))) (choice:SignedChoice rk R m T k' t S (∃ p∈M,Nat.beq p.2.1 1=true) (fun d a b=>∃ p∈M,(d == p.2.2)=true/\hb p.1 (a+b)=true)):False:=by
 have someMask:∃ p,p∈M:=by rcases choice with ⟨_,p,hp,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,p,hp,_⟩<;>exact ⟨p,hp⟩
 obtain ⟨p0,hp0⟩:=someMask
 have un:∀ p∈M,2 ≤ v.length/\tst (Qa t) l (k+1 - t) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq p.2.1 1)) true
    (binaryNode rk (fun d=>d == p.2.2) (fun p'=>look1 rk l m g K K p' (k - 1) t) (Qa t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp;have h:=h p hp
   change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mvK (lookK l m g K) l m g k t 0 0 z v y) (Nat.beq p.2.1 1)) true
    (binaryNode rk (fun d=>d == p.2.2) (fun p'=>look1 rk l m g K K p' (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw [bR,QQ] at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw [h0] at h;simp at h
   | false =>
    rw [h0,Bool.cond_false] at h
    refine ⟨?_,h⟩;by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,NoShort.of_noSol fun q hq hs=>hmW q hq (hs.mono le_rfl (Qw Set.subset_union_right))⟩
 obtain ⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk
 have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine JA X hR (rk:=rk) (K:=K) (f:=look1 rk l m g K K) (Q6 X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk choice ?_ ?_
 . rintro ⟨p,hp,hp1⟩;have:=(QJ X (un2 p hp)).2;rw [bR,hp1,Bool.cond_true] at this;exact this
 . rintro op a ha c hc hne har hcr ⟨p,hpM,hSign,hpb⟩
   refine ⟨_,_,hSign,(QJ X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=Jv hp
   have:Std.Symm (fun a b:L_meta_89179.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
    ⟨fun a b h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
    (QL (List.mem_map_of_mem ha) har) (QL (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_89179.X.s e)) hpb
end sound
lemma rejectSignedChoice {rk:ℕ} {Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ} (hp:pOk Z Q=true) (hL:L ≤ 15) (hk:k < L) (hI:∀ e∈Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z) (hl:Live Z0 (mz Z) (tz Z) k t S) (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z))) (M:List (ℕ × ℕ × Bool)) (choice:SignedChoice rk (RZ [] Z) (mz Z) (tz Z) k t S (∃ p∈M,Nat.beq p.2.1 1=true) (fun d a b=>∃ p∈M,(d == p.2.2)=true/\hb p.1 (a+b)=true)) (hchk:∀ p∈M,binaryCheck rk (fun d=>d == p.2.2) [] Q Z (L - 1) t p.1 p.2.1=false):False:=by
 classical
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e∈([]:List (ℕ × ℕ)),e∈six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,NoShort.of_noSol fun j hj hs=>lower j hj (hs.mono le_rfl (Qw hSW))⟩
 have hbd:∀ x∈S,x&&&mz Z=x:=by intro x hx;obtain ⟨w,_,rfl⟩:=hSW hx;rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj:∀ e∈Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
  intro e he;obtain ⟨⟨a,b⟩,c⟩:=hp2 e he;exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e∈Q,∀ q u,u ≤ t->q < e.2+u ->
    ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q u hu hq hs;have h3:=(hproj e he).1;rw [QG h3] at hs
  exact hI e he q u hu hq (hs.widen (Qw (Kp h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr [] Z=0\/pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=J4 (PZ Q) (mz Z) (rawL [])
 set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:=by rw [List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
  refine ⟨hnd,Finset.ext fun x=>?_⟩;rw [List.mem_toFinset,List.mem_map];constructor
  . rintro ⟨w,hw,rfl⟩;rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx;obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀ w∈v,WOk (PZ Q) w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact Y8 _ _ _
 have hcod:∀ w∈v,w.r=RZ [] Z w.s:=fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);rfl
 have hgood:∀ w∈v,Good (lz Z) w.s:=fun w hw=>by obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact JS (Zk hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1)∈Q:=by
  intro j hj;rw [hPlen] at hj;simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
  refine ⟨fun i hi=>Jz Z i hi,fun j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw [e1,QG h3.1];exact h3
  . rw [KP,List.length_map,hPlen];refine Qm fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
  intro j hj q u hu hq;obtain ⟨e1,e2⟩:=hPget j hj;have memj:j < Q.length:=by simpa [PZ] using hj
  have eqj:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
  change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t < L - 1+u at hq;rw [eqj] at hq;rw [e1];exact hno _ e2 q u hu (by omega)
 have hle:=QE X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v S:=by
  refine ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩;rw [ZW hwok,pk16,QP];intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
  intro i hli;right;rw [Qu];obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=Jz Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact ⟨w',hw',by rw [Qi,hli,QQ,hs];rfl⟩
 have hsz:=hm.size.1;have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr [] Z) v=true:=ZS (hpw.imp id fun h=>hrep.mem.1 h)
 have all:∀ p∈M,binaryTop rk (fun d=>d == p.2.2) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2.1 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v=false:=by
  intro p hpM;have h2:=hchk p hpM;simp only [binaryCheck,Jc,Qt,Qs] at h2
  have h3:=QT (by simp) h2 v hsub hcov;simp only [binaryStart,bR,hhas,hble,Bool.cond_true] at h3
  exact Qh X (f:=fun z r=>binaryTop rk (fun d=>d == p.2.2) (lz Z) (mz Z) _ (L - 1) p.1 p.2.1 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine JB X (RZ_R [] Z) (Kq [] Z) all hst hcod (by omega) hl ?_ choice
 intro q hq hs;rw [Jb] at hs;refine lower q hq (hs.mono le_rfl ?_)
 rintro x ((hx | hx) | hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
end BinarySearch
def ZG (D:List ℕ):Bool:=D.all (fun z =>
 ((mz z&&&mz 0) == mz z)&&!(tz z == 0)&&!(tz z == mz z))
def Qb (T:List (ℕ × ℕ)) (Z:ℕ):List (ℕ × ℕ) :=
 T.filter (fun e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1)&&!Nat.beq (mz e.1) (mz Z))
def JK (syms:List (Bool × List ℕ)) (M:List (ℕ × ℕ × Bool)) (D:List ℕ):Bool :=
 let raw:=(rawL []).map (fun x=>x&&&mz 0)
 let allowed:=fun d (a b:ℕ)=>M.any (fun p=>(d == p.2.2)&&hb p.1 (a+b))
 raw.all (fun a=>raw.all (fun b =>
  (a == b)||[false,true].all (fun d=>allowed d a b ||
   syms.any (fun sy =>
    let F:=symMap sy.1 sy.2 (mz 0)
    !(F a == F b)&&allowed (xor d sy.1) (F a) (F b)) ||
   D.any (fun z=>decide (Cst (mz z) (op d a b))))))
inductive StepsGe (R:ℕ->ℕ) (rk p m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T∈S->StepsGe R rk p m T 0 0 S
 | un {q u S a}:a∈S->StepsGe R rk p m T q u (insert (a^^^m) S)->StepsGe R rk p m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S->b∈S->(R a≠0->R b≠0->p ≤ rkOf rk d (R a) (R b)) ->
  StepsGe R rk p m T q u (insert (op d a b) S)->StepsGe R rk p m T (q+1) u S
lemma StepsGe.widen {R:ℕ->ℕ} {rk p m T q u S} (h:StepsGe R rk p m T q u S):∀ {S'},S⊆S'->StepsGe R rk p m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb hge _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) hge (ih (Set.insert_subset_insert hs))
lemma LiveGe.stepsGe {R:ℕ->ℕ} {rk p m T k t:ℕ} {S:Finset ℕ} (h:LiveGe R rk p m T k t S):StepsGe R rk p m T k t (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.widen ?_);intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ hge _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) hge (ih.widen ?_);intro x hx;simp at hx ⊢;tauto
lemma StepsGe.liveCount {R:ℕ->ℕ} {rk p m T q u S} (h:StepsGe R rk p m T q u S):∃ k t,∃ S0:Finset ℕ,k ≤ q/\t ≤ u/\u+k ≤ q+t/\(S0:Set ℕ)⊆S/\LiveGe R rk p m T k t S0:=by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx;simp at hx;rcases hx with rfl | ⟨h1,h2⟩;exact ha;exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb hge _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [Ju] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab hge (by rwa [Finset.insert_erase hg])⟩
    intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩;exact ha;exact hb;exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
lemma StepsGe.applyMap {R:ℕ->ℕ} {rk p m T q u S} (h:StepsGe R rk p m T q u S) (F G:ℕ->ℕ) (transpose:Bool->Bool) (hnegF:∀ x,F (x^^^m)=F x^^^m) (hopF:∀ d x y,F (op d x y)=op (transpose d) (F x) (F y)) (hnegG:∀ x,G (x^^^m)=G x^^^m) (hopG:∀ d x y,G (op d x y)=op (transpose d) (G x) (G y)) (htr:∀ d,transpose (transpose d)=d) (hinv:∀ x∈S,G (F x)=x) (hRk:∀ d x y,G (F x)=x->G (F y)=y->R (F x)≠0->R (F y)≠0->R x≠0/\R y≠0/\rkOf rk d (R x) (R y)=rkOf rk (transpose d) (R (F x)) (R (F y))):∀ {S':Set ℕ},(∀ x∈S,F x∈S')->StepsGe R rk p m (F T) q u S':=by
 induction h with
 | done hx=>intro _ hs;exact .done (hs _ hx)
 | @un q u S a ha _ ih =>
  intro S' hs
  have hinv':∀ x∈insert (a^^^m) S,G (F x)=x:=by
   rintro x (rfl | hx);rw [hnegF,hnegG,hinv a ha];exact hinv x hx
  refine .un (hs _ ha) (ih hinv' ?_)
  rintro x (rfl | hx);exact Or.inl (hnegF _);exact Or.inr (hs _ hx)
 | @bi q u S d a b ha hb hge _ ih =>
  intro S' hs
  have hinv':∀ x∈insert (op d a b) S,G (F x)=x:=by
   rintro x (rfl | hx);rw [hopF,hopG,htr,hinv a ha,hinv b hb];exact hinv x hx
  have hge':R (F a)≠0->R (F b)≠0->p ≤ rkOf rk (transpose d) (R (F a)) (R (F b)):=by
   intro hfa hfb
   obtain ⟨ha0,hb0,heq⟩:=hRk d a b (hinv a ha) (hinv b hb) hfa hfb
   rw [<- heq];exact hge ha0 hb0
  refine .bi (d:=transpose d) (hs _ ha) (hs _ hb) hge' (ih hinv' ?_)
  rintro x (rfl | hx);exact Or.inl (hopF _ _ _);exact Or.inr (hs _ hx)
def KV (syms:List (Bool × List ℕ)) (flip:Bool) (rows:List ℕ):Bool :=
 let raw:=(rawL []).map (fun x=>x&&&mz 0)
 let F:=symMap flip rows (mz 0)
 syms.any (fun sy'=>(sy'.1 == flip)&&raw.all (fun w=>symMap sy'.1 sy'.2 (mz 0) (F w) == w))
def ZV (rk:ℕ) (flip:Bool) (rows:List ℕ):Bool :=
 let raw:=(rawL []).map (fun x=>x&&&mz 0)
 let F:=symMap flip rows (mz 0)
 let pairs:=raw.map (fun a=>(RZ [] 0 a,RZ [] 0 (F a)))
 pairs.all (fun p=>pairs.all (fun q=>[false,true].all (fun d =>
  rkOf rk d p.1 q.1 == rkOf rk (xor d flip) p.2 q.2)))
set_option maxRecDepth 2000 in
lemma symFirstGe {rk:ℕ} {flip:Bool} {rows invRows:List ℕ} {S S1:Finset ℕ} {d:Bool} {a b k t:ℕ} (hok:YL flip rows 0 0=true) (hokG:YL flip invRows 0 0=true) (hinvW:((rawL []).map (fun x=>x&&&mz 0)).all (fun w=>symMap flip invRows (mz 0) (symMap flip rows (mz 0) w) == w)=true) (hrk:ZV rk flip rows=true) (sw:(S:Set ℕ)⊆WZ [] 0) (lower:∀ j < k+1,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) (hb:Bi Z0 d a b S S1) (hl:LiveGe (RZ [] 0) rk (rkOf rk d (RZ [] 0 a) (RZ [] 0 b)) (mz 0) (tz 0) k t S1) (hne:symMap flip rows (mz 0) a≠symMap flip rows (mz 0) b):∃ A B:Finset ℕ,(A:Set ℕ)⊆WZ [] 0/\Bi Z0 (xor d flip) (symMap flip rows (mz 0) a) (symMap flip rows (mz 0) b) A B/\LiveGe (RZ [] 0) rk (rkOf rk (xor d flip) (RZ [] 0 (symMap flip rows (mz 0) a)) (RZ [] 0 (symMap flip rows (mz 0) b))) (mz 0) (tz 0) k t B:=by
 classical
 let F:=symMap flip rows (mz 0)
 let G:=symMap flip invRows (mz 0)
 change (((InversionFree.bitsAt rows (mz 0)&&&mz 0) == mz 0)&&(F (tz 0) == tz 0) &&
  (rawL []).all (fun x=>((rawL []).map (fun w=>w&&&mz 0)).contains (F (x&&&mz 0))))=true at hok
 simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at hok
 obtain ⟨⟨hm,ht⟩,hh⟩:=hok
 change (((InversionFree.bitsAt invRows (mz 0)&&&mz 0) == mz 0)&&(G (tz 0) == tz 0) &&
  (rawL []).all (fun x=>((rawL []).map (fun w=>w&&&mz 0)).contains (G (x&&&mz 0))))=true at hokG
 simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at hokG
 obtain ⟨⟨hmG,_⟩,hhG⟩:=hokG
 have hW:∀ x∈WZ [] 0,F x∈WZ [] 0:=by
  rintro x ⟨w,hw,rfl⟩;rcases List.mem_map.1 (hh w hw) with ⟨w',hw',eq⟩;exact ⟨w',hw',eq.symm⟩
 have hWG:∀ x∈WZ [] 0,G x∈WZ [] 0:=by
  rintro x ⟨w,hw,rfl⟩;rcases List.mem_map.1 (hhG w hw) with ⟨w',hw',eq⟩;exact ⟨w',hw',eq.symm⟩
 have hGFW:∀ x∈WZ [] 0,G (F x)=x:=by
  rintro x ⟨w,hw,rfl⟩
  exact beq_iff_eq.1 (List.all_eq_true.1 hinvW (w&&&mz 0) (List.mem_map_of_mem hw))
 have hRkW:∀ d' x y,x∈WZ [] 0->y∈WZ [] 0 ->
   rkOf rk d' (RZ [] 0 x) (RZ [] 0 y)=rkOf rk (xor d' flip) (RZ [] 0 (F x)) (RZ [] 0 (F y)):=by
  rintro d' x y ⟨wx,hwx,rfl⟩ ⟨wy,hwy,rfl⟩
  have hxP:(RZ [] 0 (wx&&&mz 0),RZ [] 0 (F (wx&&&mz 0)))∈((rawL []).map (fun x=>x&&&mz 0)).map (fun a=>(RZ [] 0 a,RZ [] 0 (F a))) :=
   List.mem_map_of_mem (List.mem_map_of_mem hwx)
  have hyP:(RZ [] 0 (wy&&&mz 0),RZ [] 0 (F (wy&&&mz 0)))∈((rawL []).map (fun x=>x&&&mz 0)).map (fun a=>(RZ [] 0 a,RZ [] 0 (F a))) :=
   List.mem_map_of_mem (List.mem_map_of_mem hwy)
  have hrk':=hrk;unfold ZV at hrk';dsimp only at hrk'
  have h1:=List.all_eq_true.1 (List.all_eq_true.1 hrk' _ hxP) _ hyP
  exact beq_iff_eq.1 (List.all_eq_true.1 h1 d' (by cases d'<;>simp))
 have hRkStep:∀ d' x y,G (F x)=x->G (F y)=y->RZ [] 0 (F x)≠0->RZ [] 0 (F y)≠0 ->
   RZ [] 0 x≠0/\RZ [] 0 y≠0/\rkOf rk d' (RZ [] 0 x) (RZ [] 0 y)=rkOf rk (xor d' flip) (RZ [] 0 (F x)) (RZ [] 0 (F y)):=by
  intro d' x y hgx hgy hfx hfy
  have hxW:x∈WZ [] 0:=hgx ▸ hWG (F x) ((Jb [] 0).subset hfx)
  have hyW:y∈WZ [] 0:=hgy ▸ hWG (F y) ((Jb [] 0).subset hfy)
  exact ⟨(Jb [] 0).symm.subset hxW,(Jb [] 0).symm.subset hyW,hRkW d' x y hxW hyW⟩
 have htr:∀ d',xor (xor d' flip) flip=d':=fun d'=>by cases d'<;>cases flip<;>rfl
 have hinvS1:∀ x∈(S1:Set ℕ),G (F x)=x:=by
  intro x hx
  rcases Finset.mem_insert.1 (hb.sub.2.2 hx) with rfl | h
  . dsimp only [F,G];rw [Jo,Jo,htr];exact congrArg₂ (op d) (hGFW a (sw hb.sub.1)) (hGFW b (sw hb.sub.2.1))
  . exact hGFW x (sw h)
 let g:=op (xor d flip) (F a) (F b)
 have hpre:rkOf rk d (RZ [] 0 a) (RZ [] 0 b)=rkOf rk (xor d flip) (RZ [] 0 (F a)) (RZ [] 0 (F b)) :=
  hRkW d a b (sw hb.sub.1) (sw hb.sub.2.1)
 have projected:StepsGe (RZ [] 0) rk (rkOf rk d (RZ [] 0 a) (RZ [] 0 b)) (mz 0) (tz 0) k t (insert g (WZ [] 0)):=by
  rw [← ht]
  apply hl.stepsGe.applyMap F G (fun d'=>xor d' flip) (Zz flip hm) (Jo flip rows (mz 0)) (Zz flip hmG) (Jo flip invRows (mz 0)) htr hinvS1 hRkStep
  intro x hx
  rcases Finset.mem_insert.1 (hb.sub.2.2 hx) with rfl | h
  . exact Or.inl (Jo flip rows (mz 0) d a b)
  . exact Or.inr (hW _ (sw h))
 obtain ⟨k',u,B,kb,ub,ct,subB,live⟩:=projected.liveCount
 have useG:g∈B:=by
  by_contra skip
  apply lower k' (by omega)
  exact live.toLive.sol.mono le_rfl fun x hx=>Or.inl ((subB hx).resolve_left (fun e=>skip (e ▸ hx)))
 let U:=B.erase g
 let A:=insert (F a) (insert (F b) U)
 have swA:(A:Set ℕ)⊆WZ [] 0:=by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  . exact hW _ (sw hb.sub.1)
  rcases Finset.mem_insert.1 hx with rfl | hx
  . exact hW _ (sw hb.sub.2.1)
  obtain ⟨ne,mem⟩:=Finset.mem_erase.1 hx
  exact (subB mem).resolve_left ne
 have newGate:Bi Z0 (xor d flip) (F a) (F b) A B :=
  ⟨hne,U,rfl,(Finset.insert_erase useG).symm,al0 _ _ _⟩
 have bnd:k+1 ≤ k'+1:=by
  by_contra h
  exact lower (k'+1) (by omega) ((newGate.live live.toLive).sol.mono le_rfl (fun x hx=>Or.inl (swA hx)))
 have ek:k'=k:=by omega
 have eu:u=t:=by omega
 subst k' u
 rw [hpre] at live
 exact ⟨A,B,swA,newGate,live⟩
lemma JD {rk:ℕ} {Q:List (ℕ × ℕ)} {L k t:ℕ} {S:Finset ℕ} {syms:List (Bool × List ℕ)} {M:List (ℕ × ℕ × Bool)} {D:List ℕ} (pOK:pOk 0 Q=true) (hL:L ≤ 15) (hk:k < L) (known:∀ e∈Q,HasGrade t e) (lower:∀ j < k,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) k t S) (hSyms:∀ sy∈syms,YL sy.1 sy.2 0 0=true) (hSymRk:∀ sy∈syms,KV syms sy.1 sy.2=true/\ZV rk sy.1 sy.2=true) (good:ZG D=true) (cover:JK syms M D=true) (grades:∀ z∈D,HasGrade t (z,L - 2 - t)) (tested:∀ p∈M,BinarySearch.binaryCheck rk (fun d=>d == p.2.2) [] Q 0 (L - 1) t p.1 p.2.1=false) (normalRefute:Live (RZ [] 0) (mz 0) (tz 0) k t S->False):False:=by
 let col:=RZ [] 0
 let A:=fun d (a b:ℕ)=>∃ p∈M,(d == p.2.2)=true/\hb p.1 (a+b)=true
 let U:=∃ p∈M,Nat.beq p.2.1 1=true
 have finish {W:Finset ℕ} (hW:(W:Set ℕ)⊆WZ [] 0)
    (lv:Live Z0 (mz 0) (tz 0) k t W)
    (ch:BinarySearch.SignedChoice rk col (mz 0) (tz 0) k t W U A):False :=
   BinarySearch.rejectSignedChoice (rk:=rk) (Q:=Q) (Z:=0) (L:=L) pOK hL hk known hW lv lower M ch tested
 have colored {a:ℕ} (h:a∈WZ [] 0):col a≠0:=by rw [<- Jb [] 0] at h;exact h
 have noSmall:NoShort (mz 0) (tz 0) k t (C (mz 0) ({x | col x≠0}∪(S:Set ℕ))):=by
   refine NoShort.of_noSol fun q hq h=>?_
   rw [show {x | col x≠0}=WZ [] 0 from Jb [] 0] at h
   apply lower q hq (h.mono le_rfl (Qw (Set.union_subset (fun _ h=>h) sw)))
 rcases Z8 (RZ_R [] 0) (Kq [] 0) (hl.toGe0 col rk) noSmall with normal | ⟨j,d,a,b,B,ej,ha,hb',_,gate,after⟩
 . exact normalRefute normal
 have mem {x:ℕ} (hx:x∈S):x∈(rawL []).map (fun w=>w&&&mz 0):=by
   obtain ⟨w,hw,rfl⟩:=sw hx;exact List.mem_map_of_mem hw
 have h:=List.all_eq_true.1 (List.all_eq_true.1 cover a (mem gate.sub.1)) b (mem gate.sub.2.1)
 simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,
   beq_iff_eq,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at h
 rcases h with eq | hd
 . exact (gate.1 eq).elim
 rcases hd d (by cases d<;>decide) with (free | ⟨sy,hsy,hne,mapped⟩) | rest
 . exact finish sw hl (Or.inr ⟨j,d,a,b,B,ej,ha,hb',gate,after,by simpa only [A,beq_iff_eq] using free⟩)
 . subst ej
   obtain ⟨hinv,hrk⟩:=hSymRk sy hsy
   obtain ⟨sy',hsy',hsy'ok⟩:=List.any_eq_true.1 hinv
   obtain ⟨hfl,hinvW⟩:=Bool.and_eq_true_iff.1 hsy'ok
   have hfl':sy'.1=sy.1:=beq_iff_eq.1 hfl
   have hokG:YL sy.1 sy'.2 0 0=true:=hfl' ▸ hSyms sy' hsy'
   have hinvW':((rawL []).map (fun x=>x&&&mz 0)).all (fun w=>symMap sy.1 sy'.2 (mz 0) (symMap sy.1 sy.2 (mz 0) w) == w)=true:=hfl' ▸ hinvW
   obtain ⟨W,B',ws,g2,l2⟩:=symFirstGe (hSyms sy hsy) hokG hinvW' hrk sw lower gate after hne
   exact finish ws (g2.live l2.toLive) (Or.inr ⟨j,xor d sy.1,_,_,B',rfl,colored (ws g2.sub.1),
    colored (ws g2.sub.2.1),g2,l2,by simpa only [A,beq_iff_eq] using mapped⟩)
 . obtain ⟨z,hz,hconst⟩:=rest
   have test:=List.all_eq_true.1 good z hz
   simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at test
   obtain ⟨⟨hn,h0⟩,h1⟩:=test
   exact Jh hn h0 h1 (grades z hz) (by omega) hconst sw gate after.toLive
    (fun v hv hs=>lower v (by omega) (hs.mono le_rfl (Qw sw)))
lemma Q8 {Q:List (ℕ × ℕ)} {L k t:ℕ} {S:Finset ℕ} (pOK:pOk 0 Q=true) (hL:L ≤ 15) (hk:k < L) (known:∀ e∈Q,HasGrade t e) (lower:∀ j < k,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) (sw:(S:Set ℕ)⊆WZ [] 0) (hchk:BinarySearch.chk [] Q 0 (L - 1) t 0 1=false) (normal:Live (RZ [] 0) (mz 0) (tz 0) k t S):False:=by
 have h1:BinarySearch.binaryCheck Qr (fun d=>d == false) [] Q 0 (L - 1) t 0 1=false:=by
  have ha:=BinarySearch.binaryCheck_all [] Q 0 (L - 1) t 0 1
  have hu:∀ d:Bool,true=((d == false)||(d == true)):=fun d=>by cases d<;>rfl
  have h2:=BinarySearch.binaryCheck_union Qr hu [] Q 0 (L - 1) t 0 1
  rw [ha,hchk] at h2;exact (Bool.or_eq_false_iff.mp h2).1
 exact BinarySearch.rejectSignedChoice (rk:=Qr) (Q:=Q) (Z:=0) (L:=L) pOK hL hk known sw (normal.rel (fun _ _ _ _=>al0 _ _ _)) lower
  [(0,1,false)] (Or.inl ⟨normal,⟨(0,1,false),by simp,rfl⟩⟩)
  (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact h1)
def Qn (t:ℕ) (e:ℕ × ℕ):ℕ × ℕ :=
  (e.1,if InversionFree.hasMinor e.1 then max 4 (e.2 - t) else e.2 - t)
lemma QY {t:ℕ} {e:ℕ × ℕ} (base:Imp [] e.1 e.2):HasGrade t (Qn t e):=by
  rcases e with ⟨z,h⟩
  cases choice:InversionFree.hasMinor z with
  | false=>simpa [Qn,choice] using YH (t:=t) base
  | true =>
    by_cases low:h - t ≤ 4
    · simpa [Qn,choice,max_eq_left low] using InversionFree.minorGrade choice t
    · simpa [Qn,choice,max_eq_right (by omega:4 ≤ h - t)] using YH (t:=t) base
def QH (T:List (ℕ × ℕ)) (z g:ℕ):Bool :=
  T.any (fun e=>Nat.beq e.1 z && Nat.ble g e.2)
lemma Q0 {t z g:ℕ} {T:List (ℕ × ℕ)} (hT:∀ e ∈ T,HasGrade t e)
    (hc:QH T z g=true):HasGrade t (z,g):=by
  simp only [QH,List.any_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
  obtain ⟨⟨z',g'⟩,hm,rfl,hle⟩:=hc
  exact (hT _ hm).mono hle
noncomputable def Je (t:ℕ) (prevT curQ baseT:List (ℕ × ℕ)) (e:ℕ × ℕ × ℕ):Bool :=
  QH prevT e.1 e.2.2 &&
  baseT.any (fun b=>Nat.beq b.1 e.1 && Nat.beq (Qn t b).2 e.2.1) &&
  Nat.ble e.2.1 e.2.2 &&
  QR t (pr curQ e.1) e.1 e.2.1 (e.2.2 - e.2.1)
lemma QB {t:ℕ} {prevT curQ baseT:List (ℕ × ℕ)} {U:List (ℕ × ℕ × ℕ)}
    (ht:1 ≤ t) (hprev:∀ e ∈ prevT,HasGrade (t - 1) e)
    (hcur:∀ e ∈ curQ,HasGrade t e) (hbase:∀ e ∈ baseT,Imp [] e.1 e.2)
    (hok:U.all (Je t prevT curQ baseT)=true) :
    ∀ e ∈ U.map (fun x=>(x.1,x.2.2)),HasGrade t e:=by
  intro e he
  obtain ⟨⟨z,g0,g1⟩,hm,rfl⟩:=List.mem_map.1 he
  have h1:=List.all_eq_true.1 hok _ hm
  simp only [Je,Bool.and_eq_true,List.any_eq_true,Nat.beq_eq,Nat.ble_eq] at h1
  obtain ⟨⟨⟨hcov,⟨b,hb,hbz,hbg0⟩⟩,hle⟩,hlift⟩:=h1
  have hp:HasGrade (t - 1) (z,g0 + (g1 - g0)):=by
    rw [Nat.add_sub_of_le hle];exact Q0 hprev hcov
  have hw:HasGrade t (z,g0):=by
    have:=QY (t:=t) (hbase b hb)
    have heq:Qn t b=(z,g0):=Prod.ext hbz hbg0
    rwa [heq] at this
  have hQ:∀ x ∈ pr curQ z,HasGrade t x:=fun x hx=>hcur x (List.mem_of_mem_filter hx)
  have hres:=gradeLift ht hQ (g1 - g0) g0 hp hw hlift
  rwa [Nat.add_sub_of_le hle] at hres
lemma Qe {t:ℕ} {A B:List (ℕ × ℕ)} (ha:∀ e ∈ A,HasGrade t e) (hb:∀ e ∈ B,HasGrade t e) :
    ∀ e ∈ A ++ B,HasGrade t e:=fun e he=>(List.mem_append.1 he).elim (ha e) (hb e)
lemma ZH {t:ℕ} {A B:List (ℕ × ℕ)} (hA:∀ e ∈ A,HasGrade t e)
    (hsub:B.all (fun e=>QH A e.1 e.2)=true):∀ e ∈ B,HasGrade t e :=
  fun e he=>Q0 hA (List.all_eq_true.1 hsub e he)
noncomputable def Ji (z:ℕ) (c3 g1 g2 g3 g4:List (ℕ × ℕ)):Bool :=
  (tz z != 0) && (tz z != mz z) &&
  pOk z (Qb c3 z) && pOk z (Qb g1 z) && pOk z (Qb g2 z) &&
  pOk z (Qb g3 z) && pOk z (Qb g4 z) &&
  (chk [] (Qb c3 z) z 10 0 FF 1 == false) &&
  (BinarySearch.chk [] (Qb g1 z) z 10 1 FF 1 == false) &&
  (BinarySearch.chk [] (Qb g2 z) z 10 2 FF 1 == false) &&
  (BinarySearch.chk [] (Qb g3 z) z 10 3 FF 1 == false) &&
  (BinarySearch.chk [] (Qb g4 z) z 10 4 FF 1 == false) &&
  (chk [] (Qb c3 z) z 10 5 FF 1 == false) && (chk [] (Qb c3 z) z 10 6 FF 1 == false) &&
  (chk [] (Qb c3 z) z 10 7 FF 1 == false) && (chk [] (Qb c3 z) z 10 8 FF 1 == false) &&
  (chk [] (Qb c3 z) z 10 9 FF 1 == false) && (chk [] (Qb c3 z) z 10 10 FF 1 == false)
lemma Ze {z:ℕ} {c3 g1 g2 g3 g4:List (ℕ × ℕ)}
    (hc3:∀ e ∈ c3,Imp [] e.1 e.2)
    (hg1:∀ e ∈ g1,HasGrade 1 e) (hg2:∀ e ∈ g2,HasGrade 2 e)
    (hg3:∀ e ∈ g3,HasGrade 3 e) (hg4:∀ e ∈ g4,HasGrade 4 e)
    (htest:Ji z c3 g1 g2 g3 g4=true):Imp [] z 11:=by
  simp only [Ji,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at htest
  rcases htest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hp0⟩,hp1⟩,hp2⟩,hp3⟩,hp4⟩,hi0⟩,hi1⟩,hi2⟩,hi3⟩,hi4⟩,hi5⟩,hi6⟩,hi7⟩,hi8⟩,hi9⟩,hi10⟩
  intro q hq hsol
  obtain ⟨k,hk,t,S,hS,hl,hlow⟩:=Jk (Z:=z) h0 h1 hsol
  have hCS:C (mz z) (S:Set ℕ) ⊆ C (mz z) (WZ [] z):=by
    rintro x (hx | hx);exact Or.inl (hS hx);exact Or.inr hx
  have hm:Min Z0 (mz z) (tz z) k t S:=⟨hl,NoShort.of_noSol fun j hj h=>hlow j hj (h.mono le_rfl hCS)⟩
  have htk:=hm.size.2;have ht10:t ≤ 10:=by omega
  interval_cases t
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi0⟩)
  · exact BinarySearch.rejectMinimum (Q:=Qb g1 z) (Z:=z) (L:=11) hp1 (by decide) (by omega) (fun e he=>hg1 e (List.mem_of_mem_filter he)) hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi1)
  · exact BinarySearch.rejectMinimum (Q:=Qb g2 z) (Z:=z) (L:=11) hp2 (by decide) (by omega) (fun e he=>hg2 e (List.mem_of_mem_filter he)) hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi2)
  · exact BinarySearch.rejectMinimum (Q:=Qb g3 z) (Z:=z) (L:=11) hp3 (by decide) (by omega) (fun e he=>hg3 e (List.mem_of_mem_filter he)) hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi3)
  · exact BinarySearch.rejectMinimum (Q:=Qb g4 z) (Z:=z) (L:=11) hp4 (by decide) (by omega) (fun e he=>hg4 e (List.mem_of_mem_filter he)) hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi4)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi5⟩)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi6⟩)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi7⟩)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi8⟩)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi9⟩)
  · exact Ql (Q:=Qb c3 z) (Z:=z) (E:=[]) (L:=11) (Or.inl rfl) hp0 (by decide) (fun e he=>hc3 e (List.mem_of_mem_filter he)) (by omega) (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hi10⟩)
lemma KJ {z:ℕ} {c3 g1 g2 g3 g4:List (ℕ × ℕ)}
    (himp:Imp [] z 11) (hg1:∀ e ∈ g1,HasGrade 1 e)
    (htest:Ji z c3 g1 g2 g3 g4=true)
    (hs1:BinarySearch.chk [] (Qb g1 z) z 11 1 FF 1=false) :
    HasGrade 1 (z,11):=by
  simp only [Ji,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at htest
  rcases htest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,_⟩,hp1⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
  apply Yb himp h0 h1
  intro S hS hl
  exact BinarySearch.rejectMinimum (Q:=Qb g1 z) (Z:=z) (L:=12) hp1 (by decide) (by decide) (fun e he=>hg1 e (List.mem_of_mem_filter he)) hS hl himp [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hs1)
def gtbl0:List (ℕ × ℕ):=cut3
lemma Xd:∀ e ∈ gtbl0,HasGrade 0 e:=fun e he=>Zs (Qg e he)
def gt1l0U:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4)]
def gt1l0:List (ℕ × ℕ):=gt1l0U
def gt1l1U:List (ℕ × ℕ):=[]
def gt1l1L0:List (ℕ × ℕ × ℕ):=[(513,5,6),(1025,4,5),(2049,4,5),(10,4,5),(34,4,5),(66,4,5),(258,5,6),(514,4,5),(1026,5,6),(2050,4,5),(20,4,5),(36,4,5),(132,4,5),(516,4,5),(24,4,5),(72,4,5)]
def gt1l1L1:List (ℕ × ℕ × ℕ):=[(2056,4,5),(48,4,5),(80,4,5),(144,4,5),(528,4,5),(2064,4,5),(96,4,5),(544,4,5),(2560,4,5),(3072,4,5)]
def gt1l1:List (ℕ × ℕ):=((gt1l1L0.map (fun x=>(x.1,x.2.2))) ++ (gt1l1L1.map (fun x=>(x.1,x.2.2))))
def gt1l01:List (ℕ × ℕ):=gt1l1 ++ gt1l0
def gt1l2U:List (ℕ × ℕ):=[]
def gt1l2L0:List (ℕ × ℕ × ℕ):=[(1,7,8),(2,8,9),(4,7,8),(8,6,7),(16,7,8),(32,7,8),(64,5,6),(128,5,6),(256,6,7),(512,7,8),(1024,6,7),(2048,7,8)]
def gt1l2:List (ℕ × ℕ):=(gt1l2L0.map (fun x=>(x.1,x.2.2)))
def gtbl1:List (ℕ × ℕ):=gt1l2 ++ gt1l01
def table1:List (ℕ × ℕ):=pr gtbl1 0
def gt2l0U:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4)]
def gt2l0:List (ℕ × ℕ):=gt2l0U
def gt2l1U:List (ℕ × ℕ):=[]
def gt2l1L0:List (ℕ × ℕ × ℕ):=[(513,4,6),(1025,4,5),(2049,4,5),(10,4,5),(34,4,5),(66,4,5),(258,4,6),(514,4,5),(1026,4,6),(2050,4,5),(20,4,5),(36,4,5),(132,4,5),(516,4,5),(24,4,5),(72,4,5)]
def gt2l1L1:List (ℕ × ℕ × ℕ):=[(2056,4,5),(48,4,5),(80,4,5),(144,4,5),(528,4,5),(2064,4,5),(96,4,5),(544,4,5),(2560,4,5),(3072,4,5)]
def gt2l1:List (ℕ × ℕ):=((gt2l1L0.map (fun x=>(x.1,x.2.2))) ++ (gt2l1L1.map (fun x=>(x.1,x.2.2))))
def gt2l01:List (ℕ × ℕ):=gt2l1 ++ gt2l0
def gt2l2U:List (ℕ × ℕ):=[]
def gt2l2L0:List (ℕ × ℕ × ℕ):=[(1,6,8),(2,7,9),(4,6,8),(8,5,7),(16,6,8),(32,6,8),(64,4,6),(128,4,6),(256,5,7),(512,6,8),(1024,5,7),(2048,6,8)]
def gt2l2:List (ℕ × ℕ):=(gt2l2L0.map (fun x=>(x.1,x.2.2)))
def gtbl2:List (ℕ × ℕ):=gt2l2 ++ gt2l01
def table2:List (ℕ × ℕ):=pr gtbl2 0
def gt3l0U:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4)]
def gt3l0:List (ℕ × ℕ):=gt3l0U
def gt3l1U:List (ℕ × ℕ):=[]
def gt3l1L0:List (ℕ × ℕ × ℕ):=[(513,3,6),(1025,4,5),(2049,4,5),(10,4,5),(34,4,5),(66,4,5),(258,3,6),(514,4,5),(1026,3,6),(2050,4,5),(20,4,5),(36,4,5),(132,4,5),(516,4,5),(24,4,5),(72,4,5)]
def gt3l1L1:List (ℕ × ℕ × ℕ):=[(2056,4,5),(48,4,5),(80,4,5),(144,4,5),(528,4,5),(2064,4,5),(96,4,5),(544,4,5),(2560,4,5),(3072,4,5)]
def gt3l1:List (ℕ × ℕ):=((gt3l1L0.map (fun x=>(x.1,x.2.2))) ++ (gt3l1L1.map (fun x=>(x.1,x.2.2))))
def gt3l01:List (ℕ × ℕ):=gt3l1 ++ gt3l0
def gt3l2U:List (ℕ × ℕ):=[]
def gt3l2L0:List (ℕ × ℕ × ℕ):=[(1,5,7),(2,6,8),(4,5,8),(8,4,7),(16,5,8),(32,5,8),(64,4,6),(128,4,6),(256,4,7),(512,5,8),(1024,4,7),(2048,5,8)]
def gt3l2:List (ℕ × ℕ):=(gt3l2L0.map (fun x=>(x.1,x.2.2)))
def gtbl3:List (ℕ × ℕ):=gt3l2 ++ gt3l01
def table3:List (ℕ × ℕ):=pr gtbl3 0
def gt4l0U:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4)]
def gt4l0:List (ℕ × ℕ):=gt4l0U
def gt4l1U:List (ℕ × ℕ):=[(513,2),(1025,4),(2049,4),(10,4),(34,4),(66,4),(258,2),(514,4),(1026,2),(2050,4),(20,4),(36,4),(132,4),(516,4),(24,4),(72,4),(2056,4),(48,4),(80,4),(144,4),(528,4),(2064,4),(96,4),(544,4),(2560,4),(3072,4)]
def gt4l1:List (ℕ × ℕ):=gt4l1U
def gt4l01:List (ℕ × ℕ):=gt4l1 ++ gt4l0
def gt4l2U:List (ℕ × ℕ):=[]
def gt4l2L0:List (ℕ × ℕ × ℕ):=[(1,4,7),(2,5,8),(4,4,7),(8,4,7),(16,4,8),(32,4,8),(64,4,6),(128,4,6),(256,3,7),(512,4,8),(1024,4,7),(2048,4,7)]
def gt4l2:List (ℕ × ℕ):=(gt4l2L0.map (fun x=>(x.1,x.2.2)))
def gtbl4:List (ℕ × ℕ):=gt4l2 ++ gt4l01
def table4:List (ℕ × ℕ):=pr gtbl4 0
def rootSyms:List (Bool × List ℕ):=[]
def forbiddenGates:List ℕ:=[4096,8192,16384,32768,65536,131072,524288,1048576,2097152,67108864,536870912]
def killedGrades1:List (ℕ × ℕ):=forbiddenGates.map (fun z=>(z,11))
def table1Full:List (ℕ × ℕ):=killedGrades1 ++ table1
def table1p:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4),(513,6),(258,6),(1026,6),(1,8),(2,9),(4,8),(8,7),(16,8),(32,8),(512,8),(2048,8)]
def table2p:List (ℕ × ℕ):=[(3073,4),(74,4),(98,4),(2562,4),(148,4),(548,4),(88,4),(2072,4),(112,4),(560,4),(513,6),(258,6),(1026,6),(1,8),(2,9),(4,8),(8,7),(16,8),(32,8),(512,8),(2048,8)]
def rkG1:ℕ:=0x700000000090000101180000000000300008049c00000201800045609800000000000000000000000000000000f0000a0000000000000100000d0000000000014000000000000
noncomputable section
abbrev B1:=BinarySearch.binaryCheck rkG1
abbrev B2:=BinarySearch.binaryCheck2 rkG1
abbrev SC:=BinarySearch.sliceCheck
abbrev UB:=BinarySearch.unaryBucket
abbrev p0:=BinarySearch.par0
abbrev p1:=BinarySearch.par1
abbrev G1 (b:Bool) (m:ℕ):=B1 (fun d=>d == b) [] table1p 0 13 1 m 0=false
abbrev G2 (b:Bool) (m:ℕ) (P:Bool->ℕ->ℕ->Bool):=B2 (fun d=>d == b) false P [] table1p 0 13 1 m 0=false
abbrev GU (b:Bool) (m:ℕ):=B2 (fun d=>d == b) true (fun _ _ _=>false) [] table1p 0 13 1 m 0=false
abbrev R0 (b:Bool) (m:ℕ):=B1 (fun d=>d == b) [] (pr cut3 0) 0 12 0 m 0=false
abbrev CK (z:ℕ):=BinarySearch.chk [] (Qb gtbl1 z) z 11 1 FF 1=false
abbrev GI (z:ℕ):=Ji z cut3 gtbl1 gtbl2 gtbl3 gtbl4=true
abbrev HG:=HasGrade
abbrev LP:=List (ℕ × ℕ)
abbrev U (P:Prop):={_u:Unit//P}
abbrev LT:=Je
abbrev B2D:=BinarySearch.binaryCheck2 Qr
end
lemma KG:∀ sy∈rootSyms,KV rootSyms sy.1 sy.2=true /\ ZV rkG1 sy.1 sy.2=true:=by simp [rootSyms]
def r0M:List (ℕ × ℕ × Bool):=[(0x200000,0,false),(0x800000,0,false),(0x8,0,false),(0x80000,0,false),(0x1000000000,0,false),(0x800,0,true),(0x400000000,0,true),(0x200,0,true),(0x4000000,0,true),(0x2000000,0,true),(0x200000,0,true),(0x1,0,true),(0x20000,0,true),(0x80,0,true),(0x800000,0,true),(0x8,0,true),(0x80000,0,true),(0x1000000000,0,true),(0x8000,0,true)]
def g1M:List (ℕ × ℕ × Bool):=[(0x200000,0,false),(0x800000,0,false),(0x8,0,false),(0x80000,0,false),(0x1000000000,0,false),(0x800,0,true),(0x400000000,0,true),(0x200,0,true),(0x4000000,0,true),(0x2000000,0,true),(0x200000,0,true),(0x1,0,true),(0x20000,0,true),(0x80,0,true),(0x800000,0,true),(0x8,0,true),(0x80000,0,true),(0x1000000000,0,true),(0x8000,0,true)]
noncomputable section
set_option maxHeartbeats 0 in def w5:U (SC (UB 3) [] table1p 0 13 1 0 1=false):=⟨w4.1,by decide +kernel⟩
abbrev g1Un3:=w5.2
set_option maxHeartbeats 0 in def w6:U (G1 true 0x8000/\G1 true 0x4000000):=⟨w5.1,⟨by decide +kernel,by decide +kernel⟩⟩
abbrev g1g29:=w6.2.1
abbrev g1g19:=w6.2.2
set_option maxHeartbeats 0 in def w7:U (CK 2097152/\SC (UB 1) [] table1p 0 13 1 0 1=false):=⟨w6.1,⟨by decide +kernel,by decide +kernel⟩⟩
abbrev gc9s1:=w7.2.1
abbrev g1Un1:=w7.2.2
set_option maxHeartbeats 0 in def w8:U (G1 false 0x1000000000/\G1 false 0x80000):=⟨w7.1,⟨by decide +kernel,by decide +kernel⟩⟩
abbrev g1g13:=w8.2.1
abbrev g1g12:=w8.2.2
set_option maxHeartbeats 0 in def w9:U (BinarySearch.chk [] table2p 0 13 2 0 1=false/\G1 true 0x80):=⟨w8.1,⟨by decide +kernel,by decide +kernel⟩⟩
abbrev gcheck2u:=w9.2.1
abbrev g1g24:=w9.2.2
set_option maxHeartbeats 0 in def w10:U (CK 536870912/\(CK 16384/\CK 8192)):=⟨w9.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev gc17s1:=w10.2.1
abbrev gc2s1:=w10.2.2.1
abbrev gc1s1:=w10.2.2.2
set_option maxHeartbeats 0 in def w11:U (G2 true 0x2000000 (fun d _ _=>!d)/\(G1 true 0x80000/\G1 true 0x400000000)):=⟨w10.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev g1g20s0:=w11.2.1
abbrev g1g27:=w11.2.2.1
abbrev g1g16:=w11.2.2.2
set_option maxHeartbeats 0 in def w12:U (G1 true 0x200000/\(CK 65536/\G1 true 0x8)):=⟨w11.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev g1g21:=w12.2.1
abbrev gc4s1:=w12.2.2.1
abbrev g1g26:=w12.2.2.2
set_option maxHeartbeats 0 in def w13:U (G1 true 0x20000/\(SC (UB 5) [] table1p 0 13 1 0 1=false/\B2D (fun _=>true) true (fun _ _ _=>false) [] table2p 0 13 2 0x1fffffffff 0=false)):=⟨w12.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev g1g23:=w13.2.1
abbrev g1Un5:=w13.2.2.1
abbrev Xc:=w13.2.2.2
set_option maxHeartbeats 0 in def w14:U (B2D (fun _=>true) false (fun d x y=>!d&&p0 x y&&p1 x y) [] table2p 0 13 2 0x1fffffffff 0=false/\(B2D (fun _=>true) false (fun d x y=>!d&&p0 x y&&!p1 x y) [] table2p 0 13 2 0x1fffffffff 0=false/\B2D (fun _=>true) false (fun d x y=>!d&&!p0 x y&&p1 x y) [] table2p 0 13 2 0x1fffffffff 0=false)):=⟨w13.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev K6:=w14.2.1
abbrev K7:=w14.2.2.1
abbrev K8:=w14.2.2.2
set_option maxHeartbeats 0 in def w15:U (B2D (fun _=>true) false (fun d x y=>!d&&!p0 x y&&!p1 x y) [] table2p 0 13 2 0x1fffffffff 0=false/\(B2D (fun _=>true) false (fun d x y=>d&&p0 x y) [] table2p 0 13 2 0x1fffffffff 0=false/\B2D (fun _=>true) false (fun d x y=>d&&!p0 x y) [] table2p 0 13 2 0x1fffffffff 0=false)):=⟨w14.1,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev K9:=w15.2.1
abbrev Xa:=w15.2.2.1
abbrev Xb:=w15.2.2.2
set_option maxHeartbeats 0 in def w16:U ((SC (UB 2) [] table1p 0 13 1 0 1=false/\G1 false 0x8)/\(G2 true 0x800000 (fun d _ _=>!d)/\G1 false 0x800000)):=⟨w15.1,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev g1Un2:=w16.2.1.1
abbrev g1g11:=w16.2.1.2
abbrev g1g25s0:=w16.2.2.1
abbrev g1g10:=w16.2.2.2
set_option maxHeartbeats 0 in def w17:U ((CK 67108864/\G2 true 0x1000000000 (fun d x y=>!d&&p0 x y))/\(G2 true 0x1000000000 (fun d x y=>!d&&!p0 x y)/\G2 true 0x200 (fun d _ _=>!d))):=⟨w16.1,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev gc14s1:=w17.2.1.1
abbrev g1g28s0:=w17.2.1.2
abbrev g1g28s1:=w17.2.2.1
abbrev g1g18s0:=w17.2.2.2
set_option maxHeartbeats 0 in def w18:U ((G2 true 0x800 (fun d _ _=>!d)/\BinarySearch.chk [] table1p 0 12 1 0x1fffffffff 1=false)/\(G2 true 0x2000000 (fun d _ _=>d)/\G2 true 0x1 (fun d x y=>!d&&p0 x y))):=⟨w17.1,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩
abbrev g1g15s0:=w18.2.1.1
abbrev floor1p0:=w18.2.1.2
abbrev g1g20s1:=w18.2.2.1
abbrev g1g22s0:=w18.2.2.2
set_option maxHeartbeats 0 in def w19:U ((G2 true 0x1 (fun d x y=>!d&&!p0 x y)/\G2 true 0x1000000000 (fun d x y=>d&&p0 x y))/\(G2 true 0x1000000000 (fun d x y=>d&&!p0 x y)/\(CK 32768/\G1 false 0x200000))):=⟨w18.1,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩
abbrev g1g22s1:=w19.2.1.1
abbrev g1g28s2:=w19.2.1.2
abbrev g1g28s3:=w19.2.2.1
abbrev gc3s1:=w19.2.2.2.1
abbrev g1g6:=w19.2.2.2.2
set_option maxHeartbeats 0 in def w20:U ((R0 true 0x1000000000/\(G2 true 0x800000 (fun d _ _=>d)/\GU true 0x2000000))/\(G2 true 0x1 (fun d x y=>d&&p0 x y)/\(G2 true 0x1 (fun d x y=>d&&!p0 x y)/\GU true 0x1000000000))):=⟨w19.1,⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩
abbrev r0g28:=w20.2.1.1
abbrev g1g25s1:=w20.2.1.2.1
abbrev g1g20u0:=w20.2.1.2.2
abbrev g1g22s2:=w20.2.2.1
abbrev g1g22s3:=w20.2.2.2.1
abbrev g1g28u0:=w20.2.2.2.2
set_option maxHeartbeats 0 in def w21:U ((G2 true 0x200 (fun d _ _=>d)/\(G2 true 0x800 (fun d _ _=>d)/\gt3l2L0.all (LT 3 gtbl2 gt3l01 cut3)=true))/\((gt2l2L0.all (LT 2 gtbl1 gt2l01 cut3)=true/\GU true 0x1)/\(GU true 0x800000/\GI 2097152))):=⟨w20.1,⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩
abbrev g1g18s1:=w21.2.1.1
abbrev g1g15s1:=w21.2.1.2.1
abbrev gt3l2L0Ok:=w21.2.1.2.2
abbrev gt2l2L0Ok:=w21.2.2.1.1
abbrev g1g22u0:=w21.2.2.1.2
abbrev g1g25u0:=w21.2.2.2.1
abbrev KE:=w21.2.2.2.2
set_option maxHeartbeats 0 in def w22:U (((GU true 0x200/\GU true 0x800)/\(R0 true 0x800000/\(R0 true 0x1/\CK 131072)))/\((gt4l2L0.all (LT 4 gtbl3 gt4l01 cut3)=true/\(R0 true 0x8000/\R0 true 0x4000000))/\(R0 true 0x80/\(R0 true 0x2000000/\R0 false 0x80000)))):=⟨w21.1,⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩⟩
abbrev g1g18u0:=w22.2.1.1.1
abbrev g1g15u0:=w22.2.1.1.2
abbrev r0g25:=w22.2.1.2.1
abbrev r0g22:=w22.2.1.2.2.1
abbrev gc5s1:=w22.2.1.2.2.2
abbrev gt4l2L0Ok:=w22.2.2.1.1
abbrev r0g29:=w22.2.2.1.2.1
abbrev r0g19:=w22.2.2.1.2.2
abbrev r0g24:=w22.2.2.2.1
abbrev r0g20:=w22.2.2.2.2.1
abbrev r0g12:=w22.2.2.2.2.2
set_option maxHeartbeats 0 in def w23:U (((CK 524288/\(R0 true 0x400000000/\R0 true 0x200000))/\((R0 true 0x8/\R0 false 0x1000000000)/\(R0 true 0x200/\GI 65536)))/\(((R0 true 0x800/\R0 true 0x20000)/\(GI 536870912/\CK 1048576))/\((R0 false 0x8/\R0 true 0x80000)/\(GI 67108864/\BinarySearch.chk [] table3 0 13 3 0x1fffffffff 1=false)))):=⟨w22.1,⟨⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩⟩
abbrev gc7s1:=w23.2.1.1.1
abbrev r0g16:=w23.2.1.1.2.1
abbrev r0g21:=w23.2.1.1.2.2
abbrev r0g26:=w23.2.1.2.1.1
abbrev r0g13:=w23.2.1.2.1.2
abbrev r0g18:=w23.2.1.2.2.1
abbrev KA:=w23.2.1.2.2.2
abbrev r0g15:=w23.2.2.1.1.1
abbrev r0g23:=w23.2.2.1.1.2
abbrev YG:=w23.2.2.1.2.1
abbrev gc8s1:=w23.2.2.1.2.2
abbrev r0g11:=w23.2.2.2.1.1
abbrev r0g27:=w23.2.2.2.1.2
abbrev YF:=w23.2.2.2.2.1
abbrev gcheck3p0:=w23.2.2.2.2.2
set_option maxHeartbeats 0 in def w24:U (((((GI 16384/\R0 false 0x800000)/\(CK 4096/\GI 8192))/\((R0 false 0x200000/\GI 32768)/\(gt1l2L0.all (LT 1 gtbl0 gt1l01 cut3)=true/\GI 131072)))/\(((GI 524288/\GI 1048576)/\(GI 4096/\BinarySearch.chk [] table2p 0 12 2 0x1fffffffff 1=false))/\((gt3l1L0.all (LT 3 gtbl2 gt3l0 cut3)=true/\gt2l1L0.all (LT 2 gtbl1 gt2l0 cut3)=true)/\(gt1l1L0.all (LT 1 gtbl0 gt1l0 cut3)=true/\gt1l1L1.all (LT 1 gtbl0 gt1l0 cut3)=true))))/\((((gt2l1L1.all (LT 2 gtbl1 gt2l0 cut3)=true/\gt3l1L1.all (LT 3 gtbl2 gt3l0 cut3)=true)/\(chk [] (pr cut3 0) 0 12 5 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 12 6 0x1fffffffff 1=false))/\((chk [] (pr cut3 0) 0 12 7 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 12 8 0x1fffffffff 1=false)/\(chk [] (pr cut3 0) 0 12 9 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 12 10 0x1fffffffff 1=false)))/\(((chk [] (pr cut3 0) 0 12 11 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 12 12 0x1fffffffff 1=false)/\(gt1l0U.all (fun e=>cut3.any (fun b=>Nat.beq b.1 e.1&&Nat.beq (Qn 1 b).2 e.2))=true/\gt2l0U.all (fun e=>cut3.any (fun b=>Nat.beq b.1 e.1&&Nat.beq (Qn 2 b).2 e.2))=true))/\((gt3l0U.all (fun e=>cut3.any (fun b=>Nat.beq b.1 e.1&&Nat.beq (Qn 3 b).2 e.2))=true/\gt4l0U.all (fun e=>cut3.any (fun b=>Nat.beq b.1 e.1&&Nat.beq (Qn 4 b).2 e.2))=true)/\(gt4l1U.all (fun e=>cut3.any (fun b=>Nat.beq b.1 e.1&&Nat.beq (Qn 4 b).2 e.2))=true/\table1p.all (fun e=>QH table1Full e.1 e.2)=true))))):=⟨w23.1,⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩,⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩⟩⟩
abbrev Ky:=w24.2.1.1.1.1.1
abbrev r0g10:=w24.2.1.1.1.1.2
abbrev gc0s1:=w24.2.1.1.1.2.1
abbrev Kx:=w24.2.1.1.1.2.2
abbrev r0g6:=w24.2.1.1.2.1.1
abbrev Kz:=w24.2.1.1.2.1.2
abbrev gt1l2L0Ok:=w24.2.1.1.2.2.1
abbrev KB:=w24.2.1.1.2.2.2
abbrev KC:=w24.2.1.2.1.1.1
abbrev KD:=w24.2.1.2.1.1.2
abbrev Kw:=w24.2.1.2.1.2.1
abbrev floor2p0:=w24.2.1.2.1.2.2
abbrev gt3l1L0Ok:=w24.2.1.2.2.1.1
abbrev gt2l1L0Ok:=w24.2.1.2.2.1.2
abbrev gt1l1L0Ok:=w24.2.1.2.2.2.1
abbrev gt1l1L1Ok:=w24.2.1.2.2.2.2
abbrev gt2l1L1Ok:=w24.2.2.1.1.1.1
abbrev gt3l1L1Ok:=w24.2.2.1.1.1.2
abbrev floor5p0:=w24.2.2.1.1.2.1
abbrev floor6p0:=w24.2.2.1.1.2.2
abbrev floor7p0:=w24.2.2.1.2.1.1
abbrev floor8p0:=w24.2.2.1.2.1.2
abbrev floor9p0:=w24.2.2.1.2.2.1
abbrev floor10p0:=w24.2.2.1.2.2.2
abbrev floor11p0:=w24.2.2.2.1.1.1
abbrev floor12p0:=w24.2.2.2.1.1.2
abbrev gt1l0USub:=w24.2.2.2.1.2.1
abbrev gt2l0USub:=w24.2.2.2.1.2.2
abbrev gt3l0USub:=w24.2.2.2.2.1.1
abbrev gt4l0USub:=w24.2.2.2.2.1.2
abbrev gt4l1USub:=w24.2.2.2.2.2.1
abbrev table1pSub:=w24.2.2.2.2.2.2
set_option maxHeartbeats 0 in def w25:U ((((table2p.all (fun e=>QH table2 e.1 e.2)=true/\(ZG forbiddenGates=true/\JK rootSyms r0M forbiddenGates=true))/\(pOk 0 (pr cut3 0)=true/\(pOk 0 table1p=true/\pOk 0 table2p=true)))/\((pOk 0 table3=true/\(pOk 0 table4=true/\JK rootSyms g1M forbiddenGates=true))/\(BinarySearch.chk [] (pr cut3 0) 0 12 0 0 1=false/\(BinarySearch.chk [] table3 0 12 3 0x1fffffffff 1=false/\BinarySearch.chk [] table4 0 12 4 0x1fffffffff 1=false))))/\(((SC (UB 0) [] table1p 0 13 1 0 1=false/\(SC (UB 4) [] table1p 0 13 1 0 1=false/\BinarySearch.chk [] table4 0 13 4 0x1fffffffff 1=false))/\(chk [] (pr cut3 0) 0 13 5 0x1fffffffff 1=false/\(chk [] (pr cut3 0) 0 13 6 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 13 7 0x1fffffffff 1=false)))/\((chk [] (pr cut3 0) 0 13 8 0x1fffffffff 1=false/\(chk [] (pr cut3 0) 0 13 9 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 13 10 0x1fffffffff 1=false))/\(chk [] (pr cut3 0) 0 13 11 0x1fffffffff 1=false/\(chk [] (pr cut3 0) 0 13 12 0x1fffffffff 1=false/\chk [] (pr cut3 0) 0 13 13 0x1fffffffff 1=false))))):=⟨w24.1,⟨⟨⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩,⟨⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩,⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩⟩⟩⟩⟩
abbrev table2pSub:=w25.2.1.1.1.1
abbrev Jy:=w25.2.1.1.1.2.1
abbrev r0Cover:=w25.2.1.1.1.2.2
abbrev Zg:=w25.2.1.1.2.1
abbrev Xk:=w25.2.1.1.2.2.1
abbrev pOk0t2:=w25.2.1.1.2.2.2
abbrev pOk0t3:=w25.2.1.2.1.1
abbrev pOk0t4:=w25.2.1.2.1.2.1
abbrev g1Cover:=w25.2.1.2.1.2.2
abbrev r0Norm:=w25.2.1.2.2.1
abbrev floor3p0:=w25.2.1.2.2.2.1
abbrev floor4p0:=w25.2.1.2.2.2.2
abbrev g1Un0:=w25.2.2.1.1.1
abbrev g1Un4:=w25.2.2.1.1.2.1
abbrev gcheck4p0:=w25.2.2.1.1.2.2
abbrev gcheck5p0:=w25.2.2.1.2.1
abbrev gcheck6p0:=w25.2.2.1.2.2.1
abbrev gcheck7p0:=w25.2.2.1.2.2.2
abbrev gcheck8p0:=w25.2.2.2.1.1
abbrev gcheck9p0:=w25.2.2.2.1.2.1
abbrev K2:=w25.2.2.2.1.2.2
abbrev K3:=w25.2.2.2.2.1
abbrev K4:=w25.2.2.2.2.2.1
abbrev K5:=w25.2.2.2.2.2.2
end
lemma hgt1l0U:∀ e∈gt1l0U,HG 1 e:=by intro e he;have h:=List.all_eq_true.1 gt1l0USub e he;simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at h;obtain ⟨b,hb,h1,h2⟩:=h;have hw:=QY (t:=1) (Qg b hb);have heq:Qn 1 b=e:=Prod.ext h1 h2;rwa [heq] at hw
lemma hgt1l0:∀ e∈gt1l0,HG 1 e:=hgt1l0U
lemma hgt1l1L0:∀ e∈gt1l1L0.map (fun x=>(x.1,x.2.2)),HG 1 e:=QB (by omega) Xd hgt1l0 Qg gt1l1L0Ok
lemma hgt1l1L1:∀ e∈gt1l1L1.map (fun x=>(x.1,x.2.2)),HG 1 e:=QB (by omega) Xd hgt1l0 Qg gt1l1L1Ok
lemma hgt1l1:∀ e∈gt1l1,HG 1 e:=(Qe hgt1l1L0 hgt1l1L1)
lemma hgt1l01:∀ e∈gt1l01,HG 1 e:=Qe hgt1l1 hgt1l0
lemma hgt1l2L0:∀ e∈gt1l2L0.map (fun x=>(x.1,x.2.2)),HG 1 e:=QB (by omega) Xd hgt1l01 Qg gt1l2L0Ok
lemma hgt1l2:∀ e∈gt1l2,HG 1 e:=hgt1l2L0
lemma J2:∀ e∈gtbl1,HG 1 e:=Qe hgt1l2 hgt1l01
lemma theGrades1:∀ e∈table1,HG 1 e:=fun e he=>J2 e (List.mem_of_mem_filter (show e∈pr gtbl1 0 from he))
lemma hgt2l0U:∀ e∈gt2l0U,HG 2 e:=by intro e he;have h:=List.all_eq_true.1 gt2l0USub e he;simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at h;obtain ⟨b,hb,h1,h2⟩:=h;have hw:=QY (t:=2) (Qg b hb);have heq:Qn 2 b=e:=Prod.ext h1 h2;rwa [heq] at hw
lemma hgt2l0:∀ e∈gt2l0,HG 2 e:=hgt2l0U
lemma hgt2l1L0:∀ e∈gt2l1L0.map (fun x=>(x.1,x.2.2)),HG 2 e:=QB (by omega) J2 hgt2l0 Qg gt2l1L0Ok
lemma hgt2l1L1:∀ e∈gt2l1L1.map (fun x=>(x.1,x.2.2)),HG 2 e:=QB (by omega) J2 hgt2l0 Qg gt2l1L1Ok
lemma hgt2l1:∀ e∈gt2l1,HG 2 e:=(Qe hgt2l1L0 hgt2l1L1)
lemma hgt2l01:∀ e∈gt2l01,HG 2 e:=Qe hgt2l1 hgt2l0
lemma hgt2l2L0:∀ e∈gt2l2L0.map (fun x=>(x.1,x.2.2)),HG 2 e:=QB (by omega) J2 hgt2l01 Qg gt2l2L0Ok
lemma hgt2l2:∀ e∈gt2l2,HG 2 e:=hgt2l2L0
lemma Zt:∀ e∈gtbl2,HG 2 e:=Qe hgt2l2 hgt2l01
lemma theGrades2:∀ e∈table2,HG 2 e:=fun e he=>Zt e (List.mem_of_mem_filter (show e∈pr gtbl2 0 from he))
lemma hgt3l0U:∀ e∈gt3l0U,HG 3 e:=by intro e he;have h:=List.all_eq_true.1 gt3l0USub e he;simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at h;obtain ⟨b,hb,h1,h2⟩:=h;have hw:=QY (t:=3) (Qg b hb);have heq:Qn 3 b=e:=Prod.ext h1 h2;rwa [heq] at hw
lemma hgt3l0:∀ e∈gt3l0,HG 3 e:=hgt3l0U
lemma hgt3l1L0:∀ e∈gt3l1L0.map (fun x=>(x.1,x.2.2)),HG 3 e:=QB (by omega) Zt hgt3l0 Qg gt3l1L0Ok
lemma hgt3l1L1:∀ e∈gt3l1L1.map (fun x=>(x.1,x.2.2)),HG 3 e:=QB (by omega) Zt hgt3l0 Qg gt3l1L1Ok
lemma hgt3l1:∀ e∈gt3l1,HG 3 e:=(Qe hgt3l1L0 hgt3l1L1)
lemma hgt3l01:∀ e∈gt3l01,HG 3 e:=Qe hgt3l1 hgt3l0
lemma hgt3l2L0:∀ e∈gt3l2L0.map (fun x=>(x.1,x.2.2)),HG 3 e:=QB (by omega) Zt hgt3l01 Qg gt3l2L0Ok
lemma hgt3l2:∀ e∈gt3l2,HG 3 e:=hgt3l2L0
lemma Y1:∀ e∈gtbl3,HG 3 e:=Qe hgt3l2 hgt3l01
lemma Yp:∀ e∈table3,HG 3 e:=fun e he=>Y1 e (List.mem_of_mem_filter (show e∈pr gtbl3 0 from he))
lemma hgt4l0U:∀ e∈gt4l0U,HG 4 e:=by intro e he;have h:=List.all_eq_true.1 gt4l0USub e he;simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at h;obtain ⟨b,hb,h1,h2⟩:=h;have hw:=QY (t:=4) (Qg b hb);have heq:Qn 4 b=e:=Prod.ext h1 h2;rwa [heq] at hw
lemma hgt4l0:∀ e∈gt4l0,HG 4 e:=hgt4l0U
lemma hgt4l1U:∀ e∈gt4l1U,HG 4 e:=by intro e he;have h:=List.all_eq_true.1 gt4l1USub e he;simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at h;obtain ⟨b,hb,h1,h2⟩:=h;have hw:=QY (t:=4) (Qg b hb);have heq:Qn 4 b=e:=Prod.ext h1 h2;rwa [heq] at hw
lemma hgt4l1:∀ e∈gt4l1,HG 4 e:=hgt4l1U
lemma hgt4l01:∀ e∈gt4l01,HG 4 e:=Qe hgt4l1 hgt4l0
lemma hgt4l2L0:∀ e∈gt4l2L0.map (fun x=>(x.1,x.2.2)),HG 4 e:=QB (by omega) Y1 hgt4l01 Qg gt4l2L0Ok
lemma hgt4l2:∀ e∈gt4l2,HG 4 e:=hgt4l2L0
lemma Xe:∀ e∈gtbl4,HG 4 e:=Qe hgt4l2 hgt4l01
lemma Yq:∀ e∈table4,HG 4 e:=fun e he=>Xe e (List.mem_of_mem_filter (show e∈pr gtbl4 0 from he))
lemma YI:∀ sy∈rootSyms,YL sy.1 sy.2 0 0=true:=by simp [rootSyms]
lemma Yf {z:ℕ} (h:GI z):HG 0 (z,11):=HasGrade.of_imp (Ze Qg J2 Zt Y1 Xe h)
lemma Yg {z:ℕ} (h:GI z) (s:CK z):HG 1 (z,11):=KJ (Ze Qg J2 Zt Y1 Xe h) J2 h s
lemma gc0Gr0:HG 0 (4096,11):=Yf Kw
lemma gc0Gr1:HG 1 (4096,11):=Yg Kw gc0s1
lemma gc1Gr0:HG 0 (8192,11):=Yf Kx
lemma gc1Gr1:HG 1 (8192,11):=Yg Kx gc1s1
lemma gc2Gr0:HG 0 (16384,11):=Yf Ky
lemma gc2Gr1:HG 1 (16384,11):=Yg Ky gc2s1
lemma gc3Gr0:HG 0 (32768,11):=Yf Kz
lemma gc3Gr1:HG 1 (32768,11):=Yg Kz gc3s1
lemma gc4Gr0:HG 0 (65536,11):=Yf KA
lemma gc4Gr1:HG 1 (65536,11):=Yg KA gc4s1
lemma gc5Gr0:HG 0 (131072,11):=Yf KB
lemma gc5Gr1:HG 1 (131072,11):=Yg KB gc5s1
lemma gc7Gr0:HG 0 (524288,11):=Yf KC
lemma gc7Gr1:HG 1 (524288,11):=Yg KC gc7s1
lemma gc8Gr0:HG 0 (1048576,11):=Yf KD
lemma gc8Gr1:HG 1 (1048576,11):=Yg KD gc8s1
lemma gc9Gr0:HG 0 (2097152,11):=Yf KE
lemma gc9Gr1:HG 1 (2097152,11):=Yg KE gc9s1
lemma gc14Gr0:HG 0 (67108864,11):=Yf YF
lemma gc14Gr1:HG 1 (67108864,11):=Yg YF gc14s1
lemma gc17Gr0:HG 0 (536870912,11):=Yf YG
lemma gc17Gr1:HG 1 (536870912,11):=Yg YG gc17s1
lemma hForb0:∀ z∈forbiddenGates,HG 0 (z,11):=by
 intro z hz;simp only [forbiddenGates,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact gc0Gr0
 · exact gc1Gr0
 · exact gc2Gr0
 · exact gc3Gr0
 · exact gc4Gr0
 · exact gc5Gr0
 · exact gc7Gr0
 · exact gc8Gr0
 · exact gc9Gr0
 · exact gc14Gr0
 · exact gc17Gr0
lemma hForb1:∀ z∈forbiddenGates,HG 1 (z,11):=by
 intro z hz;simp only [forbiddenGates,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact gc0Gr1
 · exact gc1Gr1
 · exact gc2Gr1
 · exact gc3Gr1
 · exact gc4Gr1
 · exact gc5Gr1
 · exact gc7Gr1
 · exact gc8Gr1
 · exact gc9Gr1
 · exact gc14Gr1
 · exact gc17Gr1
lemma Yc:∀ e∈killedGrades1,HG 1 e:=fun e he=>by rcases List.mem_map.1 he with ⟨z,hz,rfl⟩;exact hForb1 z hz
lemma Yo:∀ e∈table1Full,HG 1 e:=Qe Yc theGrades1
lemma JL:∀ e∈table1p,HG 1 e:=ZH Yo table1pSub
lemma ZI:∀ e∈table2p,HG 2 e:=ZH theGrades2 table2pSub
lemma r0Tested:∀ p∈r0M,B1 (fun d=>d == p.2.2) [] (pr cut3 0) 0 12 0 p.1 p.2.1=false:=by
 intro p hp;simp only [r0M,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact r0g6
 · exact r0g10
 · exact r0g11
 · exact r0g12
 · exact r0g13
 · exact r0g15
 · exact r0g16
 · exact r0g18
 · exact r0g19
 · exact r0g20
 · exact r0g21
 · exact r0g22
 · exact r0g23
 · exact r0g24
 · exact r0g25
 · exact r0g26
 · exact r0g27
 · exact r0g28
 · exact r0g29
lemma JE {k t:ℕ} {S:Finset ℕ} (hk:k < 13) (hS:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) k t S) (hlow:∀ j<k,¬Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) (hc:chk [] (pr cut3 0) 0 12 t FF 1=false):False:=Ql (Q:=pr cut3 0) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) Zg (by decide) (fun e he=>Qg e (List.mem_of_mem_filter he)) hk (fun x hx=>Or.inl (hS hx)) hl hlow (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hc⟩)
lemma iroot:Imp [] 0 13:=by
 intro q hq hsol
 obtain ⟨k,hk,t,S,hS,hl,hlow⟩:=Jk (Z:=0) (by decide +kernel) (by decide +kernel) hsol
 have hCS:C (mz 0) (S:Set ℕ)⊆C (mz 0) (WZ [] 0):=by rintro x (hx | hx);exact Or.inl (hS hx);exact Or.inr hx
 have hm:Min Z0 (mz 0) (tz 0) k t S:=⟨hl,NoShort.of_noSol fun j hj h=>hlow j hj (h.mono le_rfl hCS)⟩
 have htk:=hm.size.2
 have ht12:t ≤ 12:=by omega
 interval_cases t
 · have hkn:∀ e∈pr cut3 0,HG 0 e:=fun e he=>HasGrade.of_imp (Qg e (List.mem_of_mem_filter he))
   exact JD (rk:=rkG1) (Q:=pr cut3 0) (L:=13) (k:=k) (t:=0) Zg (by decide) (by omega) hkn hlow hS hl YI KG Jy r0Cover hForb0 r0Tested (Q8 (Q:=pr cut3 0) (L:=13) (k:=k) (t:=0) Zg (by decide) (by omega) hkn hlow hS r0Norm)
 · exact BinarySearch.rejectMinimum (Q:=table1p) (Z:=0) (L:=13) Xk (by decide) (by omega) JL hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact floor1p0)
 · exact BinarySearch.rejectMinimum (Q:=table2p) (Z:=0) (L:=13) pOk0t2 (by decide) (by omega) ZI hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact floor2p0)
 · exact BinarySearch.rejectMinimum (Q:=table3) (Z:=0) (L:=13) pOk0t3 (by decide) (by omega) Yp hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact floor3p0)
 · exact BinarySearch.rejectMinimum (Q:=table4) (Z:=0) (L:=13) pOk0t4 (by decide) (by omega) Yq hS hl hlow [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact floor4p0)
 · exact JE (by omega) hS hl hlow floor5p0
 · exact JE (by omega) hS hl hlow floor6p0
 · exact JE (by omega) hS hl hlow floor7p0
 · exact JE (by omega) hS hl hlow floor8p0
 · exact JE (by omega) hS hl hlow floor9p0
 · exact JE (by omega) hS hl hlow floor10p0
 · exact JE (by omega) hS hl hlow floor11p0
 · exact JE (by omega) hS hl hlow floor12p0
lemma g1g15:G1 true 0x800:=BinarySearch.binaryJoin3 g1g15u0 g1g15s0 g1g15s1
lemma g1g18:G1 true 0x200:=BinarySearch.binaryJoin3 g1g18u0 g1g18s0 g1g18s1
lemma g1g20:G1 true 0x2000000:=BinarySearch.binaryJoin3 g1g20u0 g1g20s0 g1g20s1
lemma g1g22:G1 true 0x1:=BinarySearch.binaryJoin5 g1g22u0 g1g22s0 g1g22s1 g1g22s2 g1g22s3
lemma g1g25:G1 true 0x800000:=BinarySearch.binaryJoin3 g1g25u0 g1g25s0 g1g25s1
lemma g1g28:G1 true 0x1000000000:=BinarySearch.binaryJoin5 g1g28u0 g1g28s0 g1g28s1 g1g28s2 g1g28s3
lemma g1Tested:∀ p∈g1M,B1 (fun d=>d == p.2.2) [] table1p 0 13 1 p.1 p.2.1=false:=by
 intro p hp;simp only [g1M,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact g1g6
 · exact g1g10
 · exact g1g11
 · exact g1g12
 · exact g1g13
 · exact g1g15
 · exact g1g16
 · exact g1g18
 · exact g1g19
 · exact g1g20
 · exact g1g21
 · exact g1g22
 · exact g1g23
 · exact g1g24
 · exact g1g25
 · exact g1g26
 · exact g1g27
 · exact g1g28
 · exact g1g29
lemma g1Norm:BinarySearch.chk [] table1p 0 13 1 0 1=false:=by
 rw [←BinarySearch.sliceCheck_all]
 exact BinarySearch.sliceJoin BinarySearch.allUnaryBuckets (BinarySearch.sliceJoin (fun _=>rfl) g1Un0 (BinarySearch.sliceJoin (fun _=>rfl) g1Un1 g1Un2)) (BinarySearch.sliceJoin (fun _=>rfl) g1Un3 (BinarySearch.sliceJoin (fun _=>rfl) g1Un4 g1Un5))
lemma invalid1 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 1 S):False :=
 JD (rk:=rkG1) (Q:=table1p) (L:=14) (k:=13) (t:=1) Xk (by decide) (by decide) JL iroot sw hl YI KG Jy g1Cover hForb1 g1Tested (Q8 (Q:=table1p) (L:=14) (k:=13) (t:=1) Xk (by decide) (by decide) JL iroot sw g1Norm)
lemma gcheck2b:BinarySearch.chk [] table2p 0 13 2 0x1fffffffff 0=false:=by rw [←BinarySearch.binaryCheck_all];exact BinarySearch.binaryJoin7 Xc K6 K7 K8 K9 Xa Xb
lemma mFull2:mFull [(0,1),(FF,0)]=true:=by decide +kernel
lemma invalid2 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 2 S):False :=
 BinarySearch.rejectMinimum (Q:=table2p) (Z:=0) (L:=14) pOk0t2 (by decide) (by decide) ZI sw hl iroot [(0,1),(FF,0)] mFull2 (by intro p hp;simp only [List.mem_cons,List.not_mem_nil,or_false] at hp;rcases hp with rfl | rfl;exact gcheck2u;exact gcheck2b)
lemma invalid3 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 3 S):False :=
 BinarySearch.rejectMinimum (Q:=table3) (Z:=0) (L:=14) pOk0t3 (by decide) (by decide) Yp sw hl iroot [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact gcheck3p0)
lemma invalid4 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 4 S):False :=
 BinarySearch.rejectMinimum (Q:=table4) (Z:=0) (L:=14) pOk0t4 (by decide) (by decide) Yq sw hl iroot [(FF,1)] QA (by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact gcheck4p0)
lemma QU {t:ℕ} {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 t S) (hc:chk [] (pr cut3 0) 0 13 t FF 1=false):False:=Ql (Q:=pr cut3 0) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) Zg (by decide) (fun e he=>Qg e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨[(FF,1)],QA,by intro p hp;simp only [List.mem_singleton] at hp;subst hp;exact hc⟩)
lemma invalid5 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 5 S):False:=QU sw hl gcheck5p0
lemma invalid6 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 6 S):False:=QU sw hl gcheck6p0
lemma invalid7 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 7 S):False:=QU sw hl gcheck7p0
lemma invalid8 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 8 S):False:=QU sw hl gcheck8p0
lemma invalid9 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 9 S):False:=QU sw hl gcheck9p0
lemma invalid10 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 10 S):False:=QU sw hl K2
lemma invalid11 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 11 S):False:=QU sw hl K3
lemma invalid12 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 12 S):False:=QU sw hl K4
lemma invalid13 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 13 S):False:=QU sw hl K5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot_pos {t:ℕ} {S:Finset ℕ} (ht1:1 ≤ t) (hS:(S:Set ℕ)⊆C (mz 0) (WZ [] 0))
  (hl:Live Z0 (mz 0) (tz 0) 13 t S):False:=by
 have hm:Min Z0 (mz 0) (tz 0) 13 t S:=⟨hl,NoShort.of_noSol fun q hq so=>iroot q hq (so.mono le_rfl (by rintro x (hx | hx);exact hS hx;exact Or.inr hx))⟩
 have top:t ≤ 13:=hm.size.2
 have hbd:∀ x∈S,x &&& mz 0=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩ | hc
  · rw [Nat.and_assoc,Nat.and_self]
  · rcases hc with eq | eq
    · change x=0 at eq
      rw [eq,Nat.zero_and]
    · change x=mz 0 at eq
      rw [eq,Nat.and_self]
 have hT:tz 0 &&& mz 0=tz 0:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨ha,hb⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd
 have sw:(S:Set ℕ)⊆WZ [] 0:=by
  intro x hx
  rcases hS hx with h | hc
  · exact h
  · rcases hc with eq | eq
    · change x=0 at eq
      exact (ha (eq ▸ hx)).elim
    · change x=mz 0 at eq
      exact (hb (eq ▸ hx)).elim
 interval_cases t
 · exact invalid1 sw hl
 · exact invalid2 sw hl
 · exact invalid3 sw hl
 · exact invalid4 sw hl
 · exact invalid5 sw hl
 · exact invalid6 sw hl
 · exact invalid7 sw hl
 · exact invalid8 sw hl
 · exact invalid9 sw hl
 · exact invalid10 sw hl
 · exact invalid11 sw hl
 · exact invalid12 sw hl
 · exact invalid13 sw hl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m:ℕ)
def gv (w:List ℕ) (g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0 &&& w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0 ||| w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0 ^^^ m
 | _,_=>0
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (fun w g=>w ++ [gv m w g]) w
lemma Jj {S:Set ℕ} {w:List ℕ} (hw:∀ x∈w,x∈S) (h0:0∈S) (i:ℕ):w.getD i 0∈S:=by
 rw [List.getD_eq_getElem?_getD]
 by_cases h:i < w.length
 · rw [List.getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 · rw [List.getElem?_eq_none (by omega)];exact h0
lemma ex_sol {T:ℕ} (gs:List Gate):∀ (w:List ℕ) (S:Set ℕ),(∀ x∈w,x∈S)->0∈S->m∈S →
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) →
  (∃ i,(ex m gs w).getD i 0=T)->Sol Z0 m T gs.length S:=by
 induction gs with
 | nil =>
  rintro w S hw h0 _ _ ⟨i,rfl⟩
  exact .done (Jj hw h0 i)
 | cons g gs ih =>
  intro w S hw h0 hm hg hT
  have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=fun i=>Jj hw h0 i
  have stay:gv m w g∈S->Sol Z0 m T (g :: gs).length S:=fun h =>
    (ih (w ++ [gv m w g]) S (fun x hx=>by
     simp only [List.mem_append,List.mem_singleton] at hx
     rcases hx with hx | rfl
     · exact hw x hx
     · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
  have go:Sol Z0 m T gs.length (insert (gv m w g) S):=ih (w ++ [gv m w g]) _ (fun x hx=>by
     simp only [List.mem_append,List.mem_singleton] at hx
     rcases hx with hx | rfl
     · exact Or.inr (hw x hx)
     · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · match l with
    | []=>exact stay hm
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (al0 _ _ _) go
  · match l with
    | []=>exact stay h0
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (al0 _ _ _) go
  · match l with
    | []=>exact stay hm
    | i :: _=>exact .un (rd i) go
lemma gv_sub {w:List ℕ} (hw:∀ x∈w,x &&& m=x) (g:Gate):gv m w g &&& m=gv m w g:=by
 have rd:∀ i,w.getD i 0 &&& m=w.getD i 0:=fun i=>Jj (S:={x | x &&& m=x}) hw (by simp) i
 unfold gv
 split
 · simp
 · exact rd _
 · rw [Nat.and_assoc,rd]
 · simp
 · exact rd _
 · rw [Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw [Q3 (Nat.and_self m),rd]
 · simp
lemma ex_sub {gs:List Gate}:∀ {w:List ℕ},(∀ x∈w,x &&& m=x)->∀ x∈ex m gs w,x &&& m=x:=by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
  intro w hw
  refine ih (w:=w ++ [gv m w g]) fun x hx=>?_
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hw x hx
  · exact gv_sub m hw g
lemma Ya (w:List ℕ) (b i:ℕ):(w.map (fun x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]? <;> simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
   (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) :
   (gv m w g).testBit b=g.op.eval (g.inputs.map fun i=>(w.map (fun x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=fun _=>rfl
 have e2:∀ l,GateOp.or.eval l=l.any id:=fun _=>rfl
 have e3:∀ l,GateOp.not.eval l=!(l.headD false):=fun _=>rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Ya]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 rcases hop with rfl | rfl | rfl
 · match l,hlen with
   | [],_=>simp [gv,e1,hb]
   | [i],_=>simp [gv,e1]
   | [i,j],_=>simp [gv,e1]
 · match l,hlen with
   | [],_=>simp [gv,e2]
   | [i],_=>simp [gv,e2]
   | [i,j],_=>simp [gv,e2]
 · match l,hlen with
   | [],_=>simp [gv,e3,hb]
   | [i],_=>simp [gv,e3,hb]
   | [i,j],_=>simp [gv,e3,hb]
lemma ex_bit {b:ℕ} (hb:m.testBit b=true) (gs:List Gate):∀ (w:List ℕ),
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) →
  (ex m gs w).map (fun x=>x.testBit b) =
   gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (w.map (fun x=>x.testBit b)):=by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
  intro w hg
  rw [List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
  have:=ih (w ++ [gv m w g]) (fun x hx=>hg x (List.mem_cons_of_mem _ hx))
  rw [List.map_append] at this
  exact this
end circuit
def f (x:Fin 6->Bool):Bool:=(((((((((((x 1&&x 2)||((x 0&&x 1)&&x 3))||((x 0&&x 2)&&x 3))||((x 0&&x 2)&&x 4))||((x 0&&x 3)&&x 4))||((x 1&&x 3)&&x 4))||((x 0&&x 1)&&x 5))||((x 0&&x 2)&&x 5))||((x 1&&x 3)&&x 5))||((x 0&&x 4)&&x 5))||(((x 2&&x 3)&&x 4)&&x 5))
def EF:ℕ:=(((((((((((rawP.getD 1 0 &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok:EF &&& mz 0=tz 0:=by decide +kernel
lemma rawP_len:rawP.length=6:=rfl
lemma KT (b:ℕ):List.ofFn (fun v:Fin 6=>(rawP.getD v.val 0).testBit b)=rawP.map (fun x=>x.testBit b):=by
 apply List.ext_getElem
 · simp [rawP_len]
 · intro i h1 h2
   have:i < rawP.length:=by simpa using h2
   rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (fun v:Fin 6=>(rawP.getD v.val 0).testBit k):=by
 simp only [f,EF,Nat.testBit_or,Nat.testBit_and]
 rfl
theorem bridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
  (hf:∀ y:Fin 6->Bool,D.eval (List.ofFn y)=f y) :
  Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):=by
 obtain ⟨gates,out⟩:=D
 let row:ℕ->Fin 6->Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (· &&& mz 0)
 have hinit_sub:∀ x∈init,x &&& mz 0=x:=by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,_,rfl⟩:=hx
  rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀ x∈init,x∈C (mz 0) (WZ [] 0):=by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,hw,rfl⟩:=hx
  exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀ k,(mz 0).testBit k=true->init.map (fun x=>x.testBit k)=List.ofFn (row k):=by
  intro k hk
  simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true]
  rw [KT]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:=by
  rw [← EF_ok]
  have hsub:∀ x∈ex (mz 0) gates init,x &&& mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=Jj (S:={x | x &&& mz 0=x}) hsub (by simp) out
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (fun x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true]
   rw [← Ya,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
    (List.ofFn (row k))).getD out false=f (row k) at h
   rw [h]
   exact (f_bit k).symm
 exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
  hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  hD ⟨out,hout⟩
theorem fanInTwo_of {gates:List Gate} {o:ℕ}
  (h:∀ g∈gates,(g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not)/\g.inputs.length ≤ 2) :
  FanInTwo ⟨gates,o⟩:=by
 intro g hg;obtain ⟨ho,hl⟩:=h g hg
 exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
lemma K0 {T:ℕ} (m:ℕ) (gs:List Gate):∀ (w:List ℕ) (S:Set ℕ),
  (∀ x∈w,x∈S)->0∈S->m∈S →
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) →
  (∃ g∈gs,g.op=GateOp.not) →
  (∃ i,(ex m gs w).getD i 0=T) →
  Sol Z0 m T (gs.length - 1) S\/∃ t,1 ≤ t/\∃ S0:Finset ℕ,(S0:Set ℕ)⊆S/\Live Z0 m T gs.length t S0:=by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT
  have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=fun i=>Jj hw h0 i
  have hwm_stay:gv m w g∈S->∀ x∈w ++ [gv m w g],x∈S:=fun h x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx | rfl;exact hw x hx;exact h
  have hwm_ins:∀ x∈w ++ [gv m w g],x∈insert (gv m w g) S:=fun x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx | rfl;exact Or.inr (hw x hx);exact Or.inl rfl
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · have hnot':∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl | hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t,ht,S1,hS1,hl1⟩
     · exact Or.inl ((Sol.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
     · by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       · by_cases hab:w.getD i 0=w.getD j 0
         · have hsub:(S1:Set ℕ)⊆S:=fun x hx=>(hS1 hx).elim (fun e=>by subst e;rw [hab,Ju];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         · refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       · exact Or.inl (hl1.sol.mono le_rfl (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e ▸ hx))))
  · have hnot':∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl | hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[]⟩]) S (hwm_stay h0) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t,ht,S1,hS1,hl1⟩
     · exact Or.inl ((Sol.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
     · by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       · by_cases hab:w.getD i 0=w.getD j 0
         · have hsub:(S1:Set ℕ)⊆S:=fun x hx=>(hS1 hx).elim (fun e=>by subst e;rw [hab,Ju];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         · refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       · exact Or.inl (hl1.sol.mono le_rfl (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e ▸ hx))))
  · match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | i :: _ =>
     have go:=ex_sol m gs (w ++ [gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
     obtain ⟨k,hk,t,S1,hS1,hl1⟩:=go.live
     by_cases hz:w.getD i 0 ^^^ m∈S1
     · have hsub:((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)):Finset ℕ):Set ℕ)⊆S:=by
         intro x hx;simp at hx;rcases hx with rfl | ⟨h1,h2⟩;exact rd i;exact (hS1 h1).resolve_left h2
       have hlu:Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))):=Live.un (by rwa [Finset.insert_erase hz])
       by_cases hkeq:k=gs.length
       · subst hkeq;exact Or.inr ⟨t + 1,by omega,_,hsub,hlu⟩
       · exact Or.inl (hlu.sol.mono (by simp;omega) hsub)
     · exact Or.inl (hl1.sol.mono (by simp;omega) (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e ▸ hx))))
theorem KY (gates:List Gate) (o:ℕ) (hD:FanInTwo ⟨gates,o⟩) (hnot:∃ g∈gates,g.op=GateOp.not)
  (hf:∀ y:Fin 6->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y) :
  Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
  ∃ t,1 ≤ t/\∃ S0:Finset ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)/\Live Z0 (mz 0) (tz 0) gates.length t S0:=by
 let row:ℕ->Fin 6->Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (· &&& mz 0)
 have hinit_sub:∀ x∈init,x &&& mz 0=x:=by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,_,rfl⟩:=hx;rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀ x∈init,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀ k,(mz 0).testBit k=true->init.map (fun x=>x.testBit k)=List.ofFn (row k):=by intro k hk;simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true];rw [KT]
 have hout:(ex (mz 0) gates init).getD o 0=tz 0:=by
  rw [← EF_ok]
  have hsub:∀ x∈ex (mz 0) gates init,x &&& mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=Jj (S:={x | x &&& mz 0=x}) hsub (by simp) o
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (fun x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1;rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true];rw [← Ya,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (List.ofFn (row k))).getD o false=f (row k) at h
   rw [h];exact (f_bit k).symm
 exact K0 (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o,hout⟩
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target:(Fin 6->Bool)->Bool:=fun x=>Nat.testBit (4276808936 * 2 ^ 32 + 4007717056) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target:∀ x:Fin 6->Bool,f x=target x:=by
 decide +kernel
def witness:Circuit :=
 ⟨[⟨.or,[4,2]⟩,⟨.or,[0,4]⟩,⟨.and,[7,3]⟩,⟨.or,[3,0]⟩,⟨.and,[6,0]⟩,⟨.or,[1,4]⟩,⟨.and,[11,2]⟩,⟨.or,[1,10]⟩,⟨.and,[9,5]⟩,⟨.or,[12,8]⟩,⟨.or,[15,14]⟩,⟨.and,[12,14]⟩,⟨.and,[13,16]⟩,⟨.or,[17,18]⟩],19⟩
theorem Kn:Monotone2 witness:=by
 simp [Monotone2,witness]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval:∀ x:Fin 6->Bool,witness.eval (List.ofFn x)=target x:=by
 decide +kernel
theorem solve (s:ℕ) (h:HasCircuitSize 6 target s) :
   ∃ D:Circuit,Monotone2 D/\D.size ≤ s/\∀ x:Fin 6->Bool,D.eval (List.ofFn x)=target x:=by
 obtain ⟨⟨gates,o⟩,fits,size,computes⟩:=h
 have hsz:Circuit.size ⟨gates,o⟩=gates.length:=rfl
 have hws:witness.size=14:=rfl
 have hf:∀ y:Fin 6->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y:=fun y=>(computes y).trans (f_target y).symm
 by_cases hnot:∃ g∈gates,g.op=GateOp.not
 · have hge:14 ≤ gates.length:=by
    by_contra hlt
    by_cases hlt2:gates.length < 13
    · exact iroot gates.length hlt2 (bridge ⟨gates,o⟩ fits hf)
    · have heq:gates.length=13:=by omega
      rcases KY gates o fits hnot hf with hsol | ⟨t,ht1,S0,hS0,hl0⟩
      · exact iroot (gates.length - 1) (by omega) hsol
      · rw [heq] at hl0;exact iroot_pos ht1 hS0 hl0
   exact ⟨witness,Kn,by omega,witness_eval⟩
 · refine ⟨⟨gates,o⟩,fun g hg=>?_,size,computes⟩
   obtain ⟨ho,hl⟩:=fits g hg
   change g.op=GateOp.and\/g.op=GateOp.or\/g.op=GateOp.not at ho
   have hmono:g.op=GateOp.and\/g.op=GateOp.or:=by
    rcases ho with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hnot ⟨g,hg,h⟩).elim
   exact ⟨hmono,hl⟩
end sixin
end PEqualNP.Outside.L_meta_89179
namespace PEqualNP.Outside.L_meta_89179
theorem Ko : (∀ s : ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool=>Nat.testBit (4276808936 * 2 ^ 32 + 4007717056) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = Nat.testBit (4276808936 * 2 ^ 32 + 4007717056) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)):=by
  exact PEqualNP.Outside.L_meta_89179.solve
def xferQP : (Fin 6 → Bool) → Bool:=fun x=>Nat.testBit (4008241320 * 2 ^ 32 + 3969966208) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)
def xferQR : (Fin 6 → Bool) → Bool:=fun x=>Nat.testBit (4276808936 * 2 ^ 32 + 4007717056) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)
def xferQS : Fin 6 → Fin 6:=![1,2,0,3,5,4]
def xferQT : Fin 6 → Fin 6:=![2,0,1,3,5,4]
theorem xferQEa : ∀ x : Fin 6 → Bool,(!(xferQP (fun i=>!(x (xferQS i))))) = xferQR x:=by
  decide +kernel
theorem xferQEb : ∀ x : Fin 6 → Bool,(!(xferQR (fun i=>!(x (xferQT i))))) = xferQP x:=by
  decide +kernel
theorem xferQPtrue : xferQP (fun _=>true) = true:=by decide
theorem xferQRtrue : xferQR (fun _=>true) = true:=by decide
theorem xferQMain (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 xferQP s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = xferQP x :=
  XferQ7.dualPerm xferQP xferQR xferQS xferQT xferQEa xferQEb xferQPtrue xferQRtrue Ko s h
end PEqualNP.Outside.L_meta_89179

theorem PEqualNP.Outside.L_meta_89179 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3969966208) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3969966208) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_89179.xferQMain
