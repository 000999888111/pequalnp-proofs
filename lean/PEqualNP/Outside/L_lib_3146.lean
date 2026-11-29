import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_3146
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def advance (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl advance w
def bin (d : Bool) (g : Gate) : Bool := @decide (g.op = (if d then .and else .or)) (gateOpDecEq _ _) && decide (g.inputs.length=2)
def inv (g : Gate) := @decide (g.op=GateOp.not) (gateOpDecEq _ _)

theorem atAppend (w : List Bool) (b : Bool) (i : Nat) :
    (w++[b]).getD i false = if i=w.length then b else w.getD i false := by
  by_cases h : i<w.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,h,Nat.ne_of_lt h]
  · by_cases eq : i=w.length
    · subst i; simp [List.getD_eq_getElem?_getD,List.getElem?_append]
    · have big : (w++[b]).length ≤ i := by simp; omega
      rw [List.getD_eq_default _ _ big,if_neg eq,List.getD_eq_default _ _ (by omega)]

theorem runLen (gs : List Gate) (w : List Bool) : (run gs w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => change (run gs (advance w g)).length=_;rw [ih];simp [advance];omega

variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Col (α : Type) := Option α → Bool
def changed (d : Bool) (v : Col α) := Finset.univ.filter (fun a => v none=d ∧ v (some a)≠d)
def cols (w : Option α → List Bool) (i : Nat) (a : Option α) := (w a).getD i false
def extremal (d : Bool) (s : Nat → Col α) := ∀ i a, s i (some a)=d → s i none=d
def cost (gs : List Gate) (d : Bool) := (gs.filter (bin d)).length
def nots (gs : List Gate) := (gs.filter inv).length
def value (s : Nat → Col α) (g : Gate) (a : Option α) := g.op.eval (g.inputs.map fun i => s i a)
def validGate (g : Gate) := (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2

theorem extremalStep {s : Nat → Col α} {d : Bool} (ex : extremal d s) {g : Gate} (v : validGate g)
    (nn : g.op ≠ .not) (a : α) : value s g (some a)=d → value s g none=d := by
  obtain ⟨op,lg⟩ := v
  obtain ⟨op,ins⟩ := g
  rcases ins with _|⟨i,_|⟨j,_|⟨l,ls⟩⟩⟩
  · rcases op with h|h|h <;> simp_all [value]
  · rcases op with h|h|h <;> cases d <;> simp_all [value,GateOp.eval,extremal] <;> exact ex i a
  · have ei := ex i a; have ej := ex j a
    rcases op with h|h|h <;> cases d <;> simp_all [value,GateOp.eval] <;> grind
  · simp at lg

/-- A sensitive binary gate needs both parents only for an AND at true or an OR at false. -/
theorem select {s : Nat → Col α} {d : Bool} {g : Gate} (v : validGate g)
    (ex : g.op=.not → extremal d s) :
    ∃ P : Finset Nat, P.card ≤ 1+(bin d g).toNat ∧
      changed d (value s g) ⊆ P.biUnion (fun i => changed d (s i)) := by
  classical
  obtain ⟨op,ins⟩ := g
  obtain ⟨ho,lg⟩ := v
  change op=.and ∨ op=.or ∨ op=.not at ho
  change ins.length≤2 at lg
  rcases ins with _|⟨i,_|⟨j,_|⟨l,ls⟩⟩⟩
  · refine ⟨∅,by simp,?_⟩
    simp [changed,value]
  · rcases ho with rfl|rfl|rfl
    all_goals refine ⟨{i},by simp,?_⟩
    all_goals intro a ha; simp [changed,value,GateOp.eval] at ha ⊢
    all_goals first | exact ha | have h := ex rfl i a; cases d <;> cases e : s i none <;> cases f : s i (some a) <;> simp_all
  · rcases ho with rfl|rfl|rfl
    · cases d
      · let k := if s i none=false then i else j
        refine ⟨{k},by simp,?_⟩
        intro a ha
        cases e : s i none <;> cases f : s j none <;> cases u : s i (some a) <;> cases t : s j (some a) <;>
          simp_all [k,changed,value,GateOp.eval]
      · refine ⟨{i,j},(Finset.card_le_two).trans (by simp [bin]),?_⟩
        intro a ha
        cases e : s i none <;> cases f : s j none <;> cases u : s i (some a) <;> cases t : s j (some a) <;>
          simp_all [changed,value,GateOp.eval]
    · cases d
      · refine ⟨{i,j},(Finset.card_le_two).trans (by simp [bin]),?_⟩
        intro a ha
        cases e : s i none <;> cases f : s j none <;> cases u : s i (some a) <;> cases t : s j (some a) <;>
          simp_all [changed,value,GateOp.eval]
      · let k := if s i none=true then i else j
        refine ⟨{k},by simp,?_⟩
        intro a ha
        cases e : s i none <;> cases f : s j none <;> cases u : s i (some a) <;> cases t : s j (some a) <;>
          simp_all [k,changed,value,GateOp.eval]
    · refine ⟨{i},by simp,?_⟩
      intro a ha
      have h := ex rfl i a
      cases d <;> cases e : s i none <;> cases f : s i (some a) <;> simp_all [changed,value,GateOp.eval]
  · simp at lg
variable {α : Type} [Fintype α] [DecidableEq α]

def cap (d : Bool) (s : Nat → Col α) (k : Nat) :=
  ∀ F : Finset Nat, (F.biUnion (fun i => changed d (s i))).card ≤ F.card+k

/-- Replace the new wire in a set of observed wires by its selected parents, preserving sharing. -/
theorem capUpdate {s t : Nat → Col α} {d : Bool} {n k c : Nat} (old : cap d s k)
    (other : ∀ i, i≠n → t i=s i) (P : Finset Nat) (lp : P.card≤1+c)
    (sub : changed d (t n) ⊆ P.biUnion (fun i => changed d (s i))) : cap d t (k+c) := by
  intro F
  by_cases h : n∈F
  · let R := F.erase n ∪ P
    have inc : F.biUnion (fun i => changed d (t i)) ⊆ R.biUnion (fun i => changed d (s i)) := by
      intro a ha
      obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp ha
      by_cases eq : i=n
      · subst i
        obtain ⟨j,hj,u⟩ := Finset.mem_biUnion.mp (sub mem)
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_right _ hj,u⟩
      · rw [other i eq] at mem
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hi⟩),mem⟩
    have b := (Finset.card_le_card inc).trans (old R)
    have e := Finset.card_erase_add_one h
    have u : R.card ≤ (F.erase n).card+P.card := Finset.card_union_le ..
    omega
  · have same : F.biUnion (fun i => changed d (t i)) = F.biUnion (fun i => changed d (s i)) :=
      Finset.biUnion_congr rfl fun i hi => by rw [other i (by rintro rfl;exact h hi)]
    rw [same]
    exact (old F).trans (by omega)

theorem initialCap {d : Bool} {s : Nat → Col α} (h : ∀ i,(changed d (s i)).card≤1) : cap d s 0 := by
  intro F
  calc
    _ ≤ ∑ i∈F, (changed d (s i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈F, 1 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Before the unique NOT, all signals preserve the order from each trial to the baseline. -/
theorem certificate {d : Bool} (w : Option α → List Bool) (n : Nat) (len : ∀ a,(w a).length=n)
    (raw : ∀ i, (changed d (cols w i)).card≤1) (start : extremal d (cols w))
    (gs : List Gate) (valid : ∀ g∈gs,validGate g) (one : nots gs≤1) :
    let S := cols (fun a => run gs (w a))
    cap d S (cost gs d) ∧ (nots gs=0 → extremal d S) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨initialCap raw,fun _ => start⟩
  | append_singleton gs g ih =>
    let s := cols (fun a => run gs (w a))
    let t := cols (fun a => run (gs++[g]) (w a))
    let k := n+gs.length
    have countN : nots (gs++[g]) = nots gs+(inv g).toNat := by cases h : inv g <;> simp [nots,h]
    have countB : cost (gs++[g]) d = cost gs d+(bin d g).toNat := by cases h : bin d g <;> simp [cost,h]
    rw [countN] at one
    have vg := valid g (by simp)
    obtain ⟨capS,extS⟩ := ih (fun a ha => valid a (by simp [ha])) (by omega)
    have vals (i a) : t i a = if i=k then value s g a else s i a := by
      have snoc : run (gs++[g]) (w a)=advance (run gs (w a)) g := by simp [run,List.foldl_append]
      change (run (gs++[g]) (w a)).getD i false = _
      rw [snoc]
      rw [advance,atAppend,runLen,len]
      rfl
    have other (i) (h : i≠k) : t i=s i := funext fun a => by rw [vals,if_neg h]
    have last : t k=value s g := funext fun a => by simp only [vals,ite_true]
    have ex (h : g.op=.not) : extremal d s := by
      have nn : inv g=true := by simp [inv,h]
      rw [nn] at one
      change nots gs+1≤1 at one
      exact extS (by omega)
    obtain ⟨P,lp,sub⟩ := select vg ex
    change cap d t _ ∧ (_ → extremal d t)
    rw [countN,countB]
    refine ⟨capUpdate capS other P lp (last ▸ sub),?_⟩
    intro noneN i a ha
    by_cases eq : i=k
    · subst i
      rw [last] at ha ⊢
      apply extremalStep (extS (by omega)) vg _ a ha
      intro h
      have nn : inv g=true := by simp [inv,h]
      rw [nn] at noneN
      change nots gs+1=0 at noneN
      omega
    · rw [other i eq] at ha ⊢
      exact extS (by omega) i a ha

theorem tapBound {d : Bool} (w : Option α → List Bool) (n : Nat) (len : ∀ a,(w a).length=n)
    (raw : ∀ i, (changed d (cols w i)).card≤1) (start : extremal d (cols w))
    (C : Circuit) (valid : ∀ g∈C.gates,validGate g) (one : nots C.gates≤1) (tap : Nat)
    (base : (C.wires (w none)).getD tap false=d)
    (allChange : ∀ a : α, (C.wires (w (some a))).getD tap false≠d) :
    Fintype.card α ≤ 1+cost C.gates d := by
  have h := (certificate w n len raw start C.gates valid one).1 {tap}
  let s := cols (fun a => run C.gates (w a))
  have all : changed d (s tap) = Finset.univ := by
    ext a; simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact ⟨base,allChange a⟩
  change (({tap} : Finset Nat).biUnion (fun i => changed d (s i))).card ≤ _ at h
  simpa [all] using h

def realizes (m : Nat) (C : Circuit) := FanInTwo C ∧ ReadsBack (2*m+2) C ∧
  ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
    let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
    z.getD p.val false = decide (∀ i,x i=true ∧ y i=true) ∧
    z.getD q.val false = decide (∃ i,x i=true ∧ y i=true)

variable {α : Type} [Fintype α] [DecidableEq α]
def mark (d : Bool) (t : α) (a : Option α) := if a=some t then !d else d
def suite {m : Nat} (d : Bool) (l r : Fin m → α) (a : Option α) :=
  List.ofFn (fun i => mark d (l i) a) ++ List.ofFn (fun i => mark d (r i) a) ++ [false,true]

theorem column {m : Nat} (d : Bool) (l r : Fin m → α) (i : Nat) :
    (∃ b, cols (suite d l r) i = fun _ => b) ∨ (∃ a, cols (suite d l r) i=mark d a) := by
  by_cases hi : i<m
  · exact Or.inr ⟨l ⟨i,hi⟩,funext fun a => by simp [cols,suite,List.getD_eq_getElem?_getD,List.getElem?_append,hi,show i<m+m by omega]⟩
  · by_cases hj : i<m+m
    · have h : i-m<m := by omega
      exact Or.inr ⟨r ⟨i-m,h⟩,funext fun a => by simp [cols,suite,List.getD_eq_getElem?_getD,List.getElem?_append,hj,hi,h]⟩
    · exact Or.inl ⟨([false,true]:List Bool).getD (i-(m+m)) false,funext fun a => by simp [cols,suite,List.getD_eq_getElem?_getD,List.getElem?_append,hi,show ¬i-m<m by omega,Nat.sub_sub]⟩

theorem constraints {m : Nat} (d : Bool) (l r : Fin m → α) :
    (∀ i, (changed d (cols (suite d l r) i)).card ≤ 1) ∧ extremal d (cols (suite d l r)) := by
  constructor
  · intro i
    obtain ⟨b,h⟩|⟨a,h⟩ := column d l r i
    · simp [h,changed]
    · apply (Finset.card_le_card (t:={a}) ?_).trans (by simp)
      intro t ht
      by_contra ne
      have diff : t≠a := by simpa using ne
      simpa [h,changed,mark,diff] using ht
  · intro i a
    obtain ⟨b,h⟩|⟨t,h⟩ := column d l r i <;> simp [h,mark]

theorem bill (gs : List Gate) : cost gs true + cost gs false + nots gs ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    cases eq : g.op <;> by_cases h : g.inputs.length=2 <;>
      simp [cost,nots,List.filter_cons,bin,inv,eq,h] at ih ⊢ <;> omega

theorem lower {m : Nat} (C : Circuit) (real : realizes m C) (one : PEqualNP.NotBracket.notCount C ≤ 1) :
    2*m-1 ≤ cost C.gates true ∧ m-1 ≤ cost C.gates false ∧ 3*m-2+PEqualNP.NotBracket.notCount C ≤ C.size := by
  obtain ⟨fan,_,p,q,eval⟩ := real
  have legal (g) (hg : g∈C.gates) : validGate g := by
    obtain ⟨o,h⟩ := fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using o,h⟩
  have neq : PEqualNP.NotBracket.notCount C = nots C.gates := by rfl
  rw [neq] at one ⊢
  have top := constraints true (Sum.inl : Fin m → Fin m ⊕ Fin m) (Sum.inr : Fin m → Fin m ⊕ Fin m)
  have a := tapBound (suite true (Sum.inl : Fin m → Fin m ⊕ Fin m) Sum.inr) (2*m+2) (fun _ => by simp [suite];omega)
    top.1 top.2 C legal one p.val (by
      have e := (eval (fun i => mark true (Sum.inl (β:=Fin m) i) none) (fun i => mark true (Sum.inr (α:=Fin m) i) none)).1
      simpa [suite,mark] using e) (by
      intro t
      have e := (eval (fun i => mark true (Sum.inl (β:=Fin m) i) (some t)) (fun i => mark true (Sum.inr (α:=Fin m) i) (some t))).1
      change _ ≠ true
      unfold suite
      rw [e]
      simp only [ne_eq,decide_eq_true_eq]
      intro all
      cases t with
      | inl i => simpa [mark] using (all i).1
      | inr i => simpa [mark] using (all i).2)
  have bot := constraints false (id : Fin m → Fin m) id
  have b := tapBound (suite false (id : Fin m → Fin m) id) (2*m+2) (fun _ => by simp [suite];omega)
    bot.1 bot.2 C legal one q.val (by
      have e := (eval (fun i => mark false i none) (fun i => mark false i none)).2
      simpa [suite,mark] using e) (by
      intro t
      have e := (eval (fun i => mark false i (some t)) (fun i => mark false i (some t))).2
      simp only [suite,id_eq]
      rw [e]
      simp only [ne_eq,Bool.not_eq_false,decide_eq_true_eq]
      exact ⟨t,by simp [mark],by simp [mark]⟩)
  simp only [Fintype.card_sum,Fintype.card_fin] at a b
  have total := bill C.gates
  change _ ∧ _ ∧ _ ≤ C.gates.length
  omega
def push (C : Circuit) (op : GateOp) (u v : Nat) : Circuit := ⟨C.gates++[⟨op,[u,v]⟩],0⟩
def wire (C : Circuit) (z : List Bool) (i : Nat) := (C.wires z).getD i false
def ready (n : Nat) (C : Circuit) := FanInTwo C ∧ ReadsBack n C ∧ PEqualNP.NotBracket.notCount C=0
theorem pushSize (C : Circuit) (op : GateOp) (u v : Nat) : (push C op u v).size=C.size+1 := by simp [push,Circuit.size]
theorem keepReady {n : Nat} {C : Circuit} (h : ready n C) {op : GateOp} (ok : op=.and ∨ op=.or)
    {u v : Nat} (a : u<n+C.size) (b : v<n+C.size) : ready n (push C op u v) := by
  obtain ⟨f,back,nt⟩ := h
  constructor
  · intro g hg
    obtain hg|eq := List.mem_append.mp hg
    · exact f g hg
    · obtain rfl := List.mem_singleton.mp eq
      rcases ok with rfl|rfl <;> simp
  constructor
  · intro j hj i hi
    change j<(C.gates++[_]).length at hj
    have lg : j≤C.gates.length := by simpa [Nat.lt_succ_iff] using hj
    change i∈((C.gates++[_]).getD j _).inputs at hi
    by_cases lt : j<C.gates.length
    · apply back j lt i
      simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_append,lt] using hi
    · have eq : j=C.gates.length := by omega
      subst j
      simp [List.getD_eq_getElem?_getD,List.getElem?_append] at hi
      exact hi.elim (fun e => e ▸ a) (fun e => e ▸ b)
  · rcases ok with rfl|rfl <;> simpa [PEqualNP.NotBracket.notCount,push] using nt

theorem wirePush (C : Circuit) (op : GateOp) (u v i : Nat) (z : List Bool) :
    wire (push C op u v) z i = if i=z.length+C.size then op.eval [wire C z u,wire C z v] else wire C z i := by
  have eq : (push C op u v).wires z = (C.wires z) ++ [op.eval [wire C z u,wire C z v]] := by
    simp [push,Circuit.wires,List.foldl_append,wire]
  have len : (C.wires z).length=z.length+C.size := runLen _ _
  simp only [wire,eq,atAppend,len]

theorem wireOld {C : Circuit} {op : GateOp} {u v i : Nat} {z : List Bool} (h : i<z.length+C.size) :
    wire (push C op u v) z i=wire C z i := by rw [wirePush,if_neg (Nat.ne_of_lt h)]
theorem wireLast (C : Circuit) (op : GateOp) (u v : Nat) (z : List Bool) :
    wire (push C op u v) z (z.length+C.size)=op.eval [wire C z u,wire C z v] := by rw [wirePush,if_pos rfl]

theorem rawWire (C : Circuit) (z : List Bool) (i : Nat) (h : i<z.length) : wire C z i=z.getD i false := by
  suffices H : ∀ (gs : List Gate) (w : List Bool), i<w.length → (run gs w).getD i false=w.getD i false by
    exact H C.gates z h
  intro gs
  induction gs with
  | nil => intro w _;rfl
  | cons g gs ih =>
    intro w hw
    change (run gs (advance w g)).getD i false=_
    rw [ih _ (by simp [advance];omega)]
    rw [advance,atAppend,if_neg (Nat.ne_of_lt hw)]

def input {m : Nat} (x y : Fin m → Bool) := List.ofFn x ++ List.ofFn y ++ [false,true]
theorem inputLen {m} (x y : Fin m → Bool) : (input x y).length=2*m+2 := by simp [input];omega
theorem inputX {m} (x y : Fin m → Bool) (a : Fin m) : (input x y).getD a.val false=x a := by
  simp [input,List.getD_eq_getElem?_getD,List.getElem?_append,a.isLt]
theorem inputY {m} (x y : Fin m → Bool) (a : Fin m) : (input x y).getD (m+a.val) false=y a := by
  simp [input,List.getD_eq_getElem?_getD,List.getElem?_append,a.isLt,show ¬ m+a.val<m by omega]

def high {m : Nat} (k : Nat) (x y : Fin m → Bool) := decide (∀ i : Fin m,i.val<k → x i=true ∧ y i=true)
def low {m : Nat} (k : Nat) (x y : Fin m → Bool) := decide (∃ i : Fin m,i.val<k ∧ x i=true ∧ y i=true)
theorem highNext {m k : Nat} (lt : k<m) (x y : Fin m → Bool) :
    high (k+1) x y = (high k x y && (x ⟨k,lt⟩ && y ⟨k,lt⟩)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [high,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · intro h;exact ⟨fun i hi => h i (by omega),h ⟨k,lt⟩ (by simp)⟩
  · rintro ⟨h,last⟩ i hi
    by_cases eq : i.val=k
    · exact (show i=⟨k,lt⟩ from Fin.ext eq) ▸ last
    · exact h i (by omega)
theorem lowNext {m k : Nat} (lt : k<m) (x y : Fin m → Bool) :
    low (k+1) x y = (low k x y || (x ⟨k,lt⟩ && y ⟨k,lt⟩)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [low,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases eq : i.val=k
    · exact Or.inr ((show i=⟨k,lt⟩ from Fin.ext eq) ▸ h)
    · exact Or.inl ⟨i,by omega,h⟩
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨⟨k,lt⟩,by simp,h⟩


/-- Extend both taps by sharing the next pair product between one AND and one OR. -/
theorem build (m k : Nat) (hk : k+1≤m) :
    ∃ C : Circuit, ∃ p q : Nat, ready (2*m+2) C ∧ C.size=3*k+1 ∧
      p<2*m+2+C.size ∧ q<2*m+2+C.size ∧
      ∀ x y : Fin m → Bool, wire C (input x y) p=high (k+1) x y ∧ wire C (input x y) q=low (k+1) x y := by
  let n := 2*m+2
  induction k with
  | zero =>
    let nil : Circuit := ⟨[],0⟩
    let C := push nil .and 0 m
    have r : ready n nil := by
      refine ⟨?_,?_,rfl⟩
      · intro g hg
        exact False.elim (List.not_mem_nil hg)
      · intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
    have size : C.size=1 := by rfl
    refine ⟨C,n,n,keepReady r (Or.inl rfl) (by dsimp [n,nil,Circuit.size];omega) (by dsimp [n,nil,Circuit.size];omega),
      size,by dsimp [n];omega,by dsimp [n];omega,?_⟩
    intro x y
    let z := input x y
    let i : Fin m := ⟨0,by omega⟩
    have val : wire C z n = (x i && y i) := by
      have li : z.length+nil.size=n := by rw [inputLen];rfl
      rw [←li,wireLast]
      have a : wire nil z 0=x i := inputX x y i
      have b : wire nil z m=y i := by simpa [i,nil,wire,Circuit.wires,z] using inputY x y i
      simp [GateOp.eval,a,b]
    rw [show (0:Nat)+1=1 from rfl]
    change wire C z n = high 1 x y ∧ wire C z n=low 1 x y
    rw [val,highNext (k:=0) (by omega),lowNext (k:=0) (by omega)]
    simp [high,low,i]
  | succ k ih =>
    obtain ⟨C,p,q,good,size,hp,hq,values⟩ := ih (by omega)
    let a : Fin m := ⟨k+1,by omega⟩
    let u := n+C.size
    let A := push C .and a.val (m+a.val)
    let v := u+1
    let B := push A .and p u
    let w := u+2
    let D := push B .or q u
    have hA : A.size=C.size+1 := pushSize ..
    have hB : B.size=A.size+1 := pushSize ..
    have hD : D.size=B.size+1 := pushSize ..
    have xlt : a.val<n := by dsimp [a,n];omega
    have ylt : m+a.val<n := by dsimp [a,n];omega
    have gA : ready n A := keepReady good (Or.inl rfl) (by omega) (by omega)
    have gB : ready n B := keepReady gA (Or.inl rfl) (by dsimp [n] at *;omega) (by dsimp [u];omega)
    have gD : ready n D := keepReady gB (Or.inr rfl) (by dsimp [n] at *;omega) (by dsimp [u];omega)
    refine ⟨D,v,w,gD,by omega,by dsimp [v,u,n];omega,by dsimp [w,u,n];omega,?_⟩
    intro x y
    let z := input x y
    have len : z.length=n := inputLen x y
    have val := values x y
    change wire C z p=_ ∧ wire C z q=_ at val
    have pairAt : wire A z u = (x a && y a) := by
      have idx : u=z.length+C.size := by rw [len]
      rw [idx,wireLast]
      rw [show wire C z a.val=x a from (rawWire _ _ _ (by omega)).trans (inputX _ _ _),
        show wire C z (m+a.val)=y a from (rawWire _ _ _ (by omega)).trans (inputY _ _ _)]
      simp [GateOp.eval]
    have oldP : wire A z p=wire C z p := wireOld (by dsimp [n] at *;omega)
    have oldQ : wire A z q=wire C z q := wireOld (by dsimp [n] at *;omega)
    have andAt : wire B z v = high (k+1+1) x y := by
      rw [show v=z.length+A.size by dsimp [v,u];omega,wireLast,oldP,val.1,pairAt,highNext a.isLt]
      simp [GateOp.eval,a]
    have preQ : wire B z q=wire A z q := wireOld (by dsimp [n] at *;omega)
    have preU : wire B z u=wire A z u := wireOld (by dsimp [u];omega)
    have finalAnd : wire D z v=wire B z v := wireOld (by dsimp [v,u];omega)
    refine ⟨finalAnd.trans andAt,?_⟩
    change wire D z w=low (k+1+1) x y
    rw [show w=z.length+B.size by dsimp [w,u];omega,wireLast,preQ,oldQ,val.2,preU,pairAt,lowNext a.isLt]
    simp [GateOp.eval,a]

theorem upper (m : Nat) (hm : 2≤m) : ∃ C, realizes m C ∧ PEqualNP.NotBracket.notCount C=0 ∧ C.size=3*m-2 := by
  obtain ⟨C,p,q,⟨fan,back,nt⟩,size,hp,hq,vals⟩ := build m (m-1) (by omega)
  refine ⟨C,⟨fan,back,⟨p,hp⟩,⟨q,hq⟩,?_⟩,nt,by omega⟩
  intro x y
  simpa [wire,input,high,low,show m-1+1=m by omega] using vals x y
end PEqualNP.Outside.L_lib_3146


theorem PEqualNP.Outside.L_lib_3146 : ∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.and) (PEqualNP.MetaComplexity.NestedCover.gateOpDecEq g.op PEqualNP.CircuitLowerBounds.GateOp.and) && decide (g.inputs.length = 2))).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or) (PEqualNP.MetaComplexity.NestedCover.gateOpDecEq g.op PEqualNP.CircuitLowerBounds.GateOp.or) && decide (g.inputs.length = 2))).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro m hm
  dsimp only
  constructor
  · exact PEqualNP.Outside.L_lib_3146.upper m hm
  · intro C real one
    exact PEqualNP.Outside.L_lib_3146.lower C real one
