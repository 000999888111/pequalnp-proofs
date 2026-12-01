import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103076__k10_aux

namespace AtlasAntitone

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def banksLe (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private def appendGate (wires : List Bool) (gate : Gate) : List Bool :=
  wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)]

private theorem gateValueLe (gate : Gate) (op : gate.op = .and ∨ gate.op = .or)
    {x y : List Bool} (inputLe : banksLe x y)
    (oldTrue : gate.op.eval (gate.inputs.map fun i => x.getD i false) = true) :
    gate.op.eval (gate.inputs.map fun i => y.getD i false) = true := by
  rcases op with op | op <;> rw [op] at oldTrue ⊢ <;> simp [GateOp.eval] at oldTrue ⊢
  · intro i hi
    exact inputLe.2 i (oldTrue i hi)
  · obtain ⟨i, hi, active⟩ := oldTrue
    exact ⟨i, hi, inputLe.2 i active⟩

private theorem banksLe_appendGate (gate : Gate) (op : gate.op = .and ∨ gate.op = .or)
    {x y : List Bool} (inputLe : banksLe x y) :
    banksLe (appendGate x gate) (appendGate y gate) := by
  refine ⟨by simp [appendGate, inputLe.1], ?_⟩
  intro i oldTrue
  by_cases oldWire : i < x.length
  · have newWire : i < y.length := inputLe.1 ▸ oldWire
    rw [appendGate, List.getD_append _ _ _ _ oldWire] at oldTrue
    rw [appendGate, List.getD_append _ _ _ _ newWire]
    exact inputLe.2 i oldTrue
  · have notNewWire : ¬ i < y.length := inputLe.1 ▸ oldWire
    rw [appendGate, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt oldWire)] at oldTrue
    rw [appendGate, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt notNewWire), ← inputLe.1]
    cases h : i - x.length with
    | zero =>
      simp only [h, List.getD_cons_zero] at oldTrue ⊢
      exact gateValueLe gate op inputLe oldTrue
    | succ j => simp [h] at oldTrue

private theorem banksLe_fold (gates : List Gate)
    (basis : ∀ gate ∈ gates, gate.op = .and ∨ gate.op = .or) (x y : List Bool)
    (inputLe : banksLe x y) :
    banksLe (gates.foldl appendGate x) (gates.foldl appendGate y) := by
  induction gates generalizing x y with
  | nil => exact inputLe
  | cons gate rest ih =>
    exact ih (fun g hg => basis g (List.mem_cons_of_mem _ hg)) _ _
      (banksLe_appendGate gate (basis gate (by simp)) inputLe)

theorem eval_mono_noNot (circuit : Circuit) (fan : FanInTwo circuit)
    (noNot : ∀ gate ∈ circuit.gates, gate.op ≠ .not) {n : Nat} {x y : Fin n → Bool}
    (inputLe : ∀ i, x i = true → y i = true)
    (oldTrue : circuit.eval (List.ofFn x) = true) : circuit.eval (List.ofFn y) = true := by
  have basis (gate : Gate) (member : gate ∈ circuit.gates) :
      gate.op = .and ∨ gate.op = .or := by
    have ops := (fan gate member).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
    rcases ops with gateAnd | gateOr | gateNot
    · exact Or.inl gateAnd
    · exact Or.inr gateOr
    · exact (noNot gate member gateNot).elim
  have inputBanks : banksLe (List.ofFn x) (List.ofFn y) := by
    refine ⟨by simp, ?_⟩
    intro i active
    by_cases inRange : i < n
    · have inX : i < (List.ofFn x).length := by simpa using inRange
      have inY : i < (List.ofFn y).length := by simpa using inRange
      rw [List.getD_eq_getElem _ _ inX, List.getElem_ofFn] at active
      rw [List.getD_eq_getElem _ _ inY, List.getElem_ofFn]
      exact inputLe ⟨i, inRange⟩ active
    · have missing : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt inRange
      rw [List.getD_eq_default _ _ missing] at active
      contradiction
  exact (banksLe_fold circuit.gates basis _ _ inputBanks).2 circuit.output oldTrue

theorem exists_not_of_drop (circuit : Circuit) (fan : FanInTwo circuit)
    {n : Nat} {x y : Fin n → Bool} (inputLe : ∀ i, x i = true → y i = true)
    (oldTrue : circuit.eval (List.ofFn x) = true)
    (newFalse : circuit.eval (List.ofFn y) = false) :
    ∃ gate ∈ circuit.gates, gate.op = .not := by
  by_contra absent
  have noNot : ∀ gate ∈ circuit.gates, gate.op ≠ .not :=
    fun gate member isNot => absent ⟨gate, member, isNot⟩
  have inconsistent := eval_mono_noNot circuit fan noNot inputLe oldTrue
  rw [newFalse] at inconsistent
  contradiction

theorem exists_not_of_constant_drop (circuit : Circuit) (fan : FanInTwo circuit)
    {n : Nat} {f : (Fin n → Bool) → Bool}
    (compute : ∀ x, circuit.eval (List.ofFn x) = f x)
    (atZero : f (fun _ => false) = true) (atOne : f (fun _ => true) = false) :
    ∃ gate ∈ circuit.gates, gate.op = .not :=
  exists_not_of_drop circuit fan (fun _ _ => rfl)
    ((compute (fun _ => false)).trans atZero) ((compute (fun _ => true)).trans atOne)

end AtlasAntitone

namespace AtlasEight.Restrict


-- Adapted from L-meta-9349, L-meta-9129, TableSearch and ExactMaj3.
lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
   rw [hst] at this
   exact this
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

end AtlasEight.Restrict

namespace AtlasRestrictionCertificates

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table (mask : Nat) (input : Fin 7 → Bool) : Bool :=
  mask.testBit (tableIndex input)

def assignment (row : Nat) (index : Fin 7) : Bool := row.testBit index.val

def cofactor (mask : Nat) (index : Fin 7) (bit : Bool) (input : Fin 7 → Bool) : Bool :=
  table mask (Function.update input index bit)

abbrev Lower (mask bound : Nat) : Prop :=
  ∀ size, HasCircuitSize 7 (table mask) size → bound ≤ size

abbrev ChangesAt (mask : Nat) (index : Fin 7) (row : Nat) : Prop :=
  cofactor mask index (!(assignment row index)) (assignment row) ≠ table mask (assignment row)

abbrev DiffersAt (mask rowA rowB : Nat) : Prop :=
  table mask (assignment rowA) ≠ table mask (assignment rowB)

private theorem indexZero : tableIndex (fun _ : Fin 7 => false) = 0 := by decide +kernel

private theorem indexOne : tableIndex (fun _ : Fin 7 => true) = 127 := by decide +kernel

theorem terminal {mask : Nat} (atZero : mask.testBit 0 = true) (atOne : mask.testBit 127 = false) :
    Lower mask 1 := by
  intro size fits
  obtain ⟨circuit, fan, bounded, computes⟩ := fits
  obtain ⟨gate, member, _⟩ := AtlasAntitone.exists_not_of_constant_drop circuit fan computes
    (by simpa only [table, indexZero] using atZero) (by simpa only [table, indexOne] using atOne)
  have nonempty : 0 < circuit.gates.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem member)
  exact Nat.le_trans nonempty bounded

private theorem cofactorVaries {mask child : Nat} {index : Fin 7} {bit : Bool}
    (same : ∀ input, cofactor mask index bit input = table child input)
    {rowA rowB : Nat} (different : DiffersAt child rowA rowB) :
    ∃ a b, cofactor mask index bit a ≠ cofactor mask index bit b :=
  ⟨assignment rowA, assignment rowB, by simpa only [same] using different⟩

theorem single {mask child bound : Nat} (index : Fin 7) (bit : Bool)
    (essentialRow rowA rowB : Nat)
    (changes : ChangesAt mask index essentialRow) (different : DiffersAt child rowA rowB)
    (same : ∀ input, cofactor mask index bit input = table child input)
    (childLower : Lower child bound) : Lower mask (bound + 1) := by
  intro size fits
  obtain ⟨size', saves, circuit⟩ := AtlasEight.Restrict.q70 6 (table mask) index bit size
    ⟨assignment essentialRow, changes⟩ (cofactorVaries same different) fits
  change HasCircuitSize 7 (cofactor mask index bit) size' at circuit
  rw [funext same] at circuit
  exact Nat.le_trans (Nat.add_le_add_right (childLower size' circuit) 1) saves

theorem both {mask childFalse childTrue boundFalse boundTrue : Nat} (index : Fin 7)
    (essentialRow rowFalseA rowFalseB rowTrueA rowTrueB : Nat)
    (changes : ChangesAt mask index essentialRow)
    (differentFalse : DiffersAt childFalse rowFalseA rowFalseB)
    (differentTrue : DiffersAt childTrue rowTrueA rowTrueB)
    (sameFalse : ∀ input, cofactor mask index false input = table childFalse input)
    (sameTrue : ∀ input, cofactor mask index true input = table childTrue input)
    (lowerFalse : Lower childFalse boundFalse) (lowerTrue : Lower childTrue boundTrue) :
    Lower mask (min boundFalse boundTrue + 2) := by
  intro size fits
  have varies (bit : Bool) : ∃ a b, cofactor mask index bit a ≠ cofactor mask index bit b := by
    cases bit
    · exact cofactorVaries sameFalse differentFalse
    · exact cofactorVaries sameTrue differentTrue
  obtain ⟨bit, size', saves, circuit⟩ := AtlasEight.Restrict.q141 6 (table mask) index size
    ⟨assignment essentialRow, changes⟩ varies fits
  change HasCircuitSize 7 (cofactor mask index bit) size' at circuit
  have childBound : min boundFalse boundTrue ≤ size' := by
    cases bit
    · rw [funext sameFalse] at circuit
      exact Nat.le_trans (Nat.min_le_left _ _) (lowerFalse size' circuit)
    · rw [funext sameTrue] at circuit
      exact Nat.le_trans (Nat.min_le_right _ _) (lowerTrue size' circuit)
  exact Nat.le_trans (Nat.add_le_add_right childBound 2) saves

end AtlasRestrictionCertificates

-- Support argument adapted from the project support helper and V_meta_78383__k10.

namespace AtlasLower



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity



def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (charge : ℕ)
    (hg : g.inputs.length ≤ charge + 1)
    (h : Cnt t L) : Cnt (t + charge) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + (charge + 1) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

def gateCharge (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def charges : List Gate → ℕ
  | [] => 0
  | g :: gs => gateCharge g + charges gs

theorem gateCharge_le (g : Gate) : gateCharge g ≤ 1 := by
  cases h : g.op <;> simp [gateCharge, h]

theorem charges_le (gs : List Gate) : charges gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hh := gateCharge_le g
    simp only [charges, List.length_cons]
    omega

theorem charges_lt_of_not (gs : List Gate)
    (hasNot : ∃ g ∈ gs, g.op = GateOp.not) : charges gs < gs.length := by
  induction gs with
  | nil => simp at hasNot
  | cons g gs ih =>
    obtain ⟨d, hd, nd⟩ := hasNot
    rcases List.mem_cons.mp hd with e | hd
    · subst d
      simpa [charges, gateCharge, nd] using Nat.lt_succ_of_le (charges_le gs)
    · have ht := ih ⟨d, hd, nd⟩
      have hg := gateCharge_le g
      simp only [charges, List.length_cons]
      omega

theorem arity_le_charge (g : Gate) (ok : NOk g) :
    g.inputs.length ≤ gateCharge g + 1 := by
  by_cases isNot : g.op = GateOp.not
  · simpa [gateCharge, isNot] using ok.2 isNot
  · have charge : gateCharge g = 1 := by
      cases h : g.op <;> simp_all [gateCharge]
    simpa [charge] using ok.1.2

theorem cnt_charged {n : ℕ} (gs : List Gate) :
    ∀ (t : ℕ) (L : List (Finset (Fin n))),
      (∀ g ∈ gs, NOk g) → Cnt t L → Cnt (t + charges gs) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have hs := cnt_step t L g (gateCharge g)
      (arity_le_charge g (hok g List.mem_cons_self)) h
    have hrest := ih (t + gateCharge g) (L ++ [gateSupp L g])
      (fun d hd => hok d (List.mem_cons_of_mem _ hd)) hs
    simpa [charges, suppsFrom, Nat.add_assoc] using hrest

theorem lower_of_not {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (essential : ∀ i, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (hasNot : ∀ C : Circuit, FanInTwo C → (∀ x, C.eval (List.ofFn x) = f x) →
      ∃ g ∈ C.gates, g.op = GateOp.not)
    (small : HasCircuitSize n f s) : n ≤ s := by
  obtain ⟨C, ok, hsz, hev⟩ := small
  let gs := C.gates.map normGate
  have normOK : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    exact normGate_nok d (ok d hd)
  have normNot : ∃ g ∈ gs, g.op = GateOp.not := by
    obtain ⟨g, hg, hn⟩ := hasNot C ok hev
    exact ⟨normGate g, List.mem_map.mpr ⟨g, hg, rfl⟩, by simp [normGate, hn]⟩
  have evalNorm (x : Fin n → Bool) :
      (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    change (wiresFrom (C.gates.map normGate) (List.ofFn x)).getD C.output false = f x
    rw [wiresFrom_norm]
    exact hev x
  set S := (suppsFrom gs (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := essential i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have ne : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne ne])
    rw [← evalNorm, ← evalNorm]
    exact hag
  have hcard : S.card = n := by rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_charged gs 0 (inputSupps n) normOK cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  have hcharge := charges_lt_of_not gs normNot
  have hlen : gs.length ≤ s := by simpa [gs, Circuit.size] using hsz
  omega

end AtlasLower

namespace AtlasTightAntitone

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasLower

private theorem wires_length (gates : List Gate) (wires : List Bool) :
    (wiresFrom gates wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => rfl
  | cons gate rest ih =>
    change (wiresFrom rest (wires ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem wires_append (a b : List Gate) (wires : List Bool) :
    wiresFrom (a ++ b) wires = wiresFrom b (wiresFrom a wires) := by
  simp [wiresFrom, List.foldl_append]

private theorem charges_append (a b : List Gate) :
    charges (a ++ b) = charges a + charges b := by
  induction a with
  | nil => simp [charges]
  | cons gate rest ih => simp [charges, ih, Nat.add_assoc]

private theorem no_not_of_charges (gates : List Gate) (count : charges gates = gates.length) :
    ∀ gate ∈ gates, gate.op ≠ .not := by
  intro gate happens not
  have := charges_lt_of_not gates ⟨gate, happens, not⟩
  omega

/-- Each named input with a witnessed change in the output is charged to a binary gate
or the one initial output wire that is followed backwards. -/
theorem charged_support {n : Nat} (gates : List Gate) (output : Nat)
    (ok : ∀ g ∈ gates, NOk g)
    (influence : ∀ i : Fin n, ∃ x : Fin n → Bool,
      (wiresFrom gates (List.ofFn (Function.update x i true))).getD output false ≠
        (wiresFrom gates (List.ofFn x)).getD output false) :
    n ≤ charges gates + 1 := by
  let S := (suppsFrom gates (inputSupps n)).getD output ∅
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra missing
    obtain ⟨x, changes⟩ := influence i
    apply changes
    exact (agree_wiresFrom (Function.update x i true) x gates _ _ _
      (agree_inputs _ _)).2.2 output (fun k lies => by
        have distinct : k ≠ i := fun e => missing (e ▸ lies)
        simp [Function.update_of_ne distinct])
  have hc := cnt_charged gates 0 (inputSupps n) ok cnt_inputs {output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  change S.card ≤ charges gates + 1 at hc
  rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

private theorem banks_mono (gates : List Gate) (fan : FanInTwo ⟨gates, 0⟩)
    (noNot : ∀ gate ∈ gates, gate.op ≠ .not) {u v : List Bool}
    (lengths : u.length = v.length) (order : ∀ i, u.getD i false = true → v.getD i false = true) :
    ∀ i, (wiresFrom gates u).getD i false = true → (wiresFrom gates v).getD i false = true := by
  let x : Fin u.length → Bool := fun i => u[i.val]
  let y : Fin u.length → Bool := fun i => v[i.val]'(by simp [← lengths])
  have hu : List.ofFn x = u := List.ofFn_getElem
  have hv : List.ofFn y = v := by
    apply List.ext_getElem
    · simpa using lengths
    · intro i hi hj
      simp [y]
  have hxy (i : Fin u.length) : x i = true → y i = true := by
    intro hi
    have hvlt : i.val < v.length := lengths ▸ i.isLt
    have active : u.getD i.val false = true := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact hi
    have result := order i.val active
    rwa [List.getD_eq_getElem _ _ hvlt] at result
  intro i active
  have initial : (⟨gates, i⟩ : Circuit).eval (List.ofFn x) = true := by
    rw [hu]
    exact active
  have final := AtlasAntitone.eval_mono_noNot ⟨gates, i⟩ fan noNot hxy initial
  rw [hv] at final
  exact final

private theorem snoc_mono {u v : List Bool} (lengths : u.length = v.length)
    (order : ∀ i, u.getD i false = true → v.getD i false = true) (bit : Bool) :
    ∀ i, (u ++ [bit]).getD i false = true → (v ++ [bit]).getD i false = true := by
  intro i active
  by_cases newest : i = u.length
  · rw [getD_snoc_len _ _ _ _ newest.symm] at active
    rwa [getD_snoc_len _ _ _ _ (lengths.symm.trans newest.symm)]
  · rw [getD_snoc_ne _ _ _ _ newest] at active
    rw [getD_snoc_ne _ _ _ _ (fun e => newest (e.trans lengths.symm))]
    exact order i active

private theorem read_not (gate : Gate) (not : gate.op = .not) (u : List Bool) :
    gate.op.eval (gate.inputs.map fun i => u.getD i false) =
      !(u.getD (gate.inputs.headD u.length) false) := by
  rw [not]
  cases ins : gate.inputs with
  | nil => simp [GateOp.eval]
  | cons head tail => rfl

private theorem input_mono {n : Nat} (x : Fin n → Bool) (bit : Fin n) :
    ∀ i, x i = true → Function.update x bit true i = true := by
  intro i hi
  by_cases same : i = bit
  · subst i
    simp
  · simpa [Function.update_of_ne same] using hi

private theorem initial_banks {n : Nat} (x y : Fin n → Bool)
    (order : ∀ i, x i = true → y i = true) :
    ∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true := by
  intro i active
  by_cases usable : i < n
  · have iX : i < (List.ofFn x).length := by simpa
    have iY : i < (List.ofFn y).length := by simpa
    rw [List.getD_eq_getElem _ _ iX, List.getElem_ofFn] at active
    rw [List.getD_eq_getElem _ _ iY, List.getElem_ofFn]
    exact order ⟨i, usable⟩ active
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt usable)] at active
    contradiction

def DropsInEveryCoordinate (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ x : Fin n → Bool, x i = false ∧ f x = true ∧
    f (Function.update x i true) = false

/-- At the support bound, a function with a decrease in each coordinate spends one
gate negating a function computed by all remaining gates. -/
theorem complement_of_tight {n : Nat} (positive : 0 < n) (f : (Fin n → Bool) → Bool)
    (drop : DropsInEveryCoordinate f) (circuit : HasCircuitSize n f n) :
    HasCircuitSize n (fun x => !f x) (n - 1) := by
  obtain ⟨C, fan, size, compute⟩ := circuit
  let gs := C.gates.map normGate
  have sizeNorm : gs.length ≤ n := by simpa [gs, Circuit.size] using size
  have normOK : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    exact normGate_nok d (fan d hd)
  have evalNorm (x : Fin n → Bool) :
      (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    change (wiresFrom (C.gates.map normGate) (List.ofFn x)).getD C.output false = _
    rw [wiresFrom_norm]
    exact compute x
  have needed : n ≤ charges gs + 1 := by
    apply charged_support gs C.output normOK
    intro i
    obtain ⟨x, _, h, h'⟩ := drop i
    exact ⟨x, by rw [evalNorm, evalNorm, h, h']; decide⟩
  obtain ⟨test, _, yes, no⟩ := drop ⟨0, positive⟩
  obtain ⟨gate, happens, not⟩ :=
    AtlasAntitone.exists_not_of_drop C fan (input_mono test ⟨0, positive⟩)
      ((compute test).trans yes) ((compute _).trans no)
  let inverter := normGate gate
  have isNot : inverter.op = .not := by simp [inverter, normGate, not]
  have present : inverter ∈ gs := List.mem_map.mpr ⟨gate, happens, rfl⟩
  obtain ⟨pre, post, split⟩ := List.append_of_mem present
  have chargeSum : charges gs = charges pre + charges post := by
    rw [split, charges_append]
    simp [charges, gateCharge, isNot]
  have lenSum : gs.length = pre.length + 1 + post.length := by
    simp [split, Nat.add_comm, Nat.add_left_comm]
  have pc := charges_le pre
  have sc := charges_le post
  have preNot := no_not_of_charges pre (by omega)
  have postNot := no_not_of_charges post (by omega)
  have preOK : ∀ g ∈ pre, NOk g := fun g h =>
    normOK g (split.symm ▸ List.mem_append_left _ h)
  have postOK : ∀ g ∈ post, NOk g := fun g h =>
    normOK g (split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have preFan : FanInTwo ⟨pre, 0⟩ := fun g h => (preOK g h).1
  have postFan : FanInTwo ⟨post, 0⟩ := fun g h => (postOK g h).1
  let wire := inverter.inputs.headD (n + pre.length)
  have inv_influence (i : Fin n) : ∃ x : Fin n → Bool,
      (wiresFrom pre (List.ofFn (Function.update x i true))).getD wire false ≠
        (wiresFrom pre (List.ofFn x)).getD wire false := by
    obtain ⟨x, _, xs, ys⟩ := drop i
    let y := Function.update x i true
    let u := wiresFrom pre (List.ofFn x)
    let v := wiresFrom pre (List.ofFn y)
    have ulen : u.length = n + pre.length := by simp [u, wires_length]
    have vlen : v.length = n + pre.length := by simp [v, wires_length]
    have ordered : ∀ j, u.getD j false = true → v.getD j false = true :=
      banks_mono pre preFan preNot (by simp) (initial_banks x y (input_mono x i))
    refine ⟨x, ?_⟩
    intro inputsAgree
    change v.getD wire false = u.getD wire false at inputsAgree
    let bit := !(u.getD wire false)
    have nx : (wiresFrom post (u ++ [bit])).getD C.output false = true := by
      have hx := (evalNorm x).trans xs
      rw [split, wires_append] at hx
      change (wiresFrom post (u ++ [inverter.op.eval
        (inverter.inputs.map fun j => u.getD j false)])).getD C.output false = true at hx
      rw [read_not _ isNot, ulen] at hx
      exact hx
    have ny : (wiresFrom post (v ++ [bit])).getD C.output false = false := by
      have hy := (evalNorm y).trans ys
      rw [split, wires_append] at hy
      change (wiresFrom post (v ++ [inverter.op.eval
        (inverter.inputs.map fun j => v.getD j false)])).getD C.output false = false at hy
      rw [read_not _ isNot, vlen] at hy
      change (wiresFrom post (v ++ [!(v.getD wire false)])).getD C.output false = false at hy
      rwa [inputsAgree] at hy
    have lengths := ulen.trans vlen.symm
    have invOrdered := snoc_mono lengths ordered bit
    have postOrdered := banks_mono post postFan postNot (by simp [lengths]) invOrdered
    have hclash := postOrdered C.output nx
    rw [ny] at hclash
    contradiction
  have prefixNeeded := charged_support pre wire preOK inv_influence
  have postZero : post.length = 0 := by omega
  have postNil : post = [] := List.length_eq_zero_iff.mp postZero
  have split' : gs = pre ++ [inverter] := by simpa [postNil] using split
  have pref_eval (x : Fin n → Bool) :
     (wiresFrom gs (List.ofFn x)).getD C.output false =
       ((wiresFrom pre (List.ofFn x)) ++
        [!((wiresFrom pre (List.ofFn x)).getD wire false)]).getD C.output false := by
    rw [split', wires_append]
    change (_ ++ [inverter.op.eval
      (inverter.inputs.map fun j => (wiresFrom pre (List.ofFn x)).getD j false)]).getD _ false = _
    rw [read_not inverter isNot, wires_length, List.length_ofFn]
  have outputEq : C.output = n + pre.length := by
    by_contra absent
    have agree_pre (x : Fin n → Bool) :
        (⟨pre, C.output⟩ : Circuit).eval (List.ofFn x) = f x := by
      have eq := (pref_eval x).symm.trans (evalNorm x)
      rw [getD_snoc_ne _ _ _ _ (by simpa [wires_length] using absent)] at eq
      exact eq
    obtain ⟨g, hg, hn⟩ := AtlasAntitone.exists_not_of_drop ⟨pre, C.output⟩ preFan
      (input_mono test ⟨0, positive⟩) ((agree_pre test).trans yes) ((agree_pre _).trans no)
    exact preNot g hg hn
  refine ⟨⟨pre, wire⟩, preFan, by change pre.length ≤ n - 1; omega, ?_⟩
  intro x
  have eq := (pref_eval x).symm.trans (evalNorm x)
  rw [getD_snoc_len _ _ _ _ (by simpa [wires_length] using outputEq.symm)] at eq
  change (wiresFrom pre (List.ofFn x)).getD wire false = !f x
  simpa only [Bool.not_not] using congrArg Bool.not eq

end AtlasTightAntitone

namespace AtlasAlmostTightAntitone

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasLower AtlasTightAntitone

private theorem wires_length (gates : List Gate) (wires : List Bool) :
    (wiresFrom gates wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => rfl
  | cons gate rest ih =>
    change (wiresFrom rest (wires ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem wires_append (a b : List Gate) (wires : List Bool) :
    wiresFrom (a ++ b) wires = wiresFrom b (wiresFrom a wires) := by
  simp [wiresFrom, List.foldl_append]

private theorem banks_mono (gates : List Gate) (fan : FanInTwo ⟨gates, 0⟩)
    (noNot : ∀ gate ∈ gates, gate.op ≠ .not) {u v : List Bool}
    (lengths : u.length = v.length) (order : ∀ i, u.getD i false = true → v.getD i false = true) :
    ∀ i, (wiresFrom gates u).getD i false = true → (wiresFrom gates v).getD i false = true := by
  let x : Fin u.length → Bool := fun i => u[i.val]
  let y : Fin u.length → Bool := fun i => v[i.val]'(by simp [← lengths])
  have hu : List.ofFn x = u := List.ofFn_getElem
  have hv : List.ofFn y = v := by
    apply List.ext_getElem
    · simpa using lengths
    · intro i hi hj
      simp [y]
  have hxy (i : Fin u.length) : x i = true → y i = true := by
    intro hi
    have hvlt : i.val < v.length := lengths ▸ i.isLt
    have active : u.getD i.val false = true := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact hi
    have result := order i.val active
    rwa [List.getD_eq_getElem _ _ hvlt] at result
  intro i active
  have initial : (⟨gates, i⟩ : Circuit).eval (List.ofFn x) = true := by
    rw [hu]
    exact active
  have final := AtlasAntitone.eval_mono_noNot ⟨gates, i⟩ fan noNot hxy initial
  rw [hv] at final
  exact final

private theorem snoc_mono {u v : List Bool} (lengths : u.length = v.length)
    (order : ∀ i, u.getD i false = true → v.getD i false = true) (bit : Bool) :
    ∀ i, (u ++ [bit]).getD i false = true → (v ++ [bit]).getD i false = true := by
  intro i active
  by_cases newest : i = u.length
  · rw [getD_snoc_len _ _ _ _ newest.symm] at active
    rwa [getD_snoc_len _ _ _ _ (lengths.symm.trans newest.symm)]
  · rw [getD_snoc_ne _ _ _ _ newest] at active
    rw [getD_snoc_ne _ _ _ _ (fun e => newest (e.trans lengths.symm))]
    exact order i active

private theorem read_not (gate : Gate) (not : gate.op = .not) (u : List Bool) :
    gate.op.eval (gate.inputs.map fun i => u.getD i false) =
      !(u.getD (gate.inputs.headD u.length) false) := by
  rw [not]
  cases ins : gate.inputs with
  | nil => simp [GateOp.eval]
  | cons head tail => rfl

private theorem input_mono {n : Nat} (x : Fin n → Bool) (bit : Fin n) :
    ∀ i, x i = true → Function.update x bit true i = true := by
  intro i hi
  by_cases same : i = bit
  · subst i
    simp
  · simpa [Function.update_of_ne same] using hi

private theorem initial_banks {n : Nat} (x y : Fin n → Bool)
    (order : ∀ i, x i = true → y i = true) :
    ∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true := by
  intro i active
  by_cases usable : i < n
  · have iX : i < (List.ofFn x).length := by simpa
    have iY : i < (List.ofFn y).length := by simpa
    rw [List.getD_eq_getElem _ _ iX, List.getElem_ofFn] at active
    rw [List.getD_eq_getElem _ _ iY, List.getElem_ofFn]
    exact order ⟨i, usable⟩ active
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt usable)] at active
    contradiction

def isNotGate (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

theorem isNotGate_true (g : Gate) : isNotGate g = true ↔ g.op = .not := by
  cases h : g.op <;> simp [isNotGate, h]

/-- An AND/OR after the inverter cannot change the output of a function that
accepts the all-false input and rejects the all-true input. The other wires
are monotone between those two inputs. -/
theorem finalGate_preserves {α : Type} (zero one : α) (f : α → Bool)
    (read : α → Nat → Bool) (inverted : Nat) (gate : Gate)
    (basis : gate.op = .and ∨ gate.op = .or)
    (fromZero : ∀ x j, j ≠ inverted → read zero j = true → read x j = true)
    (toOne : ∀ x j, j ≠ inverted → read x j = true → read one j = true)
    (acceptZero : f zero = true) (rejectOne : f one = false)
    (evaluates : ∀ x, gate.op.eval (gate.inputs.map (read x)) = f x) :
    ∀ x, f x = read x inverted := by
  rcases basis with band | bor
  · have characterized (x : α) :
        f x = true ↔ ∀ j ∈ gate.inputs, read x j = true := by
      rw [← evaluates x, band]
      simp [GateOp.eval]
    have allZero := (characterized zero).mp acceptZero
    have other (x : α) (j : Nat) (member : j ∈ gate.inputs) (ne : j ≠ inverted) :
        read x j = true := fromZero x j ne (allZero j member)
    have used : inverted ∈ gate.inputs := by
      by_contra absent
      have trueAtOne : f one = true := (characterized one).mpr
        (fun j member => other one j member (fun eq => absent (eq ▸ member)))
      rw [rejectOne] at trueAtOne
      contradiction
    intro x
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro accepted
      exact (characterized x).mp accepted inverted used
    · intro bit
      apply (characterized x).mpr
      intro j member
      by_cases ne : j = inverted
      · rwa [ne]
      · exact other x j member ne
  · have characterized (x : α) :
        f x = true ↔ ∃ j ∈ gate.inputs, read x j = true := by
      rw [← evaluates x, bor]
      simp [GateOp.eval]
    have other (x : α) (j : Nat) (member : j ∈ gate.inputs) (ne : j ≠ inverted) :
        read x j ≠ true := by
      intro hit
      have trueAtOne := (characterized one).mpr ⟨j, member, toOne x j ne hit⟩
      rw [rejectOne] at trueAtOne
      contradiction
    have used : inverted ∈ gate.inputs := by
      obtain ⟨j, member, hit⟩ := (characterized zero).mp acceptZero
      by_cases eq : j = inverted
      · exact eq ▸ member
      · exact (other zero j member eq hit).elim
    intro x
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro accepted
      obtain ⟨j, member, hit⟩ := (characterized x).mp accepted
      by_cases eq : j = inverted
      · exact eq ▸ hit
      · exact (other x j member eq hit).elim
    · intro hit
      exact (characterized x).mpr ⟨inverted, used, hit⟩

/-- At most one NOT and at most one additional gate above the support bound:
every-coordinate drops force an essential inverter input, and the two extreme
assignments make a later AND/OR redundant. -/
theorem complement_of_near_tight_one_not {n : Nat} (f : (Fin n → Bool) → Bool)
    (drop : DropsInEveryCoordinate f)
    (acceptZero : f (fun _ => false) = true) (rejectOne : f (fun _ => true) = false)
    (C : Circuit) (fan : FanInTwo C) (size : C.size ≤ n + 1)
    (notBudget : C.gates.countP isNotGate ≤ 1)
    (compute : ∀ x, C.eval (List.ofFn x) = f x) :
    HasCircuitSize n (fun x => !f x) n := by
  obtain ⟨inverter, occurs, invNot⟩ :=
    AtlasAntitone.exists_not_of_constant_drop C fan compute acceptZero rejectOne
  obtain ⟨pre, post, split⟩ := List.append_of_mem occurs
  have invCount : isNotGate inverter = true := (isNotGate_true _).mpr invNot
  have count : pre.countP isNotGate + (post.countP isNotGate + 1) ≤ 1 := by
    simpa [split, List.countP_cons, invCount] using notBudget
  have preZero : pre.countP isNotGate = 0 := by omega
  have postZero : post.countP isNotGate = 0 := by omega
  have preNot (g : Gate) (member : g ∈ pre) : g.op ≠ .not :=
    fun h => List.countP_eq_zero.mp preZero g member ((isNotGate_true _).mpr h)
  have postNot (g : Gate) (member : g ∈ post) : g.op ≠ .not :=
    fun h => List.countP_eq_zero.mp postZero g member ((isNotGate_true _).mpr h)
  have preFan : FanInTwo ⟨pre, 0⟩ := fun g member =>
    fan g (split.symm ▸ List.mem_append_left _ member)
  have postFan : FanInTwo ⟨post, 0⟩ := fun g member =>
    fan g (split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ member))
  have preOK : ∀ g ∈ pre, NOk g := fun g member =>
    ⟨preFan g member, fun h => (preNot g member h).elim⟩
  let inverted := n + pre.length
  let source := inverter.inputs.headD inverted
  let before (x : Fin n → Bool) := wiresFrom pre (List.ofFn x)
  let bit (x : Fin n → Bool) := !((before x).getD source false)
  let bank (x : Fin n → Bool) := before x ++ [bit x]
  have beforeLen (x : Fin n → Bool) : (before x).length = inverted := by
    simp [before, inverted, wires_length]
  have bankLen (x : Fin n → Bool) : (bank x).length = inverted + 1 := by
    simp [bank, beforeLen]
  have evalCircuit (x : Fin n → Bool) :
      (wiresFrom post (bank x)).getD C.output false = f x := by
    have hx := compute x
    change (wiresFrom C.gates (List.ofFn x)).getD C.output false = _ at hx
    rw [split, wires_append] at hx
    change (wiresFrom post (before x ++ [inverter.op.eval
      (inverter.inputs.map fun j => (before x).getD j false)])).getD C.output false = _ at hx
    rw [read_not _ invNot, beforeLen x] at hx
    exact hx
  have beforeMono {x y : Fin n → Bool} (ordered : ∀ i, x i = true → y i = true) :
      ∀ j, (before x).getD j false = true → (before y).getD j false = true :=
    banks_mono pre preFan preNot (by simp) (initial_banks x y ordered)
  have invRead (x : Fin n → Bool) : (bank x).getD inverted false = bit x :=
    getD_snoc_len _ _ _ _ (beforeLen x)
  have oldRead (x : Fin n → Bool) (j : Nat) (ne : j ≠ inverted) :
      (bank x).getD j false = (before x).getD j false :=
    getD_snoc_ne _ _ _ _ (fun eq => ne (eq.trans (beforeLen x)))
  have inv_influence (i : Fin n) : ∃ x : Fin n → Bool,
      (before (Function.update x i true)).getD source false ≠ (before x).getD source false := by
    obtain ⟨x, _, accepts, rejects⟩ := drop i
    let y := Function.update x i true
    refine ⟨x, ?_⟩
    intro sourceEq
    have sameBit : bit y = bit x := congrArg Bool.not sourceEq
    have order := snoc_mono ((beforeLen x).trans (beforeLen y).symm)
      (beforeMono (input_mono x i)) (bit x)
    have afterOrder : ∀ j, (bank x).getD j false = true → (bank y).getD j false = true := by
      intro j yes
      change (before y ++ [bit y]).getD j false = true
      rw [sameBit]
      exact order j yes
    have hp := banks_mono post postFan postNot (by rw [bankLen, bankLen]) afterOrder C.output
      ((evalCircuit x).trans accepts)
    rw [evalCircuit y, rejects] at hp
    contradiction
  have prefixNeeded := charged_support pre source preOK inv_influence
  have prefixCharge := charges_le pre
  have fullSize : pre.length + 1 + post.length ≤ n + 1 := by
    simpa [Circuit.size, split, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using size
  have postSmall : post.length ≤ 1 := by omega
  let zero : Fin n → Bool := fun _ => false
  let one : Fin n → Bool := fun _ => true
  have fromZero (x : Fin n → Bool) (j : Nat) (jne : j ≠ inverted) :
      (bank zero).getD j false = true → (bank x).getD j false = true := by
    rw [oldRead _ _ jne, oldRead _ _ jne]
    apply beforeMono
    intro i h
    contradiction
  have toOne (x : Fin n → Bool) (j : Nat) (jne : j ≠ inverted) :
      (bank x).getD j false = true → (bank one).getD j false = true := by
    rw [oldRead _ _ jne, oldRead _ _ jne]
    exact beforeMono (fun _ _ => rfl) j
  have direct (agrees : ∀ x, (bank x).getD C.output false = f x) :
      ∀ x, f x = bit x := by
    have outEq : C.output = inverted := by
      by_contra notInv
      have hp := fromZero one C.output notInv ((agrees zero).trans acceptZero)
      rw [agrees one, rejectOne] at hp
      contradiction
    intro x
    rw [← agrees x, outEq, invRead]
  have finalEval : ∀ x : Fin n → Bool, f x = bit x := by
    by_cases empty : post.length = 0
    · have h := List.eq_nil_of_length_eq_zero empty
      apply direct
      intro x
      have hx := evalCircuit x
      rwa [h] at hx
    · have oneGate : post.length = 1 := by omega
      obtain ⟨gate, onlyGate⟩ := List.length_eq_one_iff.mp oneGate
      by_cases newest : C.output = inverted + 1
      · have member : gate ∈ post := by simp [onlyGate]
        have options := (postFan gate member).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at options
        have basis : gate.op = .and ∨ gate.op = .or :=
          options.imp_right (fun h => h.resolve_right (postNot gate member))
        have computes (x : Fin n → Bool) :
            gate.op.eval (gate.inputs.map (fun j => (bank x).getD j false)) = f x := by
          have hx := evalCircuit x
          rw [onlyGate] at hx
          change (bank x ++ [gate.op.eval (gate.inputs.map
            (fun j => (bank x).getD j false))]).getD C.output false = f x at hx
          rwa [newest, getD_snoc_len _ _ _ _ (bankLen x)] at hx
        intro x
        have eq := finalGate_preserves zero one f
          (fun x j => (bank x).getD j false) inverted gate basis
          fromZero toOne acceptZero rejectOne computes x
        exact eq.trans (invRead x)
      · apply direct
        intro x
        have hx := evalCircuit x
        rw [onlyGate] at hx
        change (bank x ++ [gate.op.eval (gate.inputs.map
          (fun j => (bank x).getD j false))]).getD C.output false = f x at hx
        rwa [getD_snoc_ne _ _ _ _ (fun eq => newest (eq.trans (bankLen x)))] at hx
  refine ⟨⟨pre, source⟩, preFan, by change pre.length ≤ n; omega, ?_⟩
  intro x
  change (before x).getD source false = !f x
  have eq := congrArg Bool.not (finalEval x)
  simpa only [bit, Bool.not_not] using eq.symm

end AtlasAlmostTightAntitone

namespace AtlasTightFrontier

open PEqualNP.CircuitLowerBounds AtlasLower

def covered {n : Nat} (supports : List (Finset (Fin n))) (frontier : Finset Nat) : Finset (Fin n) :=
  frontier.biUnion (fun wire => supports.getD wire ∅)

def expand (wire : Nat) (gate : Gate) (frontier : Finset Nat) : Finset Nat :=
  if wire ∈ frontier then frontier.erase wire ∪ gate.inputs.toFinset else frontier

theorem covered_expand {n : Nat} (supports : List (Finset (Fin n))) (gate : Gate) (frontier : Finset Nat) :
    covered (supports ++ [gateSupp supports gate]) frontier =
      covered supports (expand supports.length gate frontier) := by
  by_cases alive : supports.length ∈ frontier
  · rw [expand, ite_eq_left alive]
    ext input
    simp only [covered, Finset.mem_biUnion]
    constructor
    · rintro ⟨wire, member, depends⟩
      by_cases isGate : wire = supports.length
      · subst wire
        rw [getD_snoc_eq] at depends
        obtain ⟨read, used, dep⟩ := (mem_gateSupp _ _ _).mp depends
        exact ⟨read, Finset.mem_union_right _ (List.mem_toFinset.mpr used), dep⟩
      · rw [getD_snoc_ne _ _ _ _ isGate] at depends
        exact ⟨wire, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨isGate, member⟩), depends⟩
    · rintro ⟨wire, member, depends⟩
      rcases Finset.mem_union.mp member with unchanged | replaced
      · obtain ⟨isGate, originally⟩ := Finset.mem_erase.mp unchanged
        exact ⟨wire, originally, by rwa [getD_snoc_ne _ _ _ _ isGate]⟩
      · refine ⟨supports.length, alive, ?_⟩
        rw [getD_snoc_eq]
        exact (mem_gateSupp _ _ _).mpr ⟨wire, List.mem_toFinset.mp replaced, depends⟩
  · rw [expand, ite_eq_right alive]
    apply Finset.biUnion_congr rfl
    intro wire member
    exact getD_snoc_ne _ _ _ _ (fun eq => alive (eq ▸ member))

theorem tight_live {n currentCharge : Nat} (supports : List (Finset (Fin n)))
    (gate : Gate) (frontier : Finset Nat) (arity : NOk gate)
    (prior : Cnt currentCharge supports) (alive : supports.length ∈ frontier)
    (tight : (covered (supports ++ [gateSupp supports gate]) frontier).card =
      currentCharge + gateCharge gate + frontier.card) :
    gate.inputs.length = gateCharge gate + 1 ∧ gate.inputs.Nodup ∧
      Disjoint (frontier.erase supports.length) gate.inputs.toFinset ∧
      (covered supports (expand supports.length gate frontier)).card =
        currentCharge + (expand supports.length gate frontier).card := by
  have erased : (frontier.erase supports.length).card = frontier.card - 1 :=
    Finset.card_erase_of_mem alive
  have nonempty : 0 < frontier.card := Finset.card_pos.mpr ⟨_, alive⟩
  have outputCard := Finset.card_union_add_card_inter (frontier.erase supports.length) gate.inputs.toFinset
  have inputBound := List.toFinset_card_le gate.inputs
  have arityBound := arity_le_charge gate arity
  have priorBound := prior (expand supports.length gate frontier)
  change (covered supports (expand supports.length gate frontier)).card ≤
    currentCharge + (expand supports.length gate frontier).card at priorBound
  rw [covered_expand] at tight
  have lowerUnion : gateCharge gate + frontier.card ≤
      (frontier.erase supports.length ∪ gate.inputs.toFinset).card := by
    rw [expand, ite_eq_left alive] at priorBound tight
    omega
  have inputExact : gate.inputs.toFinset.card = gate.inputs.length := by omega
  have noDups : gate.inputs.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (gate.inputs : Multiset Nat))).mp inputExact
  have unionExact : (frontier.erase supports.length ∪ gate.inputs.toFinset).card =
      (frontier.erase supports.length).card + gate.inputs.toFinset.card := by omega
  refine ⟨by omega, noDups, Finset.card_union_eq_card_add_card.mp unionExact, ?_⟩
  rw [expand, ite_eq_left alive] at tight ⊢
  omega

theorem tight_dead {n currentCharge : Nat} (supports : List (Finset (Fin n)))
    (gate : Gate) (frontier : Finset Nat) (prior : Cnt currentCharge supports)
    (dead : supports.length ∉ frontier)
    (tight : (covered (supports ++ [gateSupp supports gate]) frontier).card =
      currentCharge + gateCharge gate + frontier.card) :
    gateCharge gate = 0 ∧ (covered supports frontier).card = currentCharge + frontier.card := by
  rw [covered_expand, expand, ite_eq_right dead] at tight
  have priorBound : (covered supports frontier).card ≤ currentCharge + frontier.card := prior frontier
  omega

theorem tight_in_range {n currentCharge : Nat} (supports : List (Finset (Fin n)))
    (frontier : Finset Nat) (prior : Cnt currentCharge supports)
    (tight : (covered supports frontier).card = currentCharge + frontier.card) :
    ∀ wire ∈ frontier, wire < supports.length := by
  intro wire member
  by_contra outside
  have missing : supports.getD wire ∅ = ∅ :=
    List.getD_eq_default _ _ (Nat.le_of_not_gt outside)
  have unchanged : covered supports frontier = covered supports (frontier.erase wire) := by
    ext input
    simp only [covered, Finset.mem_biUnion]
    constructor
    · rintro ⟨source, inFrontier, depends⟩
      have untouched : source ≠ wire := by
        rintro rfl
        rw [missing] at depends
        exact Finset.notMem_empty _ depends
      exact ⟨source, Finset.mem_erase.mpr ⟨untouched, inFrontier⟩, depends⟩
    · rintro ⟨source, inErase, depends⟩
      exact ⟨source, (Finset.mem_erase.mp inErase).2, depends⟩
  have small : (covered supports (frontier.erase wire)).card ≤
      currentCharge + (frontier.erase wire).card := prior _
  have nonempty : 0 < frontier.card := Finset.card_pos.mpr ⟨_, member⟩
  rw [Finset.card_erase_of_mem member] at small
  rw [unchanged] at tight
  omega

theorem tight_live_earlier {n currentCharge : Nat} (supports : List (Finset (Fin n)))
    (gate : Gate) (frontier : Finset Nat) (arity : NOk gate)
    (prior : Cnt currentCharge supports) (alive : supports.length ∈ frontier)
    (tight : (covered (supports ++ [gateSupp supports gate]) frontier).card =
      currentCharge + gateCharge gate + frontier.card) :
    ∀ wire ∈ gate.inputs, wire < supports.length := by
  intro wire member
  apply tight_in_range supports _ prior (tight_live supports gate frontier arity prior alive tight).2.2.2
  rw [expand, ite_eq_left alive]
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr member)

def trace (first : Nat) (frontier : Finset Nat) : List Gate → Finset Nat
  | [] => frontier
  | gate :: rest => expand first gate (trace (first + 1) frontier rest)

theorem trace_tight {n currentCharge : Nat} (gates : List Gate) (frontier : Finset Nat)
    (supports : List (Finset (Fin n))) (arity : ∀ gate ∈ gates, NOk gate)
    (prior : Cnt currentCharge supports)
    (tight : (covered (suppsFrom gates supports) frontier).card =
      currentCharge + charges gates + frontier.card) :
    (covered supports (trace supports.length frontier gates)).card =
      currentCharge + (trace supports.length frontier gates).card := by
  induction gates generalizing currentCharge supports with
  | nil => simpa [trace, suppsFrom, charges] using tight
  | cons gate rest ih =>
    let extended := supports ++ [gateSupp supports gate]
    let remaining := trace (supports.length + 1) frontier rest
    have extLen : extended.length = supports.length + 1 := by simp [extended]
    have okHead := arity gate List.mem_cons_self
    have priorExt : Cnt (currentCharge + gateCharge gate) extended :=
      cnt_step _ _ _ _ (arity_le_charge gate okHead) prior
    have tightTail : (covered (suppsFrom rest extended) frontier).card =
        (currentCharge + gateCharge gate) + charges rest + frontier.card := by
      simpa [extended, suppsFrom, charges, Nat.add_assoc] using tight
    have stepTight : (covered extended remaining).card =
        currentCharge + gateCharge gate + remaining.card := by
      simpa only [remaining, extLen] using
        ih extended (fun g hg => arity g (List.mem_cons_of_mem _ hg)) priorExt tightTail
    change (covered supports (expand supports.length gate remaining)).card =
      currentCharge + (expand supports.length gate remaining).card
    by_cases alive : supports.length ∈ remaining
    · exact (tight_live supports gate remaining okHead prior alive stepTight).2.2.2
    · rw [expand, ite_eq_right alive]
      exact (tight_dead supports gate remaining prior alive stepTight).2

end AtlasTightFrontier

namespace AtlasTightFormula

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasLower AtlasTightFrontier

private def negate {n : Nat} : DMFormula n → DMFormula n
  | .lit i sign => .lit i (!sign)
  | .and left right => .or (negate left) (negate right)
  | .or left right => .and (negate left) (negate right)

private theorem negate_eval {n : Nat} (formula : DMFormula n) (x : Fin n → Bool) :
    (negate formula).eval x = !(formula.eval x) := by
  induction formula with
  | lit i sign => cases sign <;> simp [negate, DMFormula.eval]
  | and left right ihL ihR => simp [negate, DMFormula.eval, ihL, ihR]
  | or left right ihL ihR => simp [negate, DMFormula.eval, ihL, ihR]

private theorem negate_leaves {n : Nat} (formula : DMFormula n) :
    (negate formula).leaves = formula.leaves := by
  induction formula <;> simp_all [negate, DMFormula.leaves]

private theorem combine {n : Nat} (gate : Gate) (ok : NOk gate) (noDups : gate.inputs.Nodup)
    (arity : gate.inputs.length = gateCharge gate + 1)
    (forest : Nat → DMFormula n) (read : (Fin n → Bool) → Nat → Bool)
    (semantics : ∀ wire ∈ gate.inputs, ∀ x, (forest wire).eval x = read x wire) :
    ∃ formula : DMFormula n, (∀ x, formula.eval x = gate.op.eval (gate.inputs.map (read x))) ∧
      formula.leaves = ∑ wire ∈ gate.inputs.toFinset, (forest wire).leaves := by
  obtain ⟨op, args⟩ := gate
  have allowed := ok.1.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at allowed
  rcases allowed with andOp | orOp | notOp
  · change op = .and at andOp
    subst op
    have arityTwo : args.length = 2 := arity
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp arityTwo
    have different : a ≠ b := by simpa using noDups
    refine ⟨.and (forest a) (forest b), ?_, ?_⟩
    · intro x
      simp [DMFormula.eval, GateOp.eval, semantics a (by simp) x, semantics b (by simp) x]
    · simp [DMFormula.leaves, different]
  · change op = .or at orOp
    subst op
    have arityTwo : args.length = 2 := arity
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp arityTwo
    have different : a ≠ b := by simpa using noDups
    refine ⟨.or (forest a) (forest b), ?_, ?_⟩
    · intro x
      simp [DMFormula.eval, GateOp.eval, semantics a (by simp) x, semantics b (by simp) x]
    · simp [DMFormula.leaves, different]
  · change op = .not at notOp
    subst op
    have arityOne : args.length = 1 := arity
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp arityOne
    refine ⟨negate (forest a), ?_, ?_⟩
    · intro x
      simp [negate_eval, GateOp.eval, semantics a (by simp) x]
    · simp [negate_leaves]

private theorem support_length {n : Nat} (gates : List Gate) (supports : List (Finset (Fin n))) :
    (suppsFrom gates supports).length = supports.length + gates.length := by
  induction gates generalizing supports with
  | nil => simp [suppsFrom]
  | cons gate rest ih =>
    change (suppsFrom rest (supports ++ [gateSupp supports gate])).length = supports.length + (gate :: rest).length
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem wire_length (gates : List Gate) (input : List Bool) :
    (wiresFrom gates input).length = input.length + gates.length := by
  induction gates generalizing input with
  | nil => simp [wiresFrom]
  | cons gate rest ih =>
    change (wiresFrom rest (input ++ [gate.op.eval (gate.inputs.map fun i => input.getD i false)])).length =
      input.length + (gate :: rest).length
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem charges_snoc (pre : List Gate) (gate : Gate) :
    charges (pre ++ [gate]) = charges pre + gateCharge gate := by
  induction pre with
  | nil => simp [charges]
  | cons first rest ih => simp [charges, ih, Nat.add_assoc]

theorem forest_of_tight {n : Nat} (positive : 0 < n) (gates : List Gate) (frontier : Finset Nat)
    (ok : ∀ g ∈ gates, NOk g)
    (tight : (covered (suppsFrom gates (inputSupps n)) frontier).card = charges gates + frontier.card) :
    ∃ forest : Nat → DMFormula n,
      (∀ wire ∈ frontier, ∀ x, (forest wire).eval x = (wiresFrom gates (List.ofFn x)).getD wire false) ∧
      (∑ wire ∈ frontier, (forest wire).leaves) ≤ n := by
  induction gates using List.reverseRecOn generalizing frontier with
  | nil =>
    have tightInitial : (covered (inputSupps n) frontier).card = 0 + frontier.card := by
      simpa [suppsFrom, charges] using tight
    have inRange := tight_in_range (inputSupps n) frontier cnt_inputs tightInitial
    have size : frontier.card ≤ n := by
      have h := Finset.card_le_univ (covered (inputSupps n) frontier)
      simpa [tightInitial] using h
    let forest : Nat → DMFormula n := fun w => if h : w < n then .lit ⟨w, h⟩ true else .lit ⟨0, positive⟩ true
    refine ⟨forest, ?_, ?_⟩
    · intro wire member x
      have hw : wire < n := by simpa [inputSupps] using inRange wire member
      simp [forest, hw, DMFormula.eval, wiresFrom]
    · have counts : ∀ w, (forest w).leaves = 1 := by
        intro w
        by_cases h : w < n <;> simp [forest, h, DMFormula.leaves]
      simpa [counts] using size
  | append_singleton pre gate ih =>
    let supports := suppsFrom pre (inputSupps n)
    have supportsLen : supports.length = n + pre.length := by simp [supports, support_length, inputSupps]
    have prior : Cnt (charges pre) supports := by
      simpa [supports] using cnt_charged pre 0 (inputSupps n) (fun g hg => ok g (by simp [hg])) cnt_inputs
    have state : suppsFrom (pre ++ [gate]) (inputSupps n) = supports ++ [gateSupp supports gate] := by
      simp [suppsFrom, supports, List.foldl_append]
    have gateTight : (covered (supports ++ [gateSupp supports gate]) frontier).card =
        charges pre + gateCharge gate + frontier.card := by
      simpa only [state, charges_snoc] using tight
    have steps (x : Fin n → Bool) : wiresFrom (pre ++ [gate]) (List.ofFn x) =
        let wires := wiresFrom pre (List.ofFn x)
        wires ++ [gate.op.eval (gate.inputs.map fun i => wires.getD i false)] := by
      simp [wiresFrom, List.foldl_append]
    have prefixLen (x : Fin n → Bool) : (wiresFrom pre (List.ofFn x)).length = supports.length := by
      simp [wire_length, supportsLen]
    by_cases alive : supports.length ∈ frontier
    · obtain ⟨arity, noDups, disjoint, tightBefore⟩ := tight_live supports gate frontier (ok gate (by simp)) prior alive gateTight
      let before := frontier.erase supports.length ∪ gate.inputs.toFinset
      have tightBefore' : (covered supports before).card = charges pre + before.card := by
        simpa [expand, alive, before] using tightBefore
      obtain ⟨oldForest, phi, leaves⟩ := ih before (fun g hg => ok g (by simp [hg])) tightBefore'
      have headRead (wire : Nat) (used : wire ∈ gate.inputs) (x : Fin n → Bool) :
          (oldForest wire).eval x = (wiresFrom pre (List.ofFn x)).getD wire false :=
        phi wire (Finset.mem_union_right _ (List.mem_toFinset.mpr used)) x
      obtain ⟨merged, mergedEval, mergedLeaves⟩ := combine gate (ok gate (by simp)) noDups arity oldForest
        (fun x w => (wiresFrom pre (List.ofFn x)).getD w false) headRead
      let forest := Function.update oldForest supports.length merged
      refine ⟨forest, ?_, ?_⟩
      · intro wire member x
        rw [steps]
        dsimp only [forest]
        by_cases same : wire = supports.length
        · subst wire
          rw [Function.update_self, getD_snoc_len _ _ _ _ (prefixLen x)]
          exact mergedEval x
        · rw [Function.update_of_ne same, getD_snoc_ne _ _ _ _ (by simpa [prefixLen x] using same)]
          exact phi wire (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same, member⟩)) x
      · have sums : (∑ wire ∈ frontier, (forest wire).leaves) =
            ∑ wire ∈ before, (oldForest wire).leaves := by
          dsimp only [before]
          rw [← Finset.sum_erase_add _ _ alive, Finset.sum_union disjoint]
          have sameSum : (∑ wire ∈ frontier.erase supports.length, (forest wire).leaves) =
                ∑ wire ∈ frontier.erase supports.length, (oldForest wire).leaves := by
            apply Finset.sum_congr rfl
            intro wire member
            simp only [forest, Function.update_of_ne (Finset.mem_erase.mp member).1]
          rw [sameSum]
          simp only [forest, Function.update_self, mergedLeaves]
        rw [sums]
        exact leaves
    · have tightBefore := (tight_dead supports gate frontier prior alive gateTight).2
      obtain ⟨forest, phi, leaves⟩ := ih frontier (fun g hg => ok g (by simp [hg])) tightBefore
      refine ⟨forest, ?_, leaves⟩
      intro wire member x
      rw [steps]
      dsimp only
      rw [getD_snoc_ne _ _ _ _ (by rw [prefixLen]; intro eq; exact alive (eq ▸ member))]
      exact phi wire member x

private def negativeVariables {n : Nat} : DMFormula n → Finset (Fin n)
  | .lit i sign => if sign then ∅ else {i}
  | .and left right | .or left right => negativeVariables left ∪ negativeVariables right

private def negativeLeaves {n : Nat} : DMFormula n → Nat
  | .lit _ sign => if sign then 0 else 1
  | .and left right | .or left right => negativeLeaves left + negativeLeaves right

private theorem negativeVariables_bound {n : Nat} (formula : DMFormula n) :
    (negativeVariables formula).card ≤ negativeLeaves formula := by
  induction formula with
  | lit index sign => cases sign <;> simp [negativeVariables, negativeLeaves]
  | and left right ihL ihR | or left right ihL ihR =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihL ihR)

private theorem negativeLeaves_bound {n : Nat} (formula : DMFormula n) :
    negativeLeaves formula ≤ formula.leaves := by
  induction formula with
  | lit index sign => cases sign <;> simp [negativeLeaves, DMFormula.leaves]
  | and left right ihL ihR | or left right ihL ihR => exact Nat.add_le_add ihL ihR

private theorem coord_mono {n : Nat} (formula : DMFormula n) (i : Fin n) (x : Fin n → Bool)
    (absent : i ∉ negativeVariables formula)
    (atFalse : formula.eval (Function.update x i false) = true) :
    formula.eval (Function.update x i true) = true := by
  induction formula with
  | lit leaf sign =>
    cases sign with
    | false =>
      have different : leaf ≠ i := by
        intro same
        apply absent
        simp [negativeVariables, same]
      simpa [DMFormula.eval, Function.update_of_ne different] using atFalse
    | true =>
      by_cases same : leaf = i
      · simp [DMFormula.eval, same]
      · simpa [DMFormula.eval, Function.update_of_ne same] using atFalse
  | and left right ihL ihR =>
    obtain ⟨notLeft, notRight⟩ : i ∉ negativeVariables left ∧ i ∉ negativeVariables right := by
      simpa [negativeVariables] using absent
    obtain ⟨leftTrue, rightTrue⟩ := Bool.and_eq_true_iff.mp atFalse
    exact Bool.and_eq_true_iff.mpr ⟨ihL notLeft leftTrue, ihR notRight rightTrue⟩
  | or left right ihL ihR =>
    obtain ⟨notLeft, notRight⟩ : i ∉ negativeVariables left ∧ i ∉ negativeVariables right := by
      simpa [negativeVariables] using absent
    rcases Bool.or_eq_true_iff.mp atFalse with leftTrue | rightTrue
    · exact Bool.or_eq_true_iff.mpr (Or.inl (ihL notLeft leftTrue))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ihR notRight rightTrue))

def Positive {n : Nat} : DMFormula n → Prop
  | .lit _ sign => sign = true
  | .and left right | .or left right => Positive left ∧ Positive right

private theorem negate_positive {n : Nat} (formula : DMFormula n) (tight : negativeLeaves formula = formula.leaves) :
    Positive (negate formula) := by
  induction formula with
  | lit index sign => cases sign <;> simp_all [negativeLeaves, DMFormula.leaves, negate, Positive]
  | and left right ihL ihR | or left right ihL ihR =>
    have lowerLeft := negativeLeaves_bound left
    have lowerRight := negativeLeaves_bound right
    simp only [negativeLeaves, DMFormula.leaves] at tight
    exact ⟨ihL (by omega), ihR (by omega)⟩

theorem positive_complement_of_formula {n : Nat} (f : (Fin n → Bool) → Bool) (formula : DMFormula n)
    (small : formula.leaves ≤ n) (compute : ∀ x, formula.eval x = f x)
    (falls : ∀ i, ∃ x, x i = false ∧ f x = true ∧ f (Function.update x i true) = false) :
    ∃ complement : DMFormula n, Positive complement ∧ complement.leaves = n ∧
      ∀ x, complement.eval x = !(f x) := by
  have includesAll (i : Fin n) : i ∈ negativeVariables formula := by
    by_contra absent
    obtain ⟨x, inactive, activeOutput, inactiveOutput⟩ := falls i
    have updateFalse : Function.update x i false = x := by
      rw [← inactive, Function.update_eq_self]
    have oldTrue : formula.eval (Function.update x i false) = true := by
      rw [updateFalse, compute, activeOutput]
    have clash := coord_mono formula i x absent oldTrue
    rw [compute, inactiveOutput] at clash
    contradiction
  have nBound := negativeVariables_bound formula
  rw [Finset.eq_univ_of_forall includesAll, Finset.card_univ, Fintype.card_fin] at nBound
  have leafBound := negativeLeaves_bound formula
  refine ⟨negate formula, negate_positive formula (by omega), ?_, ?_⟩
  · rw [negate_leaves]
    omega
  · intro x
    rw [negate_eval, compute]

end AtlasTightFormula

namespace AtlasTightCompile

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasLower AtlasTightFrontier AtlasTightFormula

private theorem wire_length (gates : List Gate) (input : List Bool) :
    (wiresFrom gates input).length = input.length + gates.length := by
  induction gates generalizing input with
  | nil => simp [wiresFrom]
  | cons gate rest ih =>
    change (wiresFrom rest (input ++ [gate.op.eval (gate.inputs.map fun i => input.getD i false)])).length =
      input.length + (gate :: rest).length
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem read_preserved (gates : List Gate) (input : List Bool) (i : Nat)
    (present : i < input.length) : (wiresFrom gates input).getD i false = input.getD i false := by
  induction gates generalizing input with
  | nil => rfl
  | cons gate rest ih =>
    change (wiresFrom rest (input ++ [gate.op.eval (gate.inputs.map fun i => input.getD i false)])).getD i false =
      input.getD i false
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ present]

private def Realizes {n : Nat} (f : (Fin n → Bool) → Bool) (leaves base : Nat) : Prop :=
  ∃ (gates : List Gate) (output : Nat), Monotone2 ⟨gates, output⟩ ∧
    gates.length + 1 = leaves ∧ output < base + gates.length ∧
    ∀ (x : Fin n → Bool) (bank : List Bool), bank.length = base →
      (∀ i : Fin n, bank.getD i.val false = x i) →
      (wiresFrom gates bank).getD output false = f x

private theorem realize_join {n leavesL leavesR base : Nat} {f g : (Fin n → Bool) → Bool}
    (op : GateOp) (allowed : op = .and ∨ op = .or) (enough : n ≤ base)
    (left : Realizes f leavesL base) (right : ∀ b, n ≤ b → Realizes g leavesR b) :
    Realizes (fun x => op.eval [f x, g x]) (leavesL + leavesR) base := by
  obtain ⟨lg, lo, lm, ll, lout, le⟩ := left
  obtain ⟨rg, ro, rm, rl, rout, re⟩ := right (base + lg.length) (by omega)
  let last : Gate := ⟨op, [lo, ro]⟩
  refine ⟨lg ++ rg ++ [last], base + lg.length + rg.length, ?_, ?_, ?_, ?_⟩
  · intro gate member
    rcases List.mem_append.mp member with beforeLast | final
    · rcases List.mem_append.mp beforeLast with al | ar
      · exact lm gate al
      · exact rm gate ar
    · have eq : gate = last := by simpa using final
      subst gate
      refine ⟨?_, by simp [last]⟩
      simpa [last] using allowed
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x bank initLen initial
    let afterLeft := wiresFrom lg bank
    let afterRight := wiresFrom rg afterLeft
    have leftLen : afterLeft.length = base + lg.length := by simp [afterLeft, wire_length, initLen]
    have rightLen : afterRight.length = base + lg.length + rg.length := by simp [afterRight, wire_length, leftLen]
    have inputPreserved (i : Fin n) : afterLeft.getD i.val false = x i := by
      rw [read_preserved lg bank i.val (by have := i.isLt; omega)]
      exact initial i
    have leftValue : afterRight.getD lo false = f x := by
      rw [read_preserved rg afterLeft lo (by omega)]
      exact le x bank initLen initial
    have rightValue : afterRight.getD ro false = g x := re x afterLeft leftLen inputPreserved
    change (wiresFrom (lg ++ rg ++ [last]) bank).getD _ false = _
    have finish : wiresFrom (lg ++ rg ++ [last]) bank =
        afterRight ++ [op.eval [afterRight.getD lo false, afterRight.getD ro false]] := by
      simp [wiresFrom, List.foldl_append, last, afterLeft, afterRight]
    rw [finish, getD_snoc_len _ _ _ _ rightLen, leftValue, rightValue]

private theorem realize_formula {n : Nat} (formula : DMFormula n) (pos : Positive formula) :
    ∀ base, n ≤ base → Realizes formula.eval formula.leaves base := by
  induction formula with
  | lit i sign =>
    intro base enough
    refine ⟨[], i.val, by intro gate member; simp at member, rfl, ?_, ?_⟩
    · have := i.isLt
      simpa using Nat.lt_of_lt_of_le this enough
    · intro x bank _ agrees
      change sign = true at pos
      change bank.getD i.val false = (if sign then x i else !x i)
      rw [pos]
      exact agrees i
  | and left right ihL ihR =>
    intro base enough
    have result := realize_join .and (Or.inl rfl) enough (ihL pos.1 base enough) (ihR pos.2)
    simpa [DMFormula.eval, DMFormula.leaves, GateOp.eval] using result
  | or left right ihL ihR =>
    intro base enough
    have result := realize_join .or (Or.inr rfl) enough (ihL pos.1 base enough) (ihR pos.2)
    simpa [DMFormula.eval, DMFormula.leaves, GateOp.eval] using result

theorem compile_positive {n : Nat} (formula : DMFormula n) (pos : Positive formula) :
    ∃ circuit : Circuit, Monotone2 circuit ∧ circuit.size + 1 = formula.leaves ∧
      ∀ x, circuit.eval (List.ofFn x) = formula.eval x := by
  obtain ⟨gates, output, mono, size, _, computes⟩ := realize_formula formula pos n (le_refl n)
  refine ⟨⟨gates, output⟩, mono, size, ?_⟩
  intro x
  exact computes x (List.ofFn x) (by simp) (fun i => by simp [i.isLt])

private theorem full_support {n : Nat} (gates : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (computes : ∀ x, (wiresFrom gates (List.ofFn x)).getD o false = f x)
    (falls : ∀ i, ∃ x, x i = false ∧ f x = true ∧ f (Function.update x i true) = false) :
    (suppsFrom gates (inputSupps n)).getD o ∅ = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  by_contra absent
  obtain ⟨x, _, src, dst⟩ := falls i
  have same := (agree_wiresFrom x (Function.update x i true) gates _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro j member
      have different : j ≠ i := fun eq => absent (eq ▸ member)
      simp [Function.update_of_ne different])
  rw [computes, computes, src, dst] at same
  contradiction

theorem complement_of_exact_charge {n : Nat} (positive : 0 < n) (gates : List Gate) (o : Nat)
    (ok : ∀ gate ∈ gates, NOk gate) (exactCharge : charges gates + 1 = n)
    (f : (Fin n → Bool) → Bool) (computes : ∀ x, (wiresFrom gates (List.ofFn x)).getD o false = f x)
    (falls : ∀ i, ∃ x, x i = false ∧ f x = true ∧ f (Function.update x i true) = false) :
    ∃ circuit : Circuit, Monotone2 circuit ∧ circuit.size + 1 = n ∧
      ∀ x, circuit.eval (List.ofFn x) = !(f x) := by
  have tight : (covered (suppsFrom gates (inputSupps n)) {o}).card = charges gates + ({o} : Finset Nat).card := by
    rw [show covered (suppsFrom gates (inputSupps n)) {o} = (suppsFrom gates (inputSupps n)).getD o ∅ from by simp [covered],
      full_support gates o f computes falls]
    simpa using exactCharge.symm
  obtain ⟨forest, semantics, bound⟩ := forest_of_tight positive gates {o} ok tight
  obtain ⟨formula, posFormula, leafCount, evalFormula⟩ :=
    positive_complement_of_formula f (forest o) (by simpa using bound)
      (fun x => (semantics o (by simp) x).trans (computes x)) falls
  obtain ⟨circuit, mono, size, eval⟩ := compile_positive formula posFormula
  exact ⟨circuit, mono, size.trans leafCount, fun x => (eval x).trans (evalFormula x)⟩

theorem charge_and_nots (gates : List Gate) (output : Nat) :
    charges (gates.map normGate) + PEqualNP.NotBracket.notCount ⟨gates, output⟩ = gates.length := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
    cases op : gate.op <;> simp [PEqualNP.NotBracket.notCount, charges, normGate, gateCharge, op] at ih ⊢ <;> omega

theorem complement_of_two_nots {n : Nat} (positive : 0 < n) (source : Circuit)
    (fan : FanInTwo source) (two : PEqualNP.NotBracket.notCount source = 2) (budget : source.size ≤ n + 1)
    (f : (Fin n → Bool) → Bool) (computes : ∀ x, source.eval (List.ofFn x) = f x)
    (falls : ∀ i, ∃ x, x i = false ∧ f x = true ∧ f (Function.update x i true) = false) :
    ∃ circuit : Circuit, Monotone2 circuit ∧ circuit.size + 1 = n ∧
      ∀ x, circuit.eval (List.ofFn x) = !(f x) := by
  let gates := source.gates.map normGate
  have ok : ∀ gate ∈ gates, NOk gate := by
    intro gate member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact normGate_nok old (fan old oldMember)
  have semantics (x : Fin n → Bool) : (wiresFrom gates (List.ofFn x)).getD source.output false = f x := by
    change (wiresFrom (source.gates.map normGate) (List.ofFn x)).getD source.output false = f x
    rw [wiresFrom_norm]
    exact computes x
  have lower : n ≤ charges gates + 1 := by
    have coveredBound := cnt_charged gates 0 (inputSupps n) ok cnt_inputs {source.output}
    simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at coveredBound
    rw [full_support gates source.output f semantics falls, Finset.card_univ, Fintype.card_fin] at coveredBound
    exact coveredBound
  have count : charges gates + PEqualNP.NotBracket.notCount source = source.size :=
    charge_and_nots source.gates source.output
  have exactCharge : charges gates + 1 = n := by omega
  exact complement_of_exact_charge positive gates source.output ok exactCharge f semantics falls

end AtlasTightCompile

namespace AtlasNearTightBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasLower

theorem countP_eq_notCount (circuit : Circuit) :
    circuit.gates.countP AtlasAlmostTightAntitone.isNotGate = PEqualNP.NotBracket.notCount circuit := by
  unfold PEqualNP.NotBracket.notCount
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro gate _
  simp [AtlasAlmostTightAntitone.isNotGate_true]

private theorem fan_of_mono (circuit : Circuit) (mono : Monotone2 circuit) : FanInTwo circuit := by
  intro gate member
  obtain ⟨kind, arity⟩ := mono gate member
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at kind ⊢
  exact ⟨kind.imp_right Or.inl, arity⟩

theorem complement_of_near_tight {n : Nat} (f : (Fin n → Bool) → Bool)
    (drops : AtlasTightAntitone.DropsInEveryCoordinate f)
    (acceptZero : f (fun _ => false) = true) (rejectOne : f (fun _ => true) = false)
    (fits : HasCircuitSize n f (n + 1)) : HasCircuitSize n (fun x => !(f x)) n := by
  obtain ⟨circuit, fan, budget, computes⟩ := fits
  let gates := circuit.gates.map normGate
  have ok : ∀ gate ∈ gates, NOk gate := by
    intro gate member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact normGate_nok old (fan old oldMember)
  have semantics (x : Fin n → Bool) : (wiresFrom gates (List.ofFn x)).getD circuit.output false = f x := by
    change (wiresFrom (circuit.gates.map normGate) (List.ofFn x)).getD circuit.output false = f x
    rw [wiresFrom_norm]
    exact computes x
  have influence (i : Fin n) : ∃ x : Fin n → Bool,
      (wiresFrom gates (List.ofFn (Function.update x i true))).getD circuit.output false ≠
        (wiresFrom gates (List.ofFn x)).getD circuit.output false := by
    obtain ⟨x, _, accepted, rejected⟩ := drops i
    refine ⟨x, ?_⟩
    rw [semantics, semantics, rejected, accepted]
    decide
  have necessary := AtlasTightAntitone.charged_support gates circuit.output ok influence
  have charged : charges gates + PEqualNP.NotBracket.notCount circuit = circuit.size :=
    AtlasTightCompile.charge_and_nots circuit.gates circuit.output
  have atMost : PEqualNP.NotBracket.notCount circuit ≤ 2 := by omega
  by_cases atMostOne : PEqualNP.NotBracket.notCount circuit ≤ 1
  · apply AtlasAlmostTightAntitone.complement_of_near_tight_one_not f drops acceptZero rejectOne
      circuit fan budget _ computes
    exact (countP_eq_notCount circuit).symm ▸ atMostOne
  · have two : PEqualNP.NotBracket.notCount circuit = 2 := by omega
    have nonzero : 0 < n := by
      by_contra absent
      have zero : n = 0 := by omega
      subst n
      have same : (fun _ : Fin 0 => false) = (fun _ : Fin 0 => true) := funext Fin.elim0
      rw [same, rejectOne] at acceptZero
      contradiction
    obtain ⟨dual, mono, gateCount, dualEval⟩ :=
      AtlasTightCompile.complement_of_two_nots nonzero circuit fan two budget f computes drops
    exact ⟨dual, fan_of_mono dual mono, by omega, dualEval⟩

end AtlasNearTightBridge

namespace AtlasTableSearch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The table of one gate, from the tables of the wires it reads. Meant for AND, OR and NOT
gates reading at most two wires. -/
def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

/-- One step of `tabs`. -/
def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

/-- The tables of all wires: the tables `T0` of the inputs, then one table per gate. -/
def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

/-- The gate is AND, OR or NOT and reads at most two wires. -/
def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

/-- The abstraction lemma: wire values at the point `p` are bits of the wire tables. -/
theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

/-- Every table one gate can add to the wire tables `S` (a missing wire reads `0`). -/
def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

/-- A list without repetitions, with the same members. -/
def nub (tables : List Nat) : List Nat := tables.eraseDups

theorem mem_nub (x : Nat) : ∀ tables : List Nat, x ∈ nub tables ↔ x ∈ tables := by
  intro tables
  exact List.mem_eraseDups

/-- The new tables one gate can add to `S`, without repetitions. -/
def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

/-- Some wire table of `S`, or the missing-wire table `0`, is good, using at most `k` more
gates. -/
def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

/-- The search depends on the wire tables only through which tables are present. -/
theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

/-- Soundness of the search: a circuit with at most `k` gates whose output table is good. -/
theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

/-- A table equal to `tgt` on the points below `B`, with `tgt < 2 ^ B`. -/
theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The lower bound from a failed search. The wire tables `T0` of the inputs must give, at
each point `p < B`, the input `pt p`; `f` must take the value `tgt.testBit p` there, and every
input on which `f` is checked must be some `pt p`. -/
theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

end AtlasTableSearch

namespace AtlasTableSearch

theorem reach_one (mask : Nat) (good : Nat → Bool) (wires : List Nat) :
    reach mask good 1 wires = ((0 :: wires).any good || (cands mask wires).any good) := by
  rw [reach_succ]
  cases present : (0 :: wires).any good with
  | true => simp
  | false =>
    simp only [Bool.false_or, reach]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    have appendOne (t : Nat) : (0 :: (wires ++ [t])).any good = good t := by
      change ((0 :: wires) ++ [t]).any good = good t
      rw [List.any_append, present]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.false_or]
    constructor
    · rintro ⟨t, ht, found⟩
      exact ⟨t, (mem_next mask wires t).mp ht |>.1, by rwa [appendOne] at found⟩
    · rintro ⟨t, ht, found⟩
      refine ⟨t, (mem_next mask wires t).mpr ⟨ht, ?_⟩, by rwa [appendOne]⟩
      intro old
      have seen : (0 :: wires).any good = true :=
        List.any_eq_true.mpr ⟨t, List.mem_cons_of_mem _ old, found⟩
      rw [present] at seen
      contradiction

def fastReach (mask : Nat) (good : Nat → Bool) : Nat → List Nat → Bool
  | 0, wires => (0 :: wires).any good
  | k + 1, wires =>
    if k = 0 then (0 :: wires).any good || (cands mask wires).any good
    else (0 :: wires).any good ||
      (next mask wires).any fun t => fastReach mask good k (wires ++ [t])

theorem reach_eq_fast (mask : Nat) (good : Nat → Bool) (k : Nat) (wires : List Nat) :
    reach mask good k wires = fastReach mask good k wires := by
  induction k generalizing wires with
  | zero => rfl
  | succ k ih =>
    by_cases last : k = 0
    · subst k
      exact reach_one mask good wires
    · rw [reach_succ]
      simp [fastReach, last, ih]

end AtlasTableSearch

namespace AtlasAntiMajority

open PEqualNP.MetaComplexity AtlasTableSearch

def function (x : Fin 3 → Bool) : Bool :=
  !((x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem majoritySearch : reach 255 (fun t => t % 256 == 232) 3 [170, 204, 240] = false := by
  rw [reach_eq_fast]
  decide +kernel

theorem majorityLowerThree : ¬ HasCircuitSize 3 (fun x => !(function x)) 3 := by
  apply lower_of_search 3 8 (fun x => !(function x)) [170, 204, 240] 232 3 (by norm_num) _ majoritySearch
  have rows : ∀ p, p < 8 →
      (List.ofFn fun i : Fin 3 => p.testBit i) =
        [170, 204, 240].map (fun t : Nat => t.testBit p) ∧
      (!(function (fun i => p.testBit i))) = Nat.testBit 232 p := by decide
  exact fun p hp => ⟨_, rows p hp⟩

theorem drops : AtlasTightAntitone.DropsInEveryCoordinate function := by
  intro i
  fin_cases i
  · exact ⟨fun j => decide (j = 1), by decide, by decide, by decide⟩
  · exact ⟨fun j => decide (j = 2), by decide, by decide, by decide⟩
  · exact ⟨fun j => decide (j = 0), by decide, by decide, by decide⟩

theorem lowerFour : ¬ HasCircuitSize 3 function 4 := by
  intro fit
  exact majorityLowerThree
    (AtlasNearTightBridge.complement_of_near_tight function drops (by decide) (by decide) fit)

theorem lower (size : Nat) (fit : HasCircuitSize 3 function size) : 5 ≤ size := by
  by_contra! tooSmall
  obtain ⟨c, fan, cost, eval⟩ := fit
  exact lowerFour ⟨c, fan, by omega, eval⟩

end AtlasAntiMajority

namespace AtlasPositiveComplement

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def negateOutput (n : Nat) (circuit : Circuit) : Circuit :=
  ⟨circuit.gates ++ [⟨.not, [circuit.output]⟩], n + circuit.size⟩

private theorem wires_length (circuit : Circuit) (input : List Bool) :
    (circuit.wires input).length = input.length + circuit.size := by
  unfold Circuit.wires Circuit.size
  generalize circuit.gates = gates
  induction gates generalizing input with
  | nil => simp
  | cons gate rest ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem negateOutput_eval {n : Nat} (circuit : Circuit) (x : Fin n → Bool) :
    (negateOutput n circuit).eval (List.ofFn x) = !(circuit.eval (List.ofFn x)) := by
  have count : (circuit.wires (List.ofFn x)).length = n + circuit.size := by simp [wires_length]
  simp only [Circuit.eval, Circuit.wires, negateOutput, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
  change ((circuit.wires (List.ofFn x)) ++ [!(circuit.eval (List.ofFn x))]).getD
    (n + circuit.size) false = !(circuit.eval (List.ofFn x))
  rw [← count, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]

theorem addOutputNot {n s : Nat} {f : (Fin n → Bool) → Bool}
    (fits : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f x)) (s + 1) := by
  obtain ⟨circuit, fan, size, computes⟩ := fits
  refine ⟨negateOutput n circuit, ?_, ?_, ?_⟩
  · intro gate member
    simp only [negateOutput, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact fan gate old
    · simp
  · simpa [negateOutput, Circuit.size] using Nat.succ_le_succ size
  · intro x
    rw [negateOutput_eval, computes]

theorem lowerFromComplement {n s k : Nat} {f : (Fin n → Bool) → Bool}
    (complementLower : ∀ t, HasCircuitSize n (fun x => !(f x)) t → k + 1 ≤ t)
    (fits : HasCircuitSize n f s) : k ≤ s := by
  exact Nat.le_of_succ_le_succ (complementLower (s + 1) (addOutputNot fits))

end AtlasPositiveComplement

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity AtlasRestrictionCertificates


private theorem fromAntiMajority {mask : Nat} (projection : Fin 7 → Fin 3)
    (same : ∀ x : Fin 3 → Bool, table mask (x ∘ projection) = AtlasAntiMajority.function x) :
    Lower mask 5 := by
  intro size small
  have projected := AtlasEight.Restrict.yn projection (table mask) size small
  rw [funext same] at projected
  exact AtlasAntiMajority.lower size projected


private def mask0 : Nat := ((0 * 2 ^ 32 + 65535) * 2 ^ 32 + 65535) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower0 : Lower mask0 5 :=
  fromAntiMajority ![0, 0, 0, 0, 0, 1, 2] (by decide +kernel)

private def mask1 : Nat := ((0 * 2 ^ 32 + 16777215) * 2 ^ 32 + 65535) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower1 : Lower mask1 6 :=
  single (child := mask0) 3 true 80 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0

private def mask2 : Nat := ((0 * 2 ^ 32 + 16777215) * 2 ^ 32 + 252706815) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower2 : Lower mask2 7 :=
  single (child := mask1) 2 true 48 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1

private def mask3 : Nat := ((0 * 2 ^ 32 + 16711935) * 2 ^ 32 + 16711935) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower3 : Lower mask3 5 :=
  fromAntiMajority ![0, 0, 0, 0, 0, 1, 2] (by decide +kernel)

private def mask4 : Nat := ((0 * 2 ^ 32 + 16711935) * 2 ^ 32 + 16777215) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower4 : Lower mask4 6 :=
  single (child := mask3) 4 true 40 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower3

private def mask5 : Nat := ((0 * 2 ^ 32 + 16711935) * 2 ^ 32 + 1048575) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower5 : Lower mask5 7 :=
  single (child := mask4) 2 false 48 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4

private def mask6 : Nat := ((0 * 2 ^ 32 + 16724991) * 2 ^ 32 + 51380223) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower6 : Lower mask6 9 :=
  both (childFalse := mask2) (childTrue := mask5)
    1 56 0 127 0 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower2 lower5

private def mask7 : Nat := ((0 * 2 ^ 32 + 16777215) * 2 ^ 32 + 16777215) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower7 : Lower mask7 6 :=
  single (child := mask0) 3 true 48 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0

private def mask8 : Nat := ((0 * 2 ^ 32 + 16777215) * 2 ^ 32 + 1048575) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower8 : Lower mask8 8 :=
  both (childFalse := mask7) (childTrue := mask1)
    2 48 0 127 0 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower7 lower1

private def mask9 : Nat := ((0 * 2 ^ 32 + 16724991) * 2 ^ 32 + 1048575) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower9 : Lower mask9 9 :=
  single (child := mask8) 1 false 72 0 127
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower8

private def mask10 : Nat := ((0 * 2 ^ 32 + 16724991) * 2 ^ 32 + 17825791) * 2 ^ 32 + 4294967295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem lower10 : Lower mask10 11 :=
  both (childFalse := mask6) (childTrue := mask9)
    0 56 0 127 0 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower6 lower9

def target (x : Fin 7 → Bool) : Bool := table (((4294967295 * 2 ^ 32 + 4278242304) * 2 ^ 32 + 4277141504) * 2 ^ 32 + 0) x


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem opposite : ∀ x : Fin 7 → Bool,
    Bool.not (target x) = table mask10 x := by
  intro x
  have encoded : (((4294967295 * 2 ^ 32 + 4278242304) * 2 ^ 32 + 4277141504) * 2 ^ 32 + 0) = (2 ^ 128 - 1 : Nat) ^^^ mask10 :=
    by decide +kernel
  have valid : tableIndex x < 128 := by
    unfold tableIndex
    calc
      _ ≤ ∑ i : Fin 7, (2 : Nat) ^ (i : Nat) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> simp
      _ < 128 := by decide +kernel
  unfold target table
  rw [encoded, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true_eq.mpr valid]
  cases (mask10.testBit (tableIndex x)) <;> decide

private theorem lowerOfOpposite : ∀ s, HasCircuitSize 7 target s → 10 ≤ s := by
  intro s fits
  apply AtlasPositiveComplement.lowerFromComplement (k := 10) ?_ fits
  intro bound small
  rw [funext opposite] at small
  exact lower10 bound small


private def circuit : Circuit := ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨circuit, ?_, by decide +kernel, ?_⟩
  · simp [FanInTwo, circuit]
  · decide +kernel

theorem sizeBounds : HasCircuitSize 7 target 10 ∧ ∀ s, HasCircuitSize 7 target s → 10 ≤ s :=
  ⟨upper, lowerOfOpposite⟩

end PEqualNP.Outside.V_meta_103076__k10_aux

theorem PEqualNP.Outside.V_meta_103076__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((4294967295 * 2 ^ 32 + 4278242304) * 2 ^ 32 + 4277141504) * 2 ^ 32 + 0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((4294967295 * 2 ^ 32 + 4278242304) * 2 ^ 32 + 4277141504) * 2 ^ 32 + 0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := PEqualNP.Outside.V_meta_103076__k10_aux.sizeBounds
