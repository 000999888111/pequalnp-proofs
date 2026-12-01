import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124103__k14_aux.Restriction
open Classical
open PEqualNP.CircuitLowerBounds

abbrev Col (T : Type) := T → Bool
def meet {T : Type} (a b : Col T) : Col T := fun t => a t && b t
def join {T : Type} (a b : Col T) : Col T := fun t => a t || b t
def inv {T : Type} (a : Col T) : Col T := fun t => !(a t)

variable {T : Type} [Fintype T]
abbrev Bank (T : Type) := Finset (Col T)
def relates (s : Bank T) (x y : T) : Prop := ∀ w∈s, w x=true → w y=true
def stableOn (s : Bank T) (w : Col T) : Prop := ∀x y, relates s x y → w x=true → w y=true

inductive Builds (A : Bank T) : ℕ → Bank T → Prop where
  | start : Builds A 0 A
  | both {k : ℕ} {S : Bank T} {a b : Col T} (h : Builds A k S) (ha : a∈S) (hb : b∈S)
      (fresh : meet a b∉S) : Builds A k (insert (meet a b) S)
  | either {k : ℕ} {S : Bank T} {a b : Col T} (h : Builds A k S) (ha : a∈S) (hb : b∈S)
      (fresh : join a b∉S) : Builds A k (insert (join a b) S)
  | invert {k : ℕ} {S : Bank T} {a : Col T} (h : Builds A k S) (ha : a∈S)
      (fresh : inv a∉S) : Builds A (k+1) (insert (inv a) S)

def readCol (ws : List (Col T)) (i : ℕ) : Col T := ws.getD i (fun _ => false)
def evalGate (ws : List (Col T)) (g : Gate) : Col T :=
  fun t => g.op.eval (g.inputs.map (fun i => readCol ws i t))
def pushCol (ws : List (Col T)) (g : Gate) := ws++[evalGate ws g]
def atRow (ws : List (Col T)) (t : T) : List Bool := ws.map (fun w => w t)
def pushBool (vs : List Bool) (g : Gate) := vs++[g.op.eval (g.inputs.map fun i => vs.getD i false)]
def legal (g : Gate) : Prop := (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2
def cost (g : Gate) : ℕ := match g.op with | .not => 1 | _ => 0
def tally (gs : List Gate) : ℕ := (gs.map cost).sum
def back (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i, ∀h:i<gs.length, ∀j∈gs[i].inputs,j<n+i

theorem index_witness (ws : List (Col T)) {a : Col T} (mem : a∈ws) :
    ∃i<ws.length,readCol ws i=a := by
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem mem
  exact ⟨i,hi,by rwa [readCol,List.getD_eq_getElem _ _ hi]⟩

theorem back_append (n : ℕ) (gs : List Gate) (g : Gate) (prev : back n gs)
    (ok : ∀i∈g.inputs,i<n+gs.length) : back n (gs++[g]) := by
  intro i hi j hj
  by_cases lt : i<gs.length
  · rw [List.getElem_append_left lt] at hj
    exact prev i lt j hj
  · have bound : i < gs.length+1 := by simpa using hi
    have e : i=gs.length := by omega
    subst i
    apply ok j
    simpa using hj

theorem run_length (gs : List Gate) (ws : List (Col T)) : (gs.foldl pushCol ws).length=ws.length+gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_cons,pushCol,List.length_append,List.length_singleton,List.length_nil];omega

theorem run_semantics (gs : List Gate) (ws : List (Col T)) (t : T) :
    atRow (gs.foldl pushCol ws) t=gs.foldl pushBool (atRow ws t) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih]
    congr 1
    have rd (i : ℕ) : readCol ws i t = (atRow ws t).getD i false :=
      (List.getD_map ws (fun _ => false) (n:=i) (fun w : Col T => w t)).symm
    simp only [atRow,pushCol,List.map_append,List.map_cons,List.map_nil,evalGate,pushBool]
    congr 2
    exact congrArg g.op.eval (List.map_congr_left fun i _ => rd i)

def Compiled (ins : List (Col T)) (k : ℕ) (S : Bank T) : Prop :=
  ∃gs : List Gate, (∀g∈gs,legal g) ∧ back ins.length gs ∧ tally gs=k ∧
    ins.toFinset.card+gs.length=S.card ∧ (gs.foldl pushCol ins).toFinset=S

theorem add_gate (ins : List (Col T)) (S : Bank T) (a : Col T) (k d : ℕ)
    (old : Compiled ins k S) (fresh : a∉S)
    (make : ∀ws : List (Col T), ws.toFinset=S → ∃g : Gate,
      legal g ∧ (∀i∈g.inputs,i<ws.length) ∧ cost g=d ∧ evalGate ws g=a) :
    Compiled ins (k+d) (insert a S) := by
  obtain ⟨gs,leg,backG,used,size,mem⟩:=old
  obtain ⟨g,lg,indices,how,val⟩:=make _ mem
  refine ⟨gs++[g],?_,back_append _ _ g backG (fun i hi => by simpa only [run_length] using indices i hi),?_,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with z|z
    · exact leg v z
    · exact List.mem_singleton.mp z ▸ lg
  · simpa [tally,how] using congrArg (fun n => n+d) used
  · rw [Finset.card_insert_of_notMem fresh]
    simp;omega
  · simp [List.foldl_append,pushCol,val,mem]

theorem compile {ins : List (Col T)} {S : Bank T} {k : ℕ} (h : Builds ins.toFinset k S) : Compiled ins k S := by
  induction h with
  | start =>
    exact ⟨[],by simp,by simp [back],rfl,by simp,rfl⟩
  | @both k S a b _ ha hb fresh ih =>
    apply add_gate ins S (meet a b) k 0 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    obtain ⟨j,hj,bj⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ hb))
    exact ⟨⟨.and,[i,j]⟩,by simp [legal],by simpa using And.intro hi hj,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,bj,meet]⟩
  | @either k S a b _ ha hb fresh ih =>
    apply add_gate ins S (join a b) k 0 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    obtain ⟨j,hj,bj⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ hb))
    exact ⟨⟨.or,[i,j]⟩,by simp [legal],by simpa using And.intro hi hj,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,bj,join]⟩
  | @invert k S a _ ha fresh ih =>
    apply add_gate ins S (inv a) k 1 ih fresh
    intro ws eq
    obtain ⟨i,hi,ai⟩:=index_witness ws (List.mem_toFinset.mp (eq ▸ ha))
    exact ⟨⟨.not,[i]⟩,by simp [legal],by simpa using hi,rfl,
      by funext t;simp [evalGate,GateOp.eval,ai,inv]⟩

theorem tally_eq (D : Circuit) : tally D.gates=PEqualNP.NotBracket.notCount D := by
  unfold tally PEqualNP.NotBracket.notCount
  induction D.gates with
  | nil => rfl
  | cons g gs ih => cases e:g.op <;> simp [cost,ih,e] <;> omega

def Displays (ins : List (Col T)) (D : Circuit) (S : Bank T) : Prop :=
  ∀w∈S, ∃i : Fin (ins.length+D.size), ∀t : T, (D.wires (atRow ins t)).getD i.val false=w t

theorem display_iff (ins : List (Col T)) (D : Circuit) (S : Bank T) :
    Displays ins D S ↔ S⊆(D.gates.foldl pushCol ins).toFinset := by
  let ws:=D.gates.foldl pushCol ins
  have len : ws.length=ins.length+D.size := run_length _ _
  have atIndex (i : ℕ) (t : T) : readCol ws i t=(D.wires (atRow ins t)).getD i false := by
    have rd := (List.getD_map ws (fun _ => false) (n:=i) (fun w : Col T => w t)).symm
    change readCol ws i t=(atRow ws t).getD i false at rd
    have eq : atRow ws t=D.wires (atRow ins t) := run_semantics _ _ _
    rwa [eq] at rd
  constructor
  · intro shown w hw
    obtain ⟨i,hi⟩:=shown w hw
    have eq : readCol ws i.val=w := funext (fun t => (atIndex _ t).trans (hi t))
    have small : i.val<ws.length := by rw [len];exact i.isLt
    apply List.mem_toFinset.mpr
    rw [←eq,readCol,List.getD_eq_getElem _ _ small]
    exact List.getElem_mem _
  · intro sub w hw
    obtain ⟨i,hi,eq⟩:=index_witness ws (List.mem_toFinset.mp (sub hw))
    refine ⟨⟨i,len ▸ hi⟩,?_⟩
    intro t
    exact (atIndex i t).symm.trans (congrFun eq t)

theorem gates_lower (ins : List (Col T)) (D : Circuit) (S : Bank T) (shown : Displays ins D S) :
    S.card ≤ ins.toFinset.card+D.size := by
  have inc := (display_iff _ _ _).mp shown
  have bound (gs : List Gate) (ws : List (Col T)) :
      (gs.foldl pushCol ws).toFinset.card≤ws.toFinset.card+gs.length := by
    induction gs generalizing ws with
    | nil => simp
    | cons g gs ih =>
      have h:=ih (pushCol ws g)
      have one : (pushCol ws g).toFinset.card≤ws.toFinset.card+1 := by
        change (ws++[evalGate ws g]).toFinset.card≤_
        simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,
          Finset.union_singleton]
        exact Finset.card_insert_le _ _
      simp only [List.foldl_cons,List.length_cons]
      omega
  exact (Finset.card_le_card inc).trans (bound _ _)

open PEqualNP.CircuitLowerBounds

def argsOf (g : Gate) : List ℕ := match g.op with | .not => g.inputs.take 1 | _ => g.inputs
def fee (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1
def binaryCount (C : Circuit) : ℕ := (C.gates.map fee).sum

def before (n : ℕ) (g : Gate) (w : Finset ℕ) : Finset ℕ :=
  if n∈w then w.erase n ∪ (argsOf g).toFinset else w
def backwards : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _,[],w => w
  | n,g::gs,w => before n g (backwards (n+1) gs w)
def support (n : ℕ) (C : Circuit) := backwards n C.gates {C.output}

theorem args_count (g : Gate) (h : g.inputs.length≤2) : (argsOf g).length≤fee g+1 := by
  cases op:g.op <;> simp [argsOf,fee,op,h]

theorem before_card (n : ℕ) (g : Gate) (w : Finset ℕ) (h : g.inputs.length≤2) :
    (before n g w).card ≤ w.card+fee g := by
  by_cases hn : n∈w
  · rw [before,ite_eq_left hn]
    have a:=Finset.card_union_le (w.erase n) (argsOf g).toFinset
    rw [Finset.card_erase_of_mem hn] at a
    have b:=(List.toFinset_card_le (argsOf g)).trans (args_count g h)
    have positive:=Finset.card_pos.mpr ⟨n,hn⟩
    omega
  · simp [before,hn]

theorem support_bound (n : ℕ) (C : Circuit) (h : ∀g∈C.gates, g.inputs.length≤2) :
    (support n C).card ≤ binaryCount C+1 := by
  have all (gs : List Gate) (w : Finset ℕ) (k : ℕ) (lg : ∀g∈gs,g.inputs.length≤2) :
      (backwards k gs w).card ≤ w.card+(gs.map fee).sum := by
    induction gs generalizing k with
    | nil => simp [backwards]
    | cons g gs ih =>
      have rem:=ih (k+1) (fun t ht => lg t (by simp [ht]))
      have drop:=before_card k g (backwards (k+1) gs w) (lg g (by simp))
      simp only [backwards,List.map_cons,List.sum_cons]
      omega
  simpa [support,binaryCount,Nat.add_comm] using all C.gates {C.output} n h

theorem fee_tally (C : Circuit) : binaryCount C+PEqualNP.NotBracket.notCount C=C.size := by
  rw [←tally_eq]
  unfold binaryCount tally Circuit.size
  induction C.gates with
  | nil => rfl
  | cons g gs ih => cases hg:g.op <;> simp [fee,cost,hg] <;> omega

theorem snoc_other {α : Type} (l : List α) (x d : α) {j : ℕ} (h : j≠l.length) :
    (l++[x]).getD j d=l.getD j d := by
  by_cases lt : j < l.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]

def Preserves (R : Bool → Bool → Prop) (g : Gate) : Prop :=
  ∀f h : ℕ→Bool, (∀i∈argsOf g,R (f i) (h i)) → R (g.op.eval (g.inputs.map f)) (g.op.eval (g.inputs.map h))

theorem preserves_eq (g : Gate) : Preserves Eq g := by
  intro f h yes
  by_cases hn:g.op=.not
  · cases hi:g.inputs with
    | nil => simp [hi]
    | cons a l =>
      have e:=yes a (by simp [argsOf,hn,hi])
      simp [hn,hi,GateOp.eval,e]
  · have eq : g.inputs.map f=g.inputs.map h := List.map_congr_left (fun i hi => yes i (by
        cases op:g.op <;> simp_all [argsOf]))
    rw [eq]

def rises (x y : Bool) : Prop := x=true → y=true
theorem preserves_rises (g : Gate) (lg : g.op=.and ∨ g.op=.or) : Preserves rises g := by
  intro f h yes hit
  rcases lg with op|op
  · have hg : ∀i∈g.inputs,f i=true := by simpa [op,GateOp.eval] using hit
    simp only [op,GateOp.eval,List.all_map,List.all_eq_true]
    intro i hi
    exact yes i (by simpa [argsOf,op] using hi) (hg i hi)
  · have hg : ∃i∈g.inputs,f i=true := by simpa [op,GateOp.eval] using hit
    obtain ⟨i,hi,ok⟩:=hg
    simp only [op,GateOp.eval,List.any_map,List.any_eq_true]
    exact ⟨i,hi,yes i (by simpa [argsOf,op] using hi) ok⟩

theorem step_compare (R : Bool→Bool→Prop) (g : Gate) (w : Finset ℕ) (u v : List Bool)
    (same : u.length=v.length) (rule : Preserves R g)
    (rel : ∀i∈before u.length g w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((pushBool u g).getD i false) ((pushBool v g).getD i false) := by
  intro i hi
  by_cases isNew:i=u.length
  · subst i
    have hv : v.length∈w := same ▸ hi
    have a : (pushBool u g).getD u.length false=g.op.eval (g.inputs.map fun i => u.getD i false) := by simp [pushBool]
    have b : (pushBool v g).getD u.length false=g.op.eval (g.inputs.map fun i => v.getD i false) := by rw [same];simp [pushBool]
    rw [a,b]
    apply rule
    intro j hj
    exact rel j (by simp only [before,ite_eq_left hi];exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
  · have ne : i≠v.length := fun e => isNew (e.trans same.symm)
    change R ((_++[_]).getD i false) ((_++[_]).getD i false)
    rw [snoc_other _ _ _ isNew,snoc_other _ _ _ ne]
    apply rel
    by_cases hit:u.length∈w
    · exact (by rw [before,ite_eq_left hit];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨isNew,hi⟩))
    · simpa [before,hit] using hi

theorem cone_compare (R : Bool→Bool→Prop) (gs : List Gate) (w : Finset ℕ) (u v : List Bool)
    (sz : u.length=v.length) (rules : ∀g∈gs,Preserves R g)
    (rel : ∀i∈backwards u.length gs w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((gs.foldl pushBool u).getD i false) ((gs.foldl pushBool v).getD i false) := by
  induction gs generalizing u v with
  | nil => exact rel
  | cons g gs ih =>
    have next : (pushBool u g).length=u.length+1 := by simp [pushBool]
    apply ih (pushBool u g) (pushBool v g) (by simp [pushBool,sz]) (fun t ht => rules t (by simp [ht]))
    rw [next]
    exact step_compare R g _ u v sz (rules g (by simp)) rel

theorem eval_compare (R : Bool→Bool→Prop) (C : Circuit) (n : ℕ) (u v : List Bool)
    (hu : u.length=n) (hv : v.length=n) (rules : ∀g∈C.gates,Preserves R g)
    (rel : ∀i∈support n C,R (u.getD i false) (v.getD i false)) : R (C.eval u) (C.eval v) := by
  exact cone_compare R C.gates {C.output} u v (hu.trans hv.symm) rules (hu.symm ▸ rel) _ (by simp)

open PEqualNP.MetaComplexity PEqualNP.Represents
theorem lit_length {n m : ℕ} (i : Fin n) (j : Fin m) : (oneEach i j).length=n+m := by simp [oneEach]

theorem lit_bit {n m : ℕ} (i : Fin n) (j : Fin m) (k : ℕ) :
    (oneEach i j).getD k false=true ↔ k=i.val ∨ k=n+j.val := by
  by_cases lt : k < n
  · have eq : (oneEach i j).getD k false=decide (k=i.val) := by
      unfold oneEach
      rw [List.getD_append _ _ _ _ (by simpa using lt),List.getD_eq_getElem _ _ (by simpa using lt)]
      simp [Fin.ext_iff]
    rw [eq,decide_eq_true_eq]
    omega
  · unfold oneEach
    rw [List.getD_append_right _ _ _ _ (by simp;omega)]
    simp only [List.length_ofFn]
    by_cases valid : k-n<m
    · rw [List.getD_eq_getElem _ _ (by simpa using valid)]
      simp only [List.getElem_ofFn,Fin.ext_iff,decide_eq_true_eq]
      have hi:=i.isLt
      omega
    · rw [List.getD_eq_default _ _ (by simp;omega)]
      have hi:=i.isLt
      have hj:=j.isLt
      simp;omega

def act {T : Type} (isOr : Bool) (a b : Col T) : Col T := if isOr then join a b else meet a b
def flipCol {T : Type} (f : Bool) (a : Col T) : Col T := if f then inv a else a
def Stage (A : Bank T) (b t : ℕ) (S : Bank T) : Prop :=
  ∃j≤t, Builds A j S ∧ S.card≤A.card+b+j

theorem initial_stage (A : Bank T) : Stage A 0 0 A := ⟨0,le_rfl,.start,by simp⟩
theorem widen {A S : Bank T} {b t c k : ℕ} (st : Stage A b t S) (bb : b≤c) (tt : t≤k) : Stage A c k S := by
  obtain ⟨j,hj,build,sz⟩:=st
  exact ⟨j,hj.trans tt,build,by omega⟩

theorem add_op {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (isOr : Bool) (x y : Col T)
    (hx : x∈S) (hy : y∈S) :
    ∃U : Bank T, Stage A (b+1) t U ∧ S⊆U ∧ act isOr x y∈U := by
  classical
  let w:=act isOr x y
  refine ⟨insert w S,?_,Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  obtain ⟨j,hj,prev,sz⟩:=run
  refine ⟨j,hj,?_,?_⟩
  · by_cases has:w∈S
    · rwa [Finset.insert_eq_of_mem has]
    · cases isOr with
      | false => exact .both prev hx hy has
      | true => exact .either prev hx hy has
  · have le:=Finset.card_insert_le w S
    omega

theorem add_inv {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (x : Col T) (hx : x∈S) :
    ∃U : Bank T, Stage A b (t+1) U ∧ S⊆U ∧ inv x∈U := by
  classical
  refine ⟨insert (inv x) S,?_,Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  by_cases has:inv x∈S
  · rw [Finset.insert_eq_of_mem has]
    exact widen run le_rfl (by omega)
  · obtain ⟨j,hj,prev,sz⟩:=run
    refine ⟨j+1,by omega,.invert prev hx has,?_⟩
    rw [Finset.card_insert_of_notMem has]
    omega

def disjoin (l : List (Col T)) : Col T := fun x => l.any (fun u => u x)
theorem join_list {A S : Bank T} {b t : ℕ} (run : Stage A b t S) (l : List (Col T))
    (nonempty : l≠[]) (allIn : ∀a∈l,a∈S) :
    ∃U : Bank T, Stage A (b+(l.length-1)) t U ∧ S⊆U ∧ disjoin l∈U := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hx:=allIn x (by simp)
    by_cases empty:l=[]
    · subst l
      have eq : disjoin [x]=x := by funext i;simp [disjoin]
      exact ⟨S,by simpa using run,fun _ h => h,eq.symm ▸ hx⟩
    · obtain ⟨V,st,add,vy⟩:=ih empty (fun u hu => allIn u (by simp [hu]))
      obtain ⟨U,ok,more,final⟩:=add_op st true x (disjoin l) (add hx) vy
      have eq : disjoin (x::l)=act true x (disjoin l) := by funext i;simp [disjoin,act,join]
      have pos : 0 < l.length := List.length_pos_iff.mpr empty
      exact ⟨U,by simpa only [List.length_cons,Nat.add_one_sub_one,
        show b+(l.length-1)+1=b+l.length from by omega] using ok,add.trans more,eq.symm ▸ final⟩

abbrev Cells (n m : ℕ) := Fin n × Fin m
def rowCol {n m : ℕ} (i : Fin n) : Col (Cells n m) := fun z => decide (i=z.1)
def colCol {n m : ℕ} (j : Fin m) : Col (Cells n m) := fun z => decide (j=z.2)
def matrixInputs (n m : ℕ) : List (Col (Cells n m)) := List.ofFn (@rowCol n m) ++ List.ofFn (@colCol n m)
def rowGroup {n : ℕ} (m : ℕ) (X : Finset (Fin n)) : Col (Cells n m) := fun p => decide (p.1∈X)
def colGroup (n : ℕ) {m : ℕ} (Y : Finset (Fin m)) : Col (Cells n m) := fun p => decide (p.2∈Y)

theorem matrix_row {n m : ℕ} (i : Fin n) (j : Fin m) : atRow (matrixInputs n m) (i,j)=oneEach i j := by
  simp [matrixInputs,rowCol,colCol,atRow,oneEach,List.map_ofFn,Function.comp_def]
theorem row_mem {n m : ℕ} (i : Fin n) : rowCol i∈(matrixInputs n m).toFinset :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
theorem col_mem {n m : ℕ} (j : Fin m) : colCol j∈(matrixInputs n m).toFinset :=
  List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem make_group {α : Type} [Fintype α] [DecidableEq α] {A S : Bank T} {b t : ℕ} (run : Stage A b t S)
    (proj : T→α) (X : Finset α) (hn : X.Nonempty)
    (raw : ∀i∈X,(fun r => decide (i=proj r))∈S) :
    ∃U : Bank T, Stage A (b+(X.card-1)) t U ∧ S⊆U ∧ (fun r => decide (proj r∈X))∈U := by
  classical
  let l:=X.toList.map (fun i => fun r : T => decide (i=proj r))
  have nonempty : l≠[] := by
    have lsz : l.length=X.card := by simp [l]
    have pos:=Finset.card_pos.mpr hn
    intro e
    simp [e] at lsz
    omega
  obtain ⟨U,ok,inc,hit⟩:=join_list run l nonempty (by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    exact raw i (Finset.mem_toList.mp hi))
  have eq : disjoin l=(fun r => decide (proj r∈X)) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [disjoin,l]
  exact ⟨U,by simpa [l] using ok,inc,eq ▸ hit⟩

theorem count_parts {n m : ℕ} (S : Finset ℕ) (X : Finset (Fin n)) (Y : Finset (Fin m))
    (L : ∀i∈X,i.val∈S) (R : ∀j∈Y,n+j.val∈S) : X.card+Y.card≤S.card := by
  classical
  let left:=X.image (fun i => i.val)
  let right:=Y.image (fun j => n+j.val)
  have dis : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro v u w
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp u
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp w
    change i.val=v at hi
    change n+j.val=v at hj
    have own:=i.isLt
    omega
  have includes : left∪right⊆S := by
    intro x h
    rcases Finset.mem_union.mp h with l|r
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp l
      exact L i hi
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp r
      exact R j hj
  have cl : left.card=X.card := Finset.card_image_of_injective _ Fin.val_injective
  have cr : right.card=Y.card := Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  have count:=Finset.card_le_card includes
  rwa [Finset.card_union_of_disjoint dis,cl,cr] at count

def Fixed {Q : Type} (f : Col Q) : Prop := ∃b:Bool,∀x,f x=b
noncomputable def wt {Q : Type} (f : Col Q) : ℕ := if Fixed f then 1 else 0

theorem fixed_const {Q : Type} (b : Bool) : Fixed (fun _ : Q => b) := ⟨b,fun _ => rfl⟩
theorem fixed_inv {Q : Type} (f : Col Q) : Fixed (inv f) ↔ Fixed f := by
  constructor <;> rintro ⟨b,h⟩
  · refine ⟨!b,?_⟩
    intro x
    have eq:=h x
    change (!(f x))=b at eq
    cases b <;> cases hv:f x <;> simp_all
  · exact ⟨!b,fun x => by simp [inv,h x]⟩
theorem fixed_act {Q : Type} (op : Bool) {f g : Col Q} (a:Fixed f) (b:Fixed g) : Fixed (act op f g) := by
  obtain ⟨u,hu⟩:=a
  obtain ⟨v,hv⟩:=b
  exact ⟨if op then u || v else u && v,fun x => by cases op <;> simp [act,join,meet,hu x,hv x]⟩

noncomputable def pairCharge {Q : Type} (f g : Col Q) : ℕ := if Fixed f ∨ Fixed g then 0 else 1
noncomputable def charged (ws : List (Col T)) (g : Gate) : ℕ :=
  match g.op,g.inputs with
  | .and,[i,j] | .or,[i,j] => pairCharge (readCol ws i) (readCol ws j)
  | _,_ => 0
noncomputable def pay : List Gate → List (Col T) → ℕ
  | [],_ => 0
  | g::gs,ws => charged ws g+pay gs (pushCol ws g)
noncomputable def constWires (ws : List (Col T)) (S : Finset ℕ) := S.filter (fun i => Fixed (readCol ws i))
noncomputable def mass (ws : List (Col T)) (S : Finset ℕ) := (constWires ws S).card

theorem mass_union (ws : List (Col T)) (U V : Finset ℕ) : mass ws (U∪V)≤mass ws U+mass ws V := by
  simp only [mass,constWires,Finset.filter_union]
  exact Finset.card_union_le _ _
theorem mass_single (ws : List (Col T)) (i : ℕ) : mass ws {i}=wt (readCol ws i) := by
  by_cases h:Fixed (readCol ws i) <;> simp [mass,constWires,Finset.filter_singleton,wt,h]
theorem mass_two (ws : List (Col T)) (i j : ℕ) : mass ws {i,j}≤wt (readCol ws i)+wt (readCol ws j) := by
  simpa only [Finset.singleton_union,mass_single] using mass_union ws {i} {j}

theorem gate_shapes (g : Gate) (lg : legal g) :
    g.inputs=[] ∨ (∃i,g.inputs=[i]) ∨ ∃i j,g.inputs=[i,j] := by
  obtain ⟨_,size⟩:=lg
  cases e:g.inputs with
  | nil => simp
  | cons i l => cases l with
    | nil => simp
    | cons j rest => cases rest with
      | nil => simp
      | cons k rest => simp [e] at size

theorem pair_bound (op : Bool) (a b : Col T) :
    wt a+wt b+pairCharge a b≤wt (act op a b)+1 := by
  by_cases ha:Fixed a <;> by_cases hb:Fixed b
  · simp [wt,pairCharge,ha,hb,fixed_act op ha hb]
  all_goals simp [wt,pairCharge,ha,hb]

theorem eval_empty (ws : List (Col T)) (op : GateOp) :
    evalGate ws ⟨op,[]⟩=(fun _ => op.eval []) := rfl
theorem eval_single (ws : List (Col T)) (op : GateOp) (i : ℕ) (h : op=.and ∨ op=.or) :
    evalGate ws ⟨op,[i]⟩=readCol ws i := by
  rcases h with rfl|rfl <;> funext t <;> simp [evalGate,GateOp.eval]
theorem eval_pair_and (ws : List (Col T)) (i j : ℕ) :
    evalGate ws ⟨.and,[i,j]⟩=act false (readCol ws i) (readCol ws j) := by
  funext t;simp [evalGate,GateOp.eval,act,meet]
theorem eval_pair_or (ws : List (Col T)) (i j : ℕ) :
    evalGate ws ⟨.or,[i,j]⟩=act true (readCol ws i) (readCol ws j) := by
  funext t;simp [evalGate,GateOp.eval,act,join]
theorem eval_not (ws : List (Col T)) (i : ℕ) (l : List ℕ) :
    evalGate ws ⟨.not,i::l⟩=inv (readCol ws i) := by funext t;simp [evalGate,GateOp.eval,inv]

theorem local_inequality (ws : List (Col T)) (g : Gate) (lg : legal g) :
    mass ws (argsOf g).toFinset+charged ws g≤wt (evalGate ws g)+fee g := by
  have shapes:=gate_shapes g lg
  obtain ⟨op,l⟩:=g
  obtain ⟨ops,sz⟩:=lg
  change op=.and ∨ op=.or ∨ op=.not at ops
  change l=[] ∨ (∃i,l=[i]) ∨ ∃i j,l=[i,j] at shapes
  rcases ops with rfl|rfl|rfl <;> rcases shapes with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · simp [mass,constWires,argsOf,charged,fee]
  · rw [eval_single _ _ _ (.inl rfl)];simp [argsOf,charged,mass_single,fee]
  · rw [eval_pair_and]
    have bound:=pair_bound false (readCol ws i) (readCol ws j)
    have add:=mass_two ws i j
    simp only [argsOf,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,charged,fee]
    omega
  · simp [mass,constWires,argsOf,charged,fee]
  · rw [eval_single _ _ _ (.inr rfl)];simp [argsOf,charged,mass_single,fee]
  · rw [eval_pair_or]
    have bound:=pair_bound true (readCol ws i) (readCol ws j)
    have add:=mass_two ws i j
    simp only [argsOf,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,charged,fee]
    omega
  · simp [mass,constWires,argsOf,charged,fee]
  · simp [argsOf,charged,fee,mass_single,eval_not,wt,fixed_inv]
  · simp [argsOf,charged,fee,mass_single,eval_not,wt,fixed_inv]

theorem charged_le (ws : List (Col T)) (g : Gate) : charged ws g≤fee g := by
  obtain ⟨op,l⟩:=g
  cases op <;> cases l with
  | nil => simp [charged,fee]
  | cons i tail => cases tail with
    | nil => simp [charged,fee]
    | cons j tail => cases tail <;> simp [charged,fee,pairCharge] <;> split <;> omega

theorem mass_unchanged (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (absent : ws.length∉S) :
    mass (pushCol ws g) S=mass ws S := by
  apply congrArg Finset.card
  ext i
  simp only [constWires,Finset.mem_filter]
  by_cases hi:i∈S
  · have ne:i≠ws.length:=fun e=>absent (e ▸ hi)
    simp only [readCol,pushCol,snoc_other _ _ _ ne]
  · simp [hi]

theorem mass_at (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (has : ws.length∈S) :
    mass (pushCol ws g) S=mass ws (S.erase ws.length)+wt (evalGate ws g) := by
  have old:=mass_unchanged ws g (S.erase ws.length) (Finset.notMem_erase _ _)
  have eq : readCol (pushCol ws g) ws.length=evalGate ws g := by simp [readCol,pushCol]
  conv_lhs => rw [←Finset.insert_erase has]
  simp only [mass,constWires,Finset.filter_insert,eq] at *
  by_cases h:Fixed (evalGate ws g)
  · rw [ite_eq_left h,Finset.card_insert_of_notMem (fun hi => (Finset.notMem_erase _ _) (Finset.mem_filter.mp hi).1)]
    simp [old,wt,h]
  · simp [old,wt,h]

theorem mass_advance (ws : List (Col T)) (g : Gate) (S : Finset ℕ) (law : legal g) :
    mass ws (before ws.length g S)+charged ws g ≤ mass (pushCol ws g) S+fee g := by
  by_cases has:ws.length∈S
  · rw [before,ite_eq_left has,mass_at _ _ _ has]
    have h1:=mass_union ws (S.erase ws.length) (argsOf g).toFinset
    have h2:=local_inequality ws g law
    omega
  · rw [before,ite_eq_right has,mass_unchanged _ _ _ has]
    have le:=charged_le ws g
    omega

theorem contraction_count (gs : List Gate) (ws : List (Col T)) (S : Finset ℕ) (law : ∀g∈gs,legal g) :
    mass ws (backwards ws.length gs S)+pay gs ws ≤ mass (gs.foldl pushCol ws) S+(gs.map fee).sum := by
  induction gs generalizing ws with
  | nil => simp [backwards,pay]
  | cons g gs ih =>
    have len : (pushCol ws g).length=ws.length+1 := by simp [pushCol]
    have tail:=ih (pushCol ws g) (fun v hv => law v (by simp [hv]))
    rw [len] at tail
    have head:=mass_advance ws g (backwards (ws.length+1) gs S) (law g (by simp))
    simp only [backwards,pay,List.foldl_cons,List.map_cons,List.sum_cons]
    omega

theorem total_pay (gs : List Gate) (ws : List (Col T)) : pay gs ws≤(gs.map fee).sum := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [pay,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (charged_le _ _) (ih _)

def Supplied {Q : Type} (S : Bank Q) (w : Col Q) := Fixed w ∨ w∈S
theorem supply_mono {A B : Bank T} {w : Col T} (inc:A⊆B) (h:Supplied A w) : Supplied B w :=
  h.imp id (fun u => inc u)
theorem supplied_read (ws : List (Col T)) (S : Bank T) (inc : ∀w∈ws,Supplied S w) (i : ℕ) :
    Supplied S (readCol ws i) := by
  by_cases h:i < ws.length
  · rw [readCol,List.getD_eq_getElem _ _ h]
    exact inc _ (List.getElem_mem _)
  · rw [readCol,List.getD_eq_default _ _ (by omega)]
    exact .inl (fixed_const _)

theorem act_constant_left {Q : Type} (op : Bool) (f g : Col Q) (h:Fixed f) :
    Fixed (act op f g) ∨ act op f g=g := by
  obtain ⟨v,values⟩:=h
  cases op <;> cases v
  · exact .inl ⟨false,fun x => by simp [act,meet,values x]⟩
  · exact .inr (funext (fun x => by simp [act,meet,values x]))
  · exact .inr (funext (fun x => by simp [act,join,values x]))
  · exact .inl ⟨true,fun x => by simp [act,join,values x]⟩

theorem act_commutes {Q : Type} (op : Bool) (f g : Col Q) : act op f g=act op g f := by
  funext x
  cases op <;> simp [act,meet,join,Bool.and_comm,Bool.or_comm]

theorem simulate_pair {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (op : Bool) (x y : Col T)
    (hx : Supplied S x) (hy : Supplied S y) :
    ∃U : Bank T, Stage A (b+pairCharge x y) t U ∧ S⊆U ∧ Supplied U (act op x y) := by
  by_cases cx:Fixed x
  · rw [pairCharge,ite_eq_left (Or.inl cx)]
    refine ⟨S,st,fun _ h => h,?_⟩
    rcases act_constant_left op x y cx with fixed|eq
    · exact .inl fixed
    · rwa [eq]
  by_cases cy:Fixed y
  · rw [pairCharge,ite_eq_left (Or.inr cy)]
    refine ⟨S,st,fun _ h => h,?_⟩
    rw [act_commutes]
    rcases act_constant_left op y x cy with fixed|eq
    · exact .inl fixed
    · rwa [eq]
  · obtain ⟨U,ex,inc,hit⟩:=add_op st op x y (hx.resolve_left cx) (hy.resolve_left cy)
    exact ⟨U,by simpa [pairCharge,cx,cy] using ex,inc,.inr hit⟩

theorem simulate_inverse {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (x : Col T) (hx : Supplied S x) :
    ∃U : Bank T, Stage A b (t+1) U ∧ S⊆U ∧ Supplied U (inv x) := by
  rcases hx with h|h
  · exact ⟨S,widen st le_rfl (by omega),fun _ hx=>hx,.inl ((fixed_inv x).mpr h)⟩
  · obtain ⟨U,ex,inc,hit⟩:=add_inv st x h
    exact ⟨U,ex,inc,.inr hit⟩

theorem simulate_gate {A S : Bank T} {b t : ℕ} (st : Stage A b t S) (ws : List (Col T)) (g : Gate)
    (law : legal g) (supply : ∀w∈ws,Supplied S w) :
    ∃U : Bank T, Stage A (b+charged ws g) (t+cost g) U ∧ S⊆U ∧ Supplied U (evalGate ws g) := by
  have form:=gate_shapes g law
  obtain ⟨op,l⟩:=g
  obtain ⟨ops,_⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  change l=[] ∨ (∃i,l=[i]) ∨ ∃i j,l=[i,j] at form
  have old (i : ℕ) := supplied_read ws S supply i
  rcases ops with rfl|rfl|rfl <;> rcases form with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · exact ⟨S,st,fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_single _ _ _ (.inl rfl)]
    exact ⟨S,st,fun _ h=>h,old i⟩
  · rw [eval_pair_and]
    exact simulate_pair st false _ _ (old i) (old j)
  · exact ⟨S,st,fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_single _ _ _ (.inr rfl)]
    exact ⟨S,st,fun _ h=>h,old i⟩
  · rw [eval_pair_or]
    exact simulate_pair st true _ _ (old i) (old j)
  · exact ⟨S,widen st le_rfl (by change t≤t+1;omega),fun _ h=>h,.inl (fixed_const _)⟩
  · rw [eval_not]
    exact simulate_inverse st _ (old i)
  · rw [eval_not]
    exact simulate_inverse st _ (old i)

theorem simulate {A S : Bank T} (gs : List Gate) (ws : List (Col T)) {b t : ℕ} (st : Stage A b t S)
    (lg : ∀g∈gs,legal g) (sup : ∀w∈ws,Supplied S w) :
    ∃U : Bank T, Stage A (b+pay gs ws) (t+tally gs) U ∧
      ∀v∈gs.foldl pushCol ws,Supplied U v := by
  induction gs generalizing ws b t S with
  | nil => exact ⟨S,st,sup⟩
  | cons g gs ih =>
    obtain ⟨V,next,inc,out⟩:=simulate_gate st ws g (lg g (by simp)) sup
    have good : ∀w∈pushCol ws g,Supplied V w := by
      intro w hw
      rcases List.mem_append.mp hw with pre|last
      · exact supply_mono inc (sup w pre)
      · rwa [List.mem_singleton.mp last]
    obtain ⟨U,run,covers⟩:=ih (pushCol ws g) next (fun u hu => lg u (by simp [hu])) good
    refine ⟨U,?_,covers⟩
    simpa only [pay,tally,List.map_cons,List.sum_cons,Nat.add_assoc] using run

def Computes (ins : List (Col T)) (w : Col T) (C : Circuit) : Prop :=
  ∀s : T,C.eval (atRow ins s)=w s

theorem runs_as (ws : List (Col T)) (C : Circuit) (w : Col T) :
    Computes ws w C ↔ readCol (C.gates.foldl pushCol ws) C.output=w := by
  have get (x : T) : readCol (C.gates.foldl pushCol ws) C.output x=C.eval (atRow ws x) := by
    have rd:=(List.getD_map (C.gates.foldl pushCol ws) (fun _ => false) (n:=C.output) (fun v : Col T=>v x)).symm
    change readCol (C.gates.foldl pushCol ws) C.output x=(atRow (C.gates.foldl pushCol ws) x).getD C.output false at rd
    rw [run_semantics] at rd
    exact rd
  exact ⟨fun done => funext (fun x => (get x).trans (done x)),fun eq x=> (get x).symm.trans (congrFun eq x)⟩

theorem compiles_stage (ins : List (Col T)) {S : Bank T} {b k : ℕ} (st : Stage ins.toFinset b k S) (w : Col T) (hw:w∈S) :
    ∃C : Circuit,FanInTwo C ∧ binaryCount C≤b ∧ PEqualNP.NotBracket.notCount C≤k ∧ Computes ins w C := by
  obtain ⟨j,jk,trace,sz⟩:=st
  obtain ⟨gs,lg,_,tallyG,len,mem⟩:=compile trace
  obtain ⟨i,_,wire⟩:=index_witness (gs.foldl pushCol ins) (List.mem_toFinset.mp (mem ▸ hw))
  let C : Circuit:=⟨gs,i⟩
  have ft:=fee_tally C
  change binaryCount C+PEqualNP.NotBracket.notCount C=gs.length at ft
  have nc:tally gs=PEqualNP.NotBracket.notCount C:=tally_eq C
  refine ⟨C,?_,by omega,by omega,(runs_as _ _ _).mpr wire⟩
  intro g hg
  obtain ⟨ops,size⟩:=lg g hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,size⟩

theorem simulate_output (roots ws : List (Col T)) (C : Circuit) (goal : Col T) {S : Bank T} {b t : ℕ}
    (st : Stage roots.toFinset b t S) (fan : FanInTwo C) (e : Computes ws goal C) (nc : ¬Fixed goal)
    (raw : ∀x∈ws,Supplied S x) :
    ∃D : Circuit,FanInTwo D ∧ binaryCount D≤b+pay C.gates ws ∧
      PEqualNP.NotBracket.notCount D≤t+PEqualNP.NotBracket.notCount C ∧ Computes roots goal D := by
  have ok:∀g∈C.gates,legal g := by
    intro g hg
    obtain ⟨ops,ar⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,ar⟩
  obtain ⟨U,run,all⟩:=simulate C.gates ws st ok raw
  have out:=supplied_read _ U all C.output
  rw [(runs_as _ _ _).mp e] at out
  obtain ⟨D,lg,bb,nn,cc⟩:=compiles_stage roots run goal (out.resolve_left nc)
  exact ⟨D,lg,bb,(tally_eq C) ▸ nn,cc⟩

theorem contract_output (roots ws : List (Col T)) (C : Circuit) (goal : Col T)
    (fan : FanInTwo C) (e : Computes ws goal C) (nc : ¬Fixed goal)
    (pool : ∀x∈ws,Supplied roots.toFinset x) :
    ∃D : Circuit,FanInTwo D ∧ binaryCount D+mass ws (support ws.length C)≤binaryCount C ∧
      PEqualNP.NotBracket.notCount D≤PEqualNP.NotBracket.notCount C ∧ Computes roots goal D := by
  obtain ⟨D,lg,b,notB,cc⟩:=simulate_output roots ws C goal (initial_stage _) fan e nc pool
  have bounds:=contraction_count C.gates ws {C.output} (by
    intro g hg
    obtain ⟨ops,sz⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,sz⟩)
  rw [mass_single,(runs_as _ _ _).mp e] at bounds
  simp only [wt,ite_eq_right nc,Nat.zero_add] at bounds
  change mass ws (support ws.length C)+pay C.gates ws≤binaryCount C at bounds
  exact ⟨D,lg,by omega,by simpa using notB,cc⟩

end PEqualNP.Outside.V_meta_124103__k14_aux.Restriction

namespace PEqualNP.Outside.V_meta_124103__k14_aux
namespace Seed

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 120
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 60 := x.setWidth 60 &&& ~~~((x >>> 60).setWidth 60)
def cuts (ws : List W) : BitVec 60 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 60) ++ (-1 : BitVec 60)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (60 + i.val) = false

theorem ops_differs (i : Fin 60) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 60) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 60 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 60) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 60)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M60 : ℕ := 0xfffffffffffffff
def P60 : ℕ := 0x1000000000000000

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 60) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 60).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 120 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 120 = BitVec.allOnes 120 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 120 ||| x = BitVec.allOnes 120 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 120) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 120) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 120) : (0 : W)[k.val] = false := by
  change (0#120)[k.val] = false
  simp

theorem bit_ones (k : Fin 120) : (BitVec.allOnes 120)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 120)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 120) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 120 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 120) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

def inputs : List W := [0x88110000408125000000ffc0000ff, 0x4108002040816080007ff000007f00, 0x8000210481320403ff8000003f8000, 0x3676cedb3a44892c00000003c00000, 0x88110000408125c0780f003c18300, 0x1012024808408020780f003c060c03, 0x432c44a152816183800001c038001c, 0xa440a916a1360c0000700e000070e0]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 0, 3, 0, 1, 3, 0, 2, 3, 0, 1, 1, 3, 1, 2, 3, 0, 2, 2, 3, 1, 2, 3, 0, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 1, 3, 3, 2, 3, 3, 3, 0, 2, 3, 3, 0, 3, 3, 1, 3, 3, 3, 0, 1, 3, 3, 0, 3, 3, 1, 2]

def cellV : List ℕ := [1, 1, 2, 2, 2, 3, 3, 3, 0, 0, 1, 1, 3, 3, 3, 0, 0, 1, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1, 0, 2, 2, 0, 3, 3, 0, 2, 2, 1, 2, 3, 3, 0, 3, 3, 1, 2, 3, 2, 0, 1, 2, 3, 2, 3, 2, 3, 3, 1, 3, 2, 1, 2, 3, 1, 2, 3, 0, 3, 2, 3, 0, 1, 2, 2, 1, 2, 3, 0, 2, 2, 3, 0, 1, 3, 2, 3]

def uOf (k : Fin 120) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 120) : Fin 4 := Fin.ofNat 4 (cellV.getD k.val 0)

def graph (u : Fin 4) (v : Fin 4) : Bool := (6078 : ℕ).testBit (4 * u.val + v.val)

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 120,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 120, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 120,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (9 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    ((allKids 9 (inputs.map BitVec.toNat)).take 8).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 8).take 5).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 13).take 13).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 26).take 4).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 30).take 11).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 41).take 5).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 46).take 8).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 54).take 10).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    ((allKids 9 (inputs.map BitVec.toNat)).drop 64).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem kids_ok : (allKids 9 (inputs.map BitVec.toNat)).all (dead 9) = true :=
  all_first (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 8 part_0 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 8 5 13 rfl part_1 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 13 13 26 rfl part_2 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 26 4 30 rfl part_3 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 30 11 41 rfl part_4 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 41 5 46 rfl part_5 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 46 8 54 rfl part_6 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 54 10 64 rfl part_7 (part_8))))))))

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 10 :=
  no_rep 10 (refute 9 inputs (by decide) roots_ok kids_ok target rfl)

end Seed

theorem Seed : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 4 => (6078 : ℕ).testBit (4 * u.val + v.val)) 10 :=
  Seed.main
end PEqualNP.Outside.V_meta_124103__k14_aux

namespace PEqualNP.Outside.V_meta_124103__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Restriction
def graph (i j : Fin 6) := (688348853 : ℕ).testBit (6*i.val+j.val)
abbrev Cell := Fin 4 × Fin 4
def row (z : Cell) : Fin 6 := (![1,0,4,3] : Fin 4 → Fin 6) z.1
def col (z : Cell) : Fin 6 := (![0,5,3,4] : Fin 4 → Fin 6) z.2
def small (u : Fin 4) (v : Fin 4) := (6078 : ℕ).testBit (4*u.val+v.val)
def goal (p : Cell) := small p.1 p.2
def raw (i : ℕ) (z : Cell) := if i<6 then decide ((row z).val=i) else decide (6+(col z).val=i)
def root (i : ℕ) (z : Cell) := if i<4 then decide (z.1.val=i) else decide (4+z.2.val=i)
def physical : List (Cell → Bool) := (List.range 12).map raw
def roots : List (Cell → Bool) := (List.range 8).map root

theorem mustRead (C : Circuit) (mono : Monotone2 C) (rep : Represents graph C) (i : ℕ)
    (x y : Fin 6 × Fin 6) (yes : graph x.1 x.2=true) (no : graph y.1 y.2=false)
    (others : ∀ k : Fin 12, k.val≠i → ((oneEach x.1 x.2).getD k.val false=true →
      (oneEach y.1 y.2).getD k.val false=true)) : i∈support 12 C := by
  classical
  by_contra missing
  have lx : (oneEach x.1 x.2).length=12 := by simp [oneEach]
  have ly : (oneEach y.1 y.2).length=12 := by simp [oneEach]
  have h := eval_compare rises C 12 _ _ lx ly (fun g hg => preserves_rises g (by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (mono g hg).1)) (by
    intro k hk
    by_cases lt : k<12
    · exact others ⟨k,lt⟩ (fun e => missing (e ▸ hk))
    · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
      exact fun h => h)
  exact Bool.false_ne_true (((rep y.1 y.2).trans no).symm.trans (h ((rep x.1 x.2).trans yes)))

theorem withoutInverters (C : Circuit) (mono : Monotone2 C) : PEqualNP.NotBracket.notCount C=0 := by
  rw [←tally_eq]
  have pure (gs : List Gate) (law : ∀g∈gs, g.op=.and ∨ g.op=.or) : tally gs=0 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have tail := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
      change cost g + tally gs=0
      rcases law g List.mem_cons_self with e|e <;> simp [cost,e,tail]
  exact pure C.gates (fun g hg => by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (mono g hg).1)

theorem isMono (D : Circuit) (fan : FanInTwo D) (zero : PEqualNP.NotBracket.notCount D=0) : Monotone2 D := by
  intro gate hg
  obtain ⟨op,len⟩ := fan gate hg
  have zeroOf : ∀ (gs : List Gate), tally gs=0 → ∀ g∈gs, g.op≠GateOp.not := by
    intro gs
    induction gs with
    | nil => simp
    | cons a gs ih =>
      intro h g mem eq
      change cost a + tally gs=0 at h
      rcases List.mem_cons.mp mem with rfl|tail
      · simp [cost,eq] at h
      · exact ih (by omega) g tail eq
  have forbid : gate.op≠GateOp.not := by
    exact zeroOf D.gates ((tally_eq D).trans zero) gate hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
  exact ⟨op.elim Or.inl (fun v => Or.inr (v.resolve_right forbid)),len⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem floor (lower : ¬ RepSizeAtMost small 10) (C : Circuit) (mono : Monotone2 C)
    (rep : Represents graph C) : 14 ≤ C.size := by
  classical
  have fan : FanInTwo C := by
    intro h mem
    obtain ⟨op,len⟩ := mono h mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
    exact ⟨op.imp_right Or.inl,len⟩
  have values : ∀ p : Cell, graph (row p) (col p)=goal p := by decide +kernel
  have inputs : ∀ p : Cell, atRow physical p=oneEach (row p) (col p) := by decide +kernel
  have runs : Computes physical goal C := by intro p; rw [inputs,rep,values]
  have nc : ¬ Fixed goal := by
    rintro ⟨b,h⟩
    have diff : goal (0, 1)≠goal (0, 0) := by decide +kernel
    exact diff ((h (0, 1)).trans (h (0, 0)).symm)
  have coverage : ∀ i : Fin 12, (∀ p, raw i.val p=false) ∨ ∃ j : Fin 8, ∀ p, raw i.val p=root j.val p := by decide +kernel
  have available : ∀ x∈physical, Supplied roots.toFinset x := by
    intro signal hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    have range := List.mem_range.mp hi
    rcases coverage ⟨i,range⟩ with off|⟨j,equal⟩
    · exact Or.inl ⟨false,off⟩
    · apply Or.inr
      have eq : raw i=root j.val := funext equal
      rw [eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
  obtain ⟨D,dFan,binary,count,dOut⟩ := contract_output roots physical C goal fan runs nc available
  have wireLen : physical.length=12 := rfl
  rw [wireLen] at binary
  have noC := withoutInverters C mono
  have noD : PEqualNP.NotBracket.notCount D=0 := by omega
  have dMono := isMono D dFan noD
  have rootInput : ∀ p : Cell, atRow roots p=oneEach p.1 p.2 := by decide +kernel
  have dRep : Represents small D := fun a b => by simpa only [rootInput,goal] using dOut (a,b)
  have dLower : 11 ≤ D.size := by by_contra! low; exact lower ⟨D,dMono,by omega,dRep⟩
  have read2 := mustRead C mono rep 2 (2, 0) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have read7 := mustRead C mono rep 7 (1, 1) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have read8 := mustRead C mono rep 8 (0, 2) (0, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sub : ({2,7,8} : Finset ℕ) ⊆ constWires physical (support 12 C) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨read2,⟨false,by decide +kernel⟩⟩
    · exact Finset.mem_filter.mpr ⟨read7,⟨false,by decide +kernel⟩⟩
    · exact Finset.mem_filter.mpr ⟨read8,⟨false,by decide +kernel⟩⟩
  have loss : 3 ≤ mass physical (support 12 C) := Finset.card_le_card sub
  have cc := fee_tally C
  have dd := fee_tally D
  omega

def attaining : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [11, 22]⟩, ⟨.or, [15, 19]⟩, ⟨.and, [23, 24]⟩],25⟩
theorem upperMono : Monotone2 attaining := by simp [Monotone2,attaining]
theorem upperBack : NestedCover.ReadsBack 12 attaining := by
  have h : (List.range attaining.gates.length).all (fun j => (NestedCover.gateAt attaining j).inputs.all
    (fun i => decide (i<12+j)))=true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj)) i hi)
theorem upperRep : Represents graph attaining := by decide +kernel
theorem solution (lower : ¬ RepSizeAtMost small 10) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨attaining,upperMono,upperBack,by decide +kernel,upperRep⟩,?_⟩
  intro C mono _ rep
  exact floor lower C mono rep
end PEqualNP.Outside.V_meta_124103__k14_aux

open PEqualNP.Outside.V_meta_124103__k14_aux in
theorem PEqualNP.Outside.V_meta_124103__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := solution Seed