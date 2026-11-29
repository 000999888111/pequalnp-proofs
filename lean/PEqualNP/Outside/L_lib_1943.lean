import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1943_aux.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
def extend (f : List α → Gate → α) (w : List α) (g : Gate) := w++[f w g]
def run (f : List α → Gate → α) (w : List α) (gs : List Gate) := gs.foldl (extend f) w
theorem appendRun (f : List α → Gate → α) (w) (gs more : List Gate) : run f w (gs++more)=run f (run f w gs) more := by simp [run]
theorem runLength (f : List α → Gate → α) (w) (gs : List Gate) : (run f w gs).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => change (run f (extend f w g) gs).length=_;rw [ih];simp [extend];omega
theorem kept (f : List α → Gate → α) (w) (gs : List Gate) (d : α) {i} (h : i<w.length) :
    (run f w gs).getD i d=w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run f (extend f w g) gs).getD i d=_
    rw [ih (extend f w g) (by simp [extend];omega)];exact List.getD_append _ _ _ _ h
theorem atGate (f : List α → Gate → α) (w) (C : Circuit) (d : α) {j} (hj : j<C.size) :
    (run f w C.gates).getD (w.length+j) d=f (run f w (C.gates.take j)) (gateAt C j) := by
  have len : (C.gates.take j).length=j := by simp [List.length_take,show j≤C.gates.length from hj.le]
  have decomp : C.gates=(C.gates.take j++[gateAt C j])++C.gates.drop (j+1) := by
    change j<C.gates.length at hj
    have e : gateAt C j=C.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [e,←List.take_succ_eq_append_getElem (l:=C.gates) (i:=j) hj,List.take_append_drop]
  conv_lhs => rw [decomp,appendRun]
  rw [kept _ _ _ _ (by simp [runLength,len])]
  rw [appendRun];change ((run f w (C.gates.take j))++[_]).getD _ d=_
  have p : (run f w (C.gates.take j)).length=w.length+j := by rw [runLength,len]
  rw [←p,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self];rfl
theorem atParent (f : List α → Gate → α) (w) (C : Circuit) (d : α) {j i} (hj : j≤C.size) (lt : i<w.length+j) :
    (run f w (C.gates.take j)).getD i d=(run f w C.gates).getD i d := by
  conv_rhs => rw [←List.take_append_drop j C.gates,appendRun]
  symm;apply kept;rw [runLength,List.length_take,Nat.min_eq_left (show j≤C.gates.length from hj)];exact lt
def opEval (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def worth (C : Circuit) (x : List Bool) (i : Nat) := (C.wires x).getD i false
theorem worthInput (C : Circuit) (x : List Bool) {i} (h : i<x.length) : worth C x i=x.getD i false := kept opEval x C.gates false h
theorem worthGate (C : Circuit) (x : List Bool) (back : ReadsBack x.length C) {j} (hj : j<C.size)
    {a b} (parents : (gateAt C j).inputs=[a,b]) :
    worth C x (x.length+j)=(gateAt C j).op.eval [worth C x a,worth C x b] := by
  change (run opEval x C.gates).getD _ false=_
  rw [atGate _ _ _ _ hj];unfold opEval
  simp only [parents,List.map_cons,List.map_nil];rw [atParent _ _ _ _ hj.le (back j hj a (by simp [parents])),atParent _ _ _ _ hj.le (back j hj b (by simp [parents]))];rfl
theorem pairInputs {l : List Nat} (sz : l.length=2) : ∃a b,l=[a,b] := by
  cases l with
  | nil => simp at sz
  | cons a l => cases l with
    | nil => simp at sz
    | cons b l => cases l <;> simp_all
end PEqualNP.Outside.L_lib_1943_aux.Core

namespace PEqualNP.Outside.L_lib_1943_aux.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

def token (i j : Fin n) : Fin (2*n) := ⟨2*j.val+(if j=i then 1 else 0),by split <;> omega⟩
def hot (l : Fin t) := List.ofFn (fun x : Fin t => decide (x=l))
def actualBits (t : Nat) (C : Circuit) (w : Nat) := Finset.univ.filter (fun l : Fin t => worth C (hot l) w=true)
def binaryOR (C : Circuit) := ∀ g ∈ C.gates, g.op=GateOp.or ∧ g.inputs.length=2
def shallow (t : Nat) (C : Circuit) (m : Nat) := ∃ lv : Nat → Nat,
  (∀ w<t, lv w=0) ∧ ∀ j<C.size, lv (t+j) ≤ m ∧ ∀ w ∈ (gateAt C j).inputs, lv w<lv (t+j)
theorem bitsRaw {C : Circuit} (x : Fin t) : actualBits t C x.val={x} := by
  ext l
  have h:=worthInput C (hot l) (i:=x.val) (by simp [hot])
  change l ∈ Finset.univ.filter (fun y : Fin t => worth C (hot y) x.val=true) ↔ _
  rw [Finset.mem_filter,Finset.mem_singleton]
  change (_ ∧ worth C (hot l) x.val=true) ↔ _
  rw [h]
  simp [hot,List.getD_eq_getElem?_getD,eq_comm (a:=x) (b:=l)]


theorem bitsNode (C : Circuit) (back : ReadsBack t C) (ors : binaryOR C) (j) (hj : j<C.size) :
    ∃ a b, (gateAt C j).inputs=[a,b] ∧
      actualBits t C (t+j)=actualBits t C a ∪ actualBits t C b := by
  have mem : gateAt C j ∈ C.gates := by
    have h : j<C.gates.length := hj
    simp [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  obtain ⟨op,len⟩:=ors _ mem
  obtain ⟨a,b,parents⟩:=pairInputs len
  refine ⟨a,b,parents,?_⟩
  ext l
  have wt:=worthGate C (hot l) (show ReadsBack (hot l).length C by simpa [hot] using back) hj parents
  simp only [hot,List.length_ofFn] at wt
  have h : worth C (hot l) (t+j) = (worth C (hot l) a || worth C (hot l) b) := by
    simpa [hot,op,GateOp.eval] using wt
  simp [actualBits,h]

end PEqualNP.Outside.L_lib_1943_aux.Core

namespace PEqualNP.Outside.L_lib_1943_aux.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

inductive Tree (t : Nat) where
  | leaf (i : Fin t)
  | join (a b : Tree t)
  deriving DecidableEq
namespace Tree
def ht : Tree t → Nat
  | .leaf _ => 0
  | .join a b => max a.ht b.ht + 1
def bits : Tree t → Finset (Fin t)
  | .leaf i => {i}
  | .join a b => a.bits ∪ b.bits
def nodes : Tree t → Finset (Tree t)
  | .leaf _ => ∅
  | .join a b => insert (.join a b) (a.nodes ∪ b.nodes)
def Available (B : Finset (Tree t)) (x : Tree t) := match x with
  | .leaf _ => True
  | .join a b => Tree.join a b ∈ B

structure Good (B : Finset (Tree t)) : Prop where
  gates : ∀ x ∈ B, ∃ a b, x=Tree.join a b
  closed : ∀ a b, Tree.join a b ∈ B → Available B a ∧ Available B b

def push (C : Circuit) (a b : Nat) : Circuit := ⟨C.gates++[⟨.or,[a,b]⟩],0⟩
@[simp] theorem pushedSize (C : Circuit) (a b : Nat) : (push C a b).size=C.size+1 := by simp [push,Circuit.size]
theorem oldGate (C : Circuit) (a b j : Nat) (hj : j<C.size) :
    gateAt (push C a b) j=gateAt C j := by
  unfold gateAt push
  rw [List.getD_append _ _ _ _ hj]
theorem newGate (C : Circuit) (a b : Nat) : gateAt (push C a b) C.size=⟨.or,[a,b]⟩ := by
  unfold gateAt push Circuit.size
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self];rfl

def levels (t : Nat) (C : Circuit) (lv : Nat → Nat) := (∀ w<t, lv w=0) ∧
  ∀ j<C.size, ∀ w ∈ (gateAt C j).inputs, lv w<lv (t+j)

structure Built (t : Nat) (B : Finset (Tree t)) (m : Nat) where
  circ : Circuit
  lv : Nat → Nat
  size : circ.size=B.card
  back : ReadsBack t circ
  ors : binaryOR circ
  levelsOK : levels t circ lv
  bounded : ∀ j<circ.size, lv (t+j) ≤ m
  has : ∀ x, Available B x → ∃ w<t+circ.size, lv w=x.ht ∧ actualBits t circ w=x.bits

theorem oldBits (C : Circuit) (a b w : Nat) (hw : w<t+C.size) :
    actualBits t (push C a b) w=actualBits t C w := by
  ext l
  have eq : worth (push C a b) (hot l) w=worth C (hot l) w := by
    change (run opEval (hot l) (C.gates++[_])).getD w false=(run opEval (hot l) C.gates).getD w false
    rw [appendRun]
    apply kept
    simpa [runLength,hot,Circuit.size] using hw
  constructor <;> intro mem <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _,?_⟩
  · exact eq ▸ (Finset.mem_filter.mp mem).2
  · exact eq.symm ▸ (Finset.mem_filter.mp mem).2

noncomputable def addNode {B : Finset (Tree t)} (bld : Built t B m) {u v : Tree t}
    (fresh : Tree.join u v ∉ B) (au : Available B u) (av : Available B v)
    (bound : (Tree.join u v).ht ≤ m) : Built t (insert (Tree.join u v) B) m := by
  classical
  let C:=bld.circ
  let a:= (bld.has u au).choose
  let b:= (bld.has v av).choose
  have A:= (bld.has u au).choose_spec
  have Bp:= (bld.has v av).choose_spec
  change a<t+C.size ∧ bld.lv a=u.ht ∧ actualBits t C a=u.bits at A
  change b<t+C.size ∧ bld.lv b=v.ht ∧ actualBits t C b=v.bits at Bp
  let D:=push C a b
  let rank:=fun i => if i=t+C.size then (Tree.join u v).ht else bld.lv i
  have sz : D.size=C.size+1 := pushedSize ..
  have back : ReadsBack t D := by
    intro j hj w mem
    change j<D.size at hj;rw [sz] at hj
    by_cases old : j<C.size
    · rw [show gateAt D j=gateAt C j from oldGate _ _ _ _ old] at mem
      exact bld.back j old w mem
    · have ej : j=C.size := by omega
      subst j;rw [show gateAt D C.size=_ from newGate C a b] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with rfl|rfl <;> omega
  have ors : binaryOR D := by
    intro g hg
    change g ∈ C.gates++[_] at hg
    rcases List.mem_append.mp hg with h|h
    · exact bld.ors g h
    · obtain rfl:=List.mem_singleton.mp h;exact ⟨rfl,rfl⟩
  refine ⟨D,rank,?_,back,ors,⟨?_,?_⟩,?_,?_⟩
  · rw [sz,Finset.card_insert_of_notMem fresh];exact congrArg (·+1) bld.size
  · intro w hw;change (if _ then _ else _)=0;rw [if_neg (by omega)];exact bld.levelsOK.1 w hw
  · intro j hj w mw
    rw [sz] at hj
    by_cases old : j<C.size
    · have eq := oldGate C a b j old
      change w ∈ (gateAt (push C a b) j).inputs at mw;rw [eq] at mw
      have lt:=bld.back j old w mw
      simp only [rank,if_neg (show w≠t+C.size by omega),if_neg (show t+j≠t+C.size by omega)]
      exact bld.levelsOK.2 j old w mw
    · obtain rfl : j=C.size := by omega
      change w ∈ (gateAt (push C a b) C.size).inputs at mw;rw [newGate] at mw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mw
      have less : w<t+C.size := by rcases mw with rfl|rfl <;> omega
      simp only [rank,if_neg (show w≠t+C.size by omega),if_pos rfl,ht]
      rcases mw with rfl|rfl <;> omega
  · intro j hj;rw [sz] at hj
    by_cases old : j<C.size
    · simp only [rank,if_neg (show t+j≠t+C.size by omega)];exact bld.bounded j old
    · have ej : j=C.size := by omega
      simpa [rank,ej] using bound
  · intro x hx
    by_cases top : x=Tree.join u v
    · subst x
      have node:=bitsNode D back ors C.size (by omega)
      obtain ⟨l,r,par,eq⟩:=node
      change (gateAt (push C a b) C.size).inputs=[l,r] at par;rw [newGate] at par
      have vals : a=l ∧ b=r := by simpa using par
      obtain ⟨rfl,rfl⟩:=vals
      refine ⟨t+C.size,by omega,by simp [rank],?_⟩
      rw [eq,show actualBits t D a=actualBits t C a from oldBits C a b a A.1,
        show actualBits t D b=actualBits t C b from oldBits C a b b Bp.1,A.2.2,Bp.2.2];rfl
    · have was : Available B x := by cases x with
         | leaf => trivial
         | join u' v' => exact (Finset.mem_insert.mp hx).resolve_left top
      obtain ⟨w,hw,atlv,bits⟩:=bld.has x was
      change w<t+C.size at hw
      exact ⟨w,by omega,by simpa [rank,show w≠t+C.size by omega] using atlv,(oldBits C a b w hw).trans bits⟩
end Tree
end PEqualNP.Outside.L_lib_1943_aux.Core

namespace PEqualNP.Outside.L_lib_1943_aux.Core.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

noncomputable def emptyBuild (t m : Nat) : Built t ∅ m := by
  let C : Circuit := ⟨[],0⟩
  refine ⟨C,fun _ => 0,rfl,?_,?_,⟨by simp,?_⟩,?_,?_⟩
  · simp [ReadsBack,C]
  · simp [binaryOR,C]
  · simp [C,Circuit.size]
  · simp [C,Circuit.size]
  · intro x hx;cases x with
    | leaf i => exact ⟨i.val,by simpa [C,Circuit.size] using i.isLt,rfl,bitsRaw _⟩
    | join a b => exact (Finset.notMem_empty _ hx).elim

theorem availableErase {B : Finset (Tree t)} {x y : Tree t} (hx : Available B x) (ne : x≠y) :
    Available (B.erase y) x := by
  cases x with
  | leaf => trivial
  | join a b => exact Finset.mem_erase.mpr ⟨ne,hx⟩

theorem compileGood (B : Finset (Tree t)) (good : Good B) (bound : ∀ x ∈ B,x.ht ≤ m) : Nonempty (Built t B m) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases empty : B=∅
    · subst B;exact ⟨emptyBuild _ _⟩
    obtain ⟨root,member,largest⟩:=Finset.exists_max_image B ht (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨a,b,rfl⟩:=good.gates root member
    let top:=Tree.join a b
    have lessA : a.ht<top.ht := by simp [top,ht]
    have lessB : b.ht<top.ht := by simp [top,ht]
    have sub : B.erase top ⊂ B := Finset.erase_ssubset member
    have closed : Good (B.erase top) := by
      refine ⟨fun x hx => good.gates x (Finset.mem_of_mem_erase hx),?_⟩
      intro l r mem
      have orig:=Finset.mem_of_mem_erase mem
      have below:=largest _ orig
      change (max l.ht r.ht)+1 ≤ top.ht at below
      obtain ⟨hl,hr⟩:=good.closed l r orig
      exact ⟨availableErase hl (by intro eq; rw [eq] at below;omega),
        availableErase hr (by intro eq;rw [eq] at below;omega)⟩
    obtain ⟨built⟩:=ih _ sub closed (fun x hx => bound x (Finset.mem_of_mem_erase hx))
    obtain ⟨ha,hb⟩:=good.closed a b member
    have made:=addNode built (Finset.notMem_erase top B)
      (availableErase ha (by intro eq; rw [eq] at lessA;omega))
      (availableErase hb (by intro eq; rw [eq] at lessB;omega)) (bound _ member)
    rw [Finset.insert_erase member] at made
    exact ⟨made⟩

theorem availableOwn (x : Tree t) : Available x.nodes x := by
  cases x with
  | leaf => trivial
  | join a b => exact Finset.mem_insert_self ..
theorem availableMono {B D : Finset (Tree t)} (sub : B ⊆ D) {x : Tree t} (hx : Available B x) :
    Available D x := by cases x with | leaf => trivial | join _ _ => exact sub hx

theorem goodNodes (x : Tree t) : Good x.nodes ∧ ∀ y ∈ x.nodes, y.ht ≤ x.ht := by
  induction x with
  | leaf => simp [nodes,Good.mk,show Good (∅ : Finset (Tree t)) from ⟨by simp,by simp⟩]
  | join a b ia ib =>
    let D:=(Tree.join a b).nodes
    have la : a.nodes ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
    have lb : b.nodes ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
    constructor
    · constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|mem
        · exact ⟨_,_,rfl⟩
        · rcases Finset.mem_union.mp mem with h|h
          · exact ia.1.gates _ h
          · exact ib.1.gates _ h
      · intro u v h
        rcases Finset.mem_insert.mp h with eq|mem
        · cases eq;exact ⟨availableMono la (availableOwn _),availableMono lb (availableOwn _)⟩
        · rcases Finset.mem_union.mp mem with h|h
          · exact ⟨availableMono la (ia.1.closed _ _ h).1,availableMono la (ia.1.closed _ _ h).2⟩
          · exact ⟨availableMono lb (ib.1.closed _ _ h).1,availableMono lb (ib.1.closed _ _ h).2⟩
    · intro x hx;rcases Finset.mem_insert.mp hx with rfl|mem
      · rfl
      · rcases Finset.mem_union.mp mem with h|h
        · have :=ia.2 _ h;simp only [ht];omega
        · have :=ib.2 _ h;simp only [ht];omega

end PEqualNP.Outside.L_lib_1943_aux.Core.Tree

namespace PEqualNP.Outside.L_lib_1943_aux.Core.Tree
open scoped Classical
def fold (f : Nat → Tree t) : Nat → Nat → Tree t
  | 0,s => f s
  | d+1,s => .join (fold f d s) (fold f d (s+2^d))

theorem foldAgree (d s) {f g : Nat → Tree t} (h : ∀ j, s ≤ j → j<s+2^d → f j=g j) :
    fold f d s=fold g d s := by
  induction d generalizing s with
  | zero => exact h s le_rfl (by simp)
  | succ d ih =>
    rw [fold,fold];congr 1
    · exact ih s (fun j lo hi => h j lo (by rw [pow_succ];omega))
    · exact ih _ (fun j lo hi => h j (by omega) (by rw [pow_succ];omega))

theorem foldBits (f : Nat → Tree t) (d s) (l : Fin t) :
    l ∈ (fold f d s).bits ↔ ∃ j, s ≤ j ∧ j<s+2^d ∧ l ∈ (f j).bits := by
  induction d generalizing s with
  | zero =>
    simp only [fold,pow_zero]
    constructor
    · intro h;exact ⟨s,le_rfl,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩;have e : j=s := by omega
      simpa [e] using h
  | succ d ih =>
    simp only [fold,bits,Finset.mem_union,ih,pow_succ]
    constructor
    · rintro (⟨j,lo,hi,h⟩|⟨j,lo,hi,h⟩) <;> exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩;by_cases part : j<s+2^d
      · exact Or.inl ⟨j,lo,part,h⟩
      · exact Or.inr ⟨j,by omega,by omega,h⟩

theorem foldDepth (f : Nat → Tree t) (d s) (h : ∀ j, s ≤ j → j<s+2^d → (f j).ht ≤ p) :
    (fold f d s).ht ≤ p+d := by
  induction d generalizing s with
  | zero => exact h s le_rfl (by simp)
  | succ d ih =>
    have a:=ih s (fun j lo hi => h j lo (by rw [pow_succ];omega))
    have b:=ih (s+2^d) (fun j lo hi => h j (by omega) (by rw [pow_succ];omega))
    simp only [fold,ht];omega

end PEqualNP.Outside.L_lib_1943_aux.Core.Tree

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped BigOperators

abbrev Cube : Nat → Type
  | 0 => Unit
  | s+1 => Bool × Cube s
instance cubeFinite (s : Nat) : Fintype (Cube s) := by
  induction s with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ s ih => exact inferInstanceAs (Fintype (Bool × Cube s))
instance cubeEq (s : Nat) : DecidableEq (Cube s) := by
  induction s with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ s ih => exact inferInstanceAs (DecidableEq (Bool × Cube s))
def origin : (s : Nat) → Cube s
  | 0 => ()
  | s+1 => (false,origin s)

theorem cubeCard (s : Nat) : Fintype.card (Cube s)=2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change Fintype.card (Bool × Cube s)=2^(s+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,Nat.mul_comm]

def sign : (s : Nat) → Cube s → Cube s → Int
  | 0,_,_ => 1
  | s+1,(false,x),(_,y) => sign s x y
  | s+1,(true,x),(false,y) => -(sign s y x)
  | s+1,(true,x),(true,y) => sign s y x

theorem pm (s : Nat) (x y : Cube s) : sign s x y=1 ∨ sign s x y= -1 := by
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y
    cases a <;> cases b <;> dsimp [sign] <;> first | exact ih _ _ | have := ih y x;omega

theorem diagonal (s : Nat) (x : Cube s) : sign s x x=1 := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨a,x⟩:=x;cases a <;> exact ih x

theorem skew (s : Nat) (x y : Cube s) (ne : x≠y) : sign s x y = -(sign s y x) := by
  induction s with
  | zero => cases x;cases y;exact (ne rfl).elim
  | succ s ih =>
    obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y
    cases a <;> cases b <;> dsimp [sign] <;>
      first | exact ih _ _ (by rintro rfl;exact ne rfl) | exact ih _ _ (by rintro rfl;exact ne rfl) | omega

theorem normalized (s : Nat) (x : Cube s) : sign s (origin s) x=1 := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨a,x⟩:=x;exact ih x

theorem cubeSum (s : Nat) (f : Cube (s+1) → Int) :
    ∑ j, f j = (∑ j : Cube s, f (false,j))+(∑ j : Cube s, f (true,j)) := by
  let g : Bool × Cube s → Int := f
  change (∑ j : Bool × Cube s, g j)=(∑ j : Cube s, g (false,j))+(∑ j : Cube s, g (true,j))
  rw [Fintype.sum_prod_type,Fintype.sum_bool];ring

theorem pairEq (a b : Bool) (x y : Cube s) :
    ((a,x) : Cube (s+1))=(b,y) ↔ a=b ∧ x=y := by
  change (a,x)=(b,y) ↔ _
  simp only [Prod.mk.injEq]

theorem orthogonal (s : Nat) :
    (∀ x y : Cube s, ∑ j, sign s x j*sign s y j=if x=y then 2^s else 0) ∧
    (∀ x y : Cube s, ∑ j, sign s j x*sign s j y=if x=y then 2^s else 0) := by
  induction s with
  | zero =>
    constructor <;> intro x y <;> cases x <;> cases y <;> rfl
  | succ s ih =>
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩
      rw [cubeSum];cases a <;> cases b <;> by_cases eq : x=y <;>
        simp [pairEq,sign,ih.1,ih.2,pow_succ,eq] <;> try ring
    · rintro ⟨a,x⟩ ⟨b,y⟩
      rw [cubeSum];cases a <;> cases b <;> by_cases eq : x=y <;>
        simp [pairEq,sign,ih.1,ih.2,pow_succ,eq] <;> try ring
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped BigOperators

def positive (s : Nat) (x : Cube s) := Finset.univ.filter (fun j => sign s x j=1)
def common (s : Nat) (x y : Cube s) := Finset.univ.filter (fun j => sign s x j=1 ∧ sign s y j=1)

theorem balanced (s : Nat) (x : Cube s) (hx : x≠origin s) : ∑ j, sign s x j=0 := by
  simpa only [normalized,mul_one,if_neg hx] using (orthogonal s).1 x (origin s)

theorem positiveCard (s : Nat) (x : Cube s) (hx : x≠origin s) :
    2*(positive s x).card=2^s := by
  have term (j : Cube s) : 2*(if sign s x j=1 then (1:Int) else 0)=1+sign s x j := by
    rcases pm s x j with a|a <;> simp [a]
  have total : (2:Int)*(positive s x).card=2^s := by
    unfold positive
    rw [Finset.natCast_card_filter,Finset.mul_sum]
    simp_rw [term]
    rw [Finset.sum_add_distrib,balanced _ _ hx]
    simp [cubeCard]
  exact_mod_cast total

theorem commonCard (s : Nat) (x y : Cube s) (hx : x≠origin s) (hy : y≠origin s) (hd : x≠y) :
    4*(common s x y).card=2^s := by
  have term (j : Cube s) : 4*(if sign s x j=1 ∧ sign s y j=1 then (1:Int) else 0)=
      1+sign s x j+sign s y j+sign s x j*sign s y j := by
    rcases pm s x j with a|a <;> rcases pm s y j with b|b <;> simp [a,b]
  have total : (4:Int)*(common s x y).card=2^s := by
    unfold common
    rw [Finset.natCast_card_filter,Finset.mul_sum]
    simp_rw [term]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      balanced _ _ hx,balanced _ _ hy,(orthogonal s).1,if_neg hd]
    simp [cubeCard]
  exact_mod_cast total
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [DecidableEq α]

def row (D : Finset (α × α)) (a : α) := D.filter (fun e => e.1=a)
def col (D : Finset (α × α)) (b : α) := D.filter (fun e => e.2=b)
def conserved (D U : Finset (α × α)) :=
  (∀ a,(row D a).card=(row U a).card) ∧ (∀ b,(col D b).card=(col U b).card)

theorem rowWitness {D U : Finset (α × α)} (c : conserved D U) {a b} (h : (a,b) ∈ D) :
    ∃ j,(a,j) ∈ U := by
  have present : (a,b) ∈ row D a := Finset.mem_filter.mpr ⟨h,rfl⟩
  have pos : 0<(row U a).card := (c.1 a) ▸ Finset.card_pos.mpr ⟨_,present⟩
  obtain ⟨⟨i,j⟩,e⟩:=Finset.card_pos.mp pos
  obtain ⟨m,eq⟩:=Finset.mem_filter.mp e
  exact ⟨j,eq ▸ m⟩

theorem colWitness {D U : Finset (α × α)} (c : conserved D U) {a b} (h : (a,b) ∈ D) :
    ∃ i,(i,b) ∈ U := by
  have present : (a,b) ∈ col D b := Finset.mem_filter.mpr ⟨h,rfl⟩
  have pos : 0<(col U b).card := (c.2 b) ▸ Finset.card_pos.mpr ⟨_,present⟩
  obtain ⟨⟨i,j⟩,e⟩:=Finset.card_pos.mp pos
  obtain ⟨m,eq⟩:=Finset.mem_filter.mp e
  exact ⟨i,eq ▸ m⟩

theorem rectangle {D U : Finset (α × α)} (dc : D.card=2) (uc : U.card=2)
    (apart : Disjoint D U) (c : conserved D U) :
    ∃ a b j k, a≠b ∧ j≠k ∧ D={(a,j),(b,k)} ∧ U={(a,k),(b,j)} := by
  obtain ⟨⟨a,j⟩,⟨b,k⟩,_,eq⟩:=Finset.card_eq_two.mp dc
  subst D
  have base : (a,j) ∈ ({(a,j),(b,k)} : Finset (α × α)) := by simp
  have forbidden := Finset.disjoint_left.mp apart base
  have rev : conserved U {(a,j),(b,k)} := ⟨fun i => (c.1 i).symm,fun i => (c.2 i).symm⟩
  obtain ⟨l,al⟩:=rowWitness c base
  obtain ⟨r,rj⟩:=colWitness c base
  have lj : l≠j := by rintro rfl;exact forbidden al
  have ra : r≠a := by rintro rfl;exact forbidden rj
  obtain ⟨i,il⟩:=colWitness rev al
  obtain ⟨u,ru⟩:=rowWitness rev rj
  have lk : l=k := by simp [Prod.mk.injEq,lj] at il;exact il.2
  have rb : r=b := by simp [Prod.mk.injEq,ra] at ru;exact ru.1
  subst l;subst r
  refine ⟨a,b,j,k,Ne.symm ra,Ne.symm lj,rfl,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset al (Finset.singleton_subset_iff.mpr rj))
  simp [uc,Prod.mk.injEq,Ne.symm ra]
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Banks (α : Type) [DecidableEq α] := Bool → α → Finset α
def targets (B : Banks α) := ∀ i z, i≠z → ∃ j ∈ B false i, j ∈ B true z ∧ (j=i ↔ j≠z)
def allowed (d : Nat) (B : Banks α) := (∀ b i,i ∈ B b i ∧ (B b i).card≤d+1) ∧ targets B
def cells (B : Banks α) (side : Bool) : Finset (α×α) :=
  Finset.univ.filter (fun e => e.1≠e.2 ∧ if side then e.1 ∈ B true e.2 else e.2 ∈ B false e.1)
def offdiag (α : Type) [Fintype α] [DecidableEq α] : Finset (α×α) := Finset.univ.filter (fun e => e.1≠e.2)
def slice (side : Bool) (D : Finset (α×α)) (a : α) := if side then col D a else row D a

theorem fullCover {B : Banks α} (own : ∀ b i,i∈B b i) :
    targets B ↔ cells B false ∪ cells B true = offdiag α := by
  constructor
  · intro fit;ext ⟨a,b⟩
    simp only [cells,offdiag,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true,ite_false,ite_true]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro ne;obtain ⟨j,hj,hk,test⟩:=fit a b ne
      by_cases e : j=b
      · exact Or.inl ⟨ne,e ▸ hj⟩
      · exact Or.inr ⟨ne,test.mpr e ▸ hk⟩
  · intro cover a b ne
    have mem : (a,b) ∈ offdiag α := by simp [offdiag,ne]
    rw [←cover] at mem
    rcases Finset.mem_union.mp mem with l|r
    · have h : b∈B false a := by simpa [cells,ne] using l
      exact ⟨b,h,own true b,by simp [Ne.symm ne]⟩
    · have h : a∈B true b := by simpa [cells,ne] using r
      exact ⟨a,own false a,h,by simp [ne]⟩

theorem sliceCard (side : Bool) (D : Finset (α×α)) :
    ∑ a,(slice side D a).card=D.card := by
  cases side <;> symm <;> apply Finset.card_eq_sum_card_fiberwise <;> simp

theorem sliced (B : Banks α) (b : Bool) (a : α) :
    (slice b (cells B b) a).card=((B b a).erase a).card := by
  cases b
  · have e : slice false (cells B false) a=((B false a).erase a).image (fun j => (a,j)) := by
      ext ⟨i,j⟩;by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all [slice,row,cells,Finset.mem_image,eq_comm]
    rw [e,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
  · have e : slice true (cells B true) a=((B true a).erase a).image (fun j => (j,a)) := by
      ext ⟨i,j⟩;by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all [slice,col,cells,Finset.mem_image,eq_comm]
    rw [e,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]

theorem offCard : (offdiag α).card=Fintype.card α*(Fintype.card α-1) := by
  rw [←sliceCard false]
  have one (a : α) : (slice false (offdiag α) a).card=Fintype.card α-1 := by
    let B : Banks α := fun _ _ => Finset.univ
    have eq : offdiag α=cells B false := by ext ⟨i,j⟩;simp [offdiag,cells,B]
    rw [eq,sliced,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
  simp [one]

theorem saturation {B : Banks α} (dim : Fintype.card α=2*d+1) (valid : allowed d B) :
    Disjoint (cells B false) (cells B true) ∧ ∀ b a,(slice b (cells B b) a).card=d := by
  have bound b (a : α) : (slice b (cells B b) a).card≤d := by
    rw [sliced,Finset.card_erase_of_mem (valid.1 b a).1];have := (valid.1 b a).2;omega
  have all b : (cells B b).card≤Fintype.card α*d := by
    rw [←sliceCard b];simpa using Finset.sum_le_sum (s:=Finset.univ) (fun a _ => bound b a)
  have cover:=(fullCover (fun b i => (valid.1 b i).1)).mp valid.2
  have count:=Finset.card_union_add_card_inter (cells B false) (cells B true)
  rw [cover,offCard,show Fintype.card α-1=d+d by omega,Nat.mul_add] at count
  have l:=all false;have r:=all true
  constructor
  · apply Finset.disjoint_iff_inter_eq_empty.mpr;apply Finset.card_eq_zero.mp;omega
  · intro b a
    have eq : (cells B b).card=Fintype.card α*d := by cases b <;> omega
    apply (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun a _ => bound b a)).mp _ a (Finset.mem_univ _)
    simpa [sliceCard] using eq
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]
def readBank (E : Finset (α×α)) : Banks α := fun b i =>
  Finset.univ.filter (fun j => j=i ∨ if b then (j,i) ∉ E else (i,j) ∈ E)
def regular (d : Nat) (E : Finset (α×α)) := E⊆offdiag α ∧
  ∀ a,(row E a).card=d ∧ (col E a).card=d

theorem dualBank {B : Banks α} (dim : Fintype.card α=2*d+1) (ok : allowed d B) :
    cells B true=offdiag α\cells B false := by
  have sat:=(saturation dim ok).1
  have eq:=(fullCover fun b a => (ok.1 b a).1).mp ok.2
  ext x;rw [←eq];simp only [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun h => ⟨Or.inr h,fun hl => Finset.disjoint_left.mp sat hl h⟩,fun ⟨h,no⟩ => h.resolve_left no⟩

theorem recover {B : Banks α} (dim : Fintype.card α=2*d+1) (ok : allowed d B) :
    readBank (cells B false)=B := by
  funext b i;ext j
  by_cases e : j=i
  · subst j;simp [readBank,(ok.1 b i).1]
  cases b
  · simp [readBank,cells,e,Ne.symm e]
  · have h : (j,i)∈cells B true ↔ (j,i)∈offdiag α\cells B false := by rw [dualBank dim ok]
    simpa [readBank,cells,offdiag,e,Ne.symm e] using h.symm

theorem fromCells (E : Finset (α×α)) (sub : E ⊆ offdiag α) :
    cells (readBank E) false=E ∧ cells (readBank E) true=offdiag α\E := by
  constructor <;> ext ⟨i,j⟩
  · by_cases e:i=j
    · subst j;have no : (i,i) ∉ E := fun he => (Finset.mem_filter.mp (sub he)).2 rfl
      simp [cells,no]
    · simp [cells,readBank,e,Ne.symm e]
  · by_cases e:i=j <;> simp [cells,readBank,offdiag,e,Ne.symm]

theorem sliceDiff (a : α) (b : Bool) (D U : Finset (α×α)) :
    slice b (D\U) a=slice b D a\slice b U a := by
  ext e;cases b <;> simp [slice,row,col] <;> tauto

theorem colOff (a : α) : (col (offdiag α) a).card=Fintype.card α-1 := by
  let B : Banks α := fun _ _ => Finset.univ
  have eq : offdiag α=cells B true := by ext ⟨i,j⟩;simp [offdiag,cells,B]
  change (slice true (offdiag α) a).card=_
  rw [eq,sliced,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]

theorem colSplit (E : Finset (α×α)) (sub : E ⊆ offdiag α) (a : α) :
    (col (offdiag α\E) a).card+(col E a).card=Fintype.card α-1 := by
  change (slice true (offdiag α\E) a).card+(slice true E a).card=_
  rw [sliceDiff,Finset.card_sdiff_add_card_eq_card]
  · exact colOff a
  · exact Finset.filter_subset_filter _ sub

theorem extracted {B : Banks α} (dim : Fintype.card α=2*d+1) (ok : allowed d B) :
    regular d (cells B false) := by
  have sub : cells B false⊆offdiag α := fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
  have levels := (saturation dim ok).2
  refine ⟨sub,fun a => ⟨levels false a,?_⟩⟩
  have h:=levels true a
  change (col (cells B true) a).card=d at h
  rw [dualBank dim ok] at h
  have eq:=colSplit _ sub a
  omega

theorem realize {E : Finset (α×α)} (dim : Fintype.card α=2*d+1) (reg : regular d E) :
    allowed d (readBank E) := by
  have own (b) (i : α) : i∈readBank E b i := by simp [readBank]
  have pair:=fromCells E reg.1
  constructor
  · intro b i;refine ⟨own b i,?_⟩
    have eq:=sliced (readBank E) b i
    rw [Finset.card_erase_of_mem (own b i)] at eq
    cases b
    · rw [pair.1] at eq;change (row E i).card=_ at eq;have :=(reg.2 i).1;omega
    · rw [pair.2] at eq;change (col (offdiag α\E) i).card=_ at eq
      have :=colSplit _ reg.1 i;have :=(reg.2 i).2;omega
  · apply (fullCover own).mpr
    rw [pair.1,pair.2];ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases hx : x∈E
    · simp [hx,reg.1 hx]
    · simp [hx]
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def loss (A B : Banks α) := ∑ i,((A false i\B false i).card+(A true i\B true i).card)

theorem cutCard (A B : Banks α) (own : ∀ b i, i∈B b i) (b : Bool) (a : α) :
    (slice b (cells A b\cells B b) a).card=(A b a\B b a).card := by
  cases b
  · have e : slice false (cells A false\cells B false) a=(A false a\B false a).image (fun j => (a,j)) := by
      ext ⟨i,j⟩;by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all [slice,row,cells,Finset.mem_image,eq_comm,own]
    rw [e,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
  · have e : slice true (cells A true\cells B true) a=(A true a\B true a).image (fun j => (j,a)) := by
      ext ⟨i,j⟩;by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all [slice,col,cells,Finset.mem_image,eq_comm,own]
    rw [e,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]

theorem distance {A B : Banks α} (dim : Fintype.card α=2*d+1) (a : allowed d A) (b : allowed d B) :
    loss A B=(cells A false\cells B false).card+(cells B false\cells A false).card := by
  have own := fun s i => (b.1 s i).1
  simp only [loss,←cutCard A B own,Finset.sum_add_distrib,sliceCard]
  apply congrArg (_+·)
  rw [dualBank dim a,dualBank dim b]
  have sub:=(extracted dim b).1
  congr 1;ext x;simp only [Finset.mem_sdiff];by_cases hx : x∈cells B false <;> simp [hx] <;> tauto

theorem regularDiff {D U : Finset (α×α)} (r : regular d D) (u : regular d U) :
    conserved (D\U) (U\D) := by
  have eq (b) (i : α) : (slice b (D\U) i).card=(slice b (U\D) i).card := by
    rw [sliceDiff,sliceDiff,Finset.card_sdiff_eq_card_sdiff_iff]
    cases b
    · exact (r.2 i).1.trans (u.2 i).1.symm
    · exact (r.2 i).2.trans (u.2 i).2.symm
  exact ⟨eq false,eq true⟩

theorem changedFour {A B : Banks α} (dim : Fintype.card α=2*d+1) (a : allowed d A)
    (b : allowed d B) (four : loss A B=4) :
    ∃ i z j k, i≠z ∧ j≠k ∧ cells A false\cells B false={(i,j),(z,k)} ∧
      cells B false\cells A false={(i,k),(z,j)} := by
  let D:=cells A false\cells B false
  let U:=cells B false\cells A false
  have c : conserved D U := regularDiff (extracted dim a) (extracted dim b)
  have eq : D.card=U.card := by
    rw [←sliceCard false D,←sliceCard false U]
    exact Finset.sum_congr rfl (fun i _ => c.1 i)
  rw [distance dim a b] at four
  change D.card+U.card=4 at four
  apply rectangle (by omega : D.card=2) (by omega : U.card=2) _ c
  exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1

end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [Fintype α] [LinearOrder α]
abbrev Move (α : Type) := Σ _ : α×α, α×α
def winners (E : Finset (α×α)) (i z : α) := Finset.univ.filter (fun j => (i,j) ∈ E ∧ (z,j) ∉ E ∧ j≠z)
def ordered (α : Type) [Fintype α] [LinearOrder α] := (Finset.univ ×ˢ Finset.univ).filter (fun p : α×α => p.1<p.2)
def moves (E : Finset (α×α)) : Finset (Move α) := (ordered α).sigma
  (fun p => winners E p.1 p.2 ×ˢ winners E p.2 p.1)
def red (p : Move α) : Finset (α×α) := {(p.1.1,p.2.1),(p.1.2,p.2.2)}
def blue (p : Move α) : Finset (α×α) := {(p.1.1,p.2.2),(p.1.2,p.2.1)}
def swapped (E : Finset (α×α)) (p : Move α) := (E\red p) ∪ blue p

theorem options {E : Finset (α×α)} {i z j k : α} :
    (⟨(i,z),(j,k)⟩ : Move α)∈moves E ↔ i<z ∧ ((i,j)∈E ∧ (z,j)∉E ∧ j≠z) ∧ ((z,k)∈E ∧ (i,k)∉E ∧ k≠i) := by
  simp [moves,ordered,winners]

theorem moveCount {E : Finset (α×α)} (count : ∀ i z,i<z → (winners E i z).card*(winners E z i).card=c) :
    (moves E).card=(Fintype.card α).choose 2*c := by
  rw [moves,Finset.card_sigma]
  simp only [Finset.card_product]
  have reduced:=Finset.sum_congr (s₁:=ordered α) rfl (fun (p : α×α) hp => count p.1 p.2 (Finset.mem_filter.mp hp).2)
  have pairs : (ordered α).card=(Fintype.card α).choose 2 := Finset.card_product_filter_lt (s:=Finset.univ)
  rw [reduced];simp [pairs]

theorem facts {E : Finset (α×α)} {p : Move α} (hp : p∈moves E) :
    red p ⊆ E ∧ Disjoint (blue p) E ∧ blue p ⊆ offdiag α ∧ (red p).card=2 ∧ (blue p).card=2 := by
  obtain ⟨⟨i,z⟩,⟨j,k⟩⟩:=p
  obtain ⟨lt,a,b⟩:=options.mp hp
  have ne:=ne_of_lt lt
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Finset.insert_subset a.1 (Finset.singleton_subset_iff.mpr b.1)
  · simpa [blue,Finset.disjoint_left] using And.intro b.2.1 a.2.1
  · apply Finset.insert_subset _ (Finset.singleton_subset_iff.mpr _) <;> simp [offdiag,Ne.symm a.2.2,Ne.symm b.2.2]
  · simp [red,Prod.mk.injEq,ne]
  · simp [blue,Prod.mk.injEq,ne]

theorem swapDiff {E : Finset (α×α)} {p : Move α} (hp : p∈moves E) :
    E\swapped E p=red p ∧ swapped E p\E=blue p := by
  have f:=facts hp
  constructor <;> ext x <;> simp only [swapped,Finset.mem_union,Finset.mem_sdiff]
  all_goals
    have sub := @f.1 x
    have dis : x∈blue p → x∉E := fun h => Finset.disjoint_left.mp f.2.1 h
    tauto

theorem swapReg {E : Finset (α×α)} {p : Move α} (base : regular d E) (hp : p∈moves E) :
    regular d (swapped E p) := by
  have f:=facts hp
  refine ⟨Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset base.1) f.2.2.1,?_⟩
  have delta:=swapDiff hp
  have equal (b) (i : α) : (slice b (red p) i).card=(slice b (blue p) i).card := by
    obtain ⟨⟨a,z⟩,⟨j,k⟩⟩:=p
    obtain ⟨lt,l,r⟩:=options.mp hp
    have az:=lt.ne
    have jk : j≠k := by rintro rfl;exact r.2.1 l.1
    cases b
    · by_cases ia : a=i <;> by_cases iz : z=i <;>
        simp [slice,red,blue,row,Finset.filter_insert,Finset.filter_singleton,ia,iz,Prod.mk.injEq,az,jk,Ne.symm jk]
    · by_cases ij : j=i <;> by_cases ik : k=i <;>
        simp [slice,red,blue,col,Finset.filter_insert,Finset.filter_singleton,ij,ik,Prod.mk.injEq,az]
  have same (b) (i : α) : (slice b E i).card=(slice b (swapped E p) i).card := by
    apply Finset.card_sdiff_eq_card_sdiff_iff.mp
    rw [←sliceDiff,←sliceDiff,delta.1,delta.2];exact equal b i
  exact fun i => ⟨(same false i).symm.trans (base.2 i).1,(same true i).symm.trans (base.2 i).2⟩
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
variable {α : Type} [Fintype α] [LinearOrder α]

theorem uniqueMove {E : Finset (α×α)} {p q : Move α}
    (hp : p∈moves E) (hq : q∈moves E) (eq : swapped E p=swapped E q) : p=q := by
  have same : red p=red q := (swapDiff hp).1.symm.trans (eq ▸ (swapDiff hq).1)
  obtain ⟨⟨a,b⟩,⟨j,k⟩⟩:=p
  obtain ⟨⟨u,v⟩,⟨l,m⟩⟩:=q
  have ab:=(options.mp hp).1;have uv:=(options.mp hq).1
  have first : (a,j) ∈ red (⟨(u,v),(l,m)⟩ : Move α) := by rw [←same];simp [red]
  have second : (b,k) ∈ red (⟨(u,v),(l,m)⟩ : Move α) := by rw [←same];simp [red]
  simp only [red,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at first second
  rcases first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases second with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | rfl | order

theorem classifyNear {A B : Banks α} (dim : Fintype.card α=2*d+1) (a : allowed d A)
    (b : allowed d B) (four : loss A B=4) :
    ∃ p∈moves (cells A false), swapped (cells A false) p=cells B false := by
  obtain ⟨i,z,j,k,iz,jk,D,U⟩:=changedFour dim a b four
  have prepare (i z j k : α) (lt : i<z) (D : cells A false\cells B false={(i,j),(z,k)})
      (U : cells B false\cells A false={(i,k),(z,j)}) :
      ∃ p∈moves (cells A false),swapped (cells A false) p=cells B false := by
    let p : Move α := ⟨(i,z),(j,k)⟩
    have h₁ : (i,j)∈cells A false\cells B false := by rw [D];simp
    have h₂ : (z,k)∈cells A false\cells B false := by rw [D];simp
    have h₃ : (i,k)∈cells B false\cells A false := by rw [U];simp
    have h₄ : (z,j)∈cells B false\cells A false := by rw [U];simp
    have h₅ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h₃).1).2.1
    have h₆ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h₄).1).2.1
    refine ⟨p,options.mpr ⟨lt,⟨(Finset.mem_sdiff.mp h₁).1,(Finset.mem_sdiff.mp h₄).2,Ne.symm h₆⟩,
      (Finset.mem_sdiff.mp h₂).1,(Finset.mem_sdiff.mp h₃).2,Ne.symm h₅⟩,?_⟩
    change (cells A false\{(i,j),(z,k)}) ∪ {(i,k),(z,j)}=cells B false
    rw [←D,←U];ext x;simp only [Finset.mem_union,Finset.mem_sdiff];tauto
  rcases lt_or_gt_of_ne iz with left|right
  · exact prepare i z j k left D U
  · exact prepare z i k j right (D.trans (Finset.pair_comm ..)) (U.trans (Finset.pair_comm ..))

def family (E : Finset (α×α)) := (moves E).image (fun p => readBank (swapped E p))

theorem familySpec {E : Finset (α×α)} (dim : Fintype.card α=2*d+1) (base : regular d E) (B : Banks α) :
    B ∈ family E ↔ allowed d B ∧ loss (readBank E) B=4 := by
  have a:=realize dim base
  have e:=(fromCells E base.1).1
  constructor
  · rintro h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    have rb:=swapReg base hp
    have b:=realize dim rb
    refine ⟨b,?_⟩
    rw [distance dim a b,e,(fromCells _ rb.1).1,(swapDiff hp).1,(swapDiff hp).2,(facts hp).2.2.2.1,(facts hp).2.2.2.2]
  · rintro ⟨b,four⟩
    obtain ⟨p,hp,eq⟩:=classifyNear dim a b four
    rw [e] at hp eq
    exact Finset.mem_image.mpr ⟨p,hp,eq ▸ recover dim b⟩

theorem familyCount {E : Finset (α×α)} (base : regular d E)
    (count : ∀ i z,i<z → (winners E i z).card*(winners E z i).card=c) :
    (family E).card=(Fintype.card α).choose 2*c := by
  unfold family
  rw [Finset.card_image_of_injOn]
  · exact moveCount count
  · intro p hp q hq eq
    have e:=congrArg (fun B => cells B false) eq
    simp only [(fromCells _ (swapReg base hp).1).1,(fromCells _ (swapReg base hq).1).1] at e
    exact uniqueMove hp hq e
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
abbrev Vertex (s : Nat) := {x : Cube s // x≠origin s}
def maskBank (e : Fin n ≃ Vertex s) : Banks (Fin n) := fun _ i =>
  Finset.univ.filter (fun j => sign s (e i).val (e j).val=1)
def pull (e : Fin n ≃ Vertex s) (T : Finset (Cube s)) := Finset.univ.filter (fun j => (e j).val∈T)
theorem pullCard (e : Fin n ≃ Vertex s) (T : Finset (Cube s)) (no : origin s∉T) :
    (pull e T).card=T.card := by
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi;exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ h;exact e.injective (Subtype.ext h)
  · intro z hz;let k : Vertex s := ⟨z,fun eq => no (eq ▸ hz)⟩
    refine ⟨e.symm k,?_,?_⟩
    · simp [pull,k,hz]
    · simp [k]

theorem dark (e : Fin n ≃ Vertex s) (i : Fin n) : origin s∉positive s (e i).val := by
  have ne:=(e i).property
  have h:=skew s _ _ ne
  simp [positive,h,normalized]

theorem maskGood (e : Fin n ≃ Vertex (h+1)) (power : 2^h=d+1) :
    allowed d (maskBank e) := by
  constructor
  · intro b i
    refine ⟨by simp [maskBank,diagonal],?_⟩
    have eq : maskBank e b i=pull e (positive _ (e i).val) := by ext j;simp [maskBank,pull,positive]
    rw [eq,pullCard _ _ (dark e i)]
    have c:=positiveCard _ _ (e i).property
    rw [pow_succ,power] at c;omega
  · intro i z ne
    have v : (e i).val≠(e z).val := fun h => ne (e.injective (Subtype.ext h))
    have sk:=skew _ _ _ v
    rcases pm _ (e i).val (e z).val with plus|minus
    · exact ⟨z,by simp [maskBank,plus],by simp [maskBank,diagonal],by simp [Ne.symm ne]⟩
    · have rev : sign _ (e z).val (e i).val=1 := by omega
      exact ⟨i,by simp [maskBank,diagonal],by simp [maskBank,rev],by simp [ne]⟩

theorem choices (e : Fin n ≃ Vertex s) (i z : Fin n) :
    winners (cells (maskBank e) false) i z =
      pull e (((positive s (e i).val)\(positive s (e z).val)).erase (e i).val) := by
  ext j
  have inj (u v : Fin n) : (e u).val=(e v).val ↔ u=v := ⟨fun h => e.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  by_cases ji : j=i <;> by_cases jz : j=z <;> simp_all [winners,cells,maskBank,pull,positive,inj,diagonal,eq_comm] <;> tauto

theorem commonInter (s : Nat) (x y : Cube s) : positive s x ∩ positive s y=common s x y := by
  ext j;simp [positive,common]

theorem winnerSides (e : Fin n ≃ Vertex s) (size : 2^s=4*(t+1)) (i z : Fin n) (ne : i≠z)
    (plus : sign s (e i).val (e z).val=1) :
    (winners (cells (maskBank e) false) i z).card=t ∧ (winners (cells (maskBank e) false) z i).card=t+1 := by
  have v : (e i).val≠(e z).val := fun h => ne (e.injective (Subtype.ext h))
  have rev : sign s (e z).val (e i).val= -1 := by have := skew _ _ _ v;omega
  have counts (u w : Fin n) (uw : u≠w) :
      (positive s (e u).val\positive s (e w).val).card=t+1 := by
    have x:=positiveCard s _ (e u).property
    have y:=commonCard s _ _ (e u).property (e w).property (fun h => uw (e.injective (Subtype.ext h)))
    have y' := commonCard s _ _ (e w).property (e u).property (fun h => uw (e.injective (Subtype.ext h.symm)))
    rw [Finset.card_sdiff,commonInter];omega
  have clear (u w : Fin n) : origin s ∉ ((positive s (e u).val\positive s (e w).val).erase (e u).val) :=
    fun h => dark e u (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
  rw [choices,choices,pullCard _ _ (clear i z),pullCard _ _ (clear z i)]
  have hit : (e i).val ∈ positive s (e i).val\positive s (e z).val := by simp [positive,diagonal,rev]
  have miss : (e z).val ∉ positive s (e z).val\positive s (e i).val := by simp [positive,plus]
  rw [Finset.card_erase_of_mem hit,Finset.erase_eq_of_notMem miss,counts i z ne,counts z i (Ne.symm ne)]
  omega

theorem optionProduct (e : Fin n ≃ Vertex s) (sz : 2^s=4*(t+1)) (i z : Fin n) (lt : i<z) :
    (winners (cells (maskBank e) false) i z).card*(winners (cells (maskBank e) false) z i).card=t*(t+1) := by
  have v : (e i).val≠(e z).val := fun h => lt.ne (e.injective (Subtype.ext h))
  rcases pm _ (e i).val (e z).val with plus|minus
  · obtain ⟨a,b⟩:=winnerSides e sz i z lt.ne plus;rw [a,b]
  · have rev : sign s (e z).val (e i).val=1 := by have :=skew _ _ _ v;omega
    obtain ⟨a,b⟩:=winnerSides e sz z i lt.ne.symm rev;rw [a,b,Nat.mul_comm]
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open PEqualNP.Outside.L_lib_1943_aux.Core PEqualNP.Outside.L_lib_1943_aux.Core.Tree PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
def runs (A : Banks (Fin n)) (C : Circuit) := ReadsBack (2*n) C ∧ binaryOR C ∧
  ∀ b i, ∃ w<2*n+C.size,actualBits (2*n) C w=(A b i).image (token i)

theorem cook (A : Banks (Fin n)) (outs : Bool × Fin n → PEqualNP.Outside.L_lib_1943_aux.Core.Tree (2*n))
    (row : ∀ i,(outs i).bits=(A i.1 i.2).image (token i.2)) (depth : ∀ i,(outs i).ht ≤ h)
    (size : (Finset.univ.biUnion (fun i => (outs i).nodes)).card ≤ s) :
    ∃ C,runs A C ∧ shallow (2*n) C h ∧ C.size ≤ s := by
  classical
  let B:=Finset.univ.biUnion (fun i => (outs i).nodes)
  have sub i : (outs i).nodes ⊆ B := Finset.subset_biUnion_of_mem (fun i => (outs i).nodes) (Finset.mem_univ i)
  have good : Good B := by
    constructor
    · intro x hx;obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hx;exact (goodNodes _).1.gates _ h
    · intro l r h;obtain ⟨i,_,hh⟩:=Finset.mem_biUnion.mp h
      obtain ⟨hl,hr⟩:=(goodNodes _).1.closed _ _ hh
      exact ⟨availableMono (sub i) hl,availableMono (sub i) hr⟩
  obtain ⟨built⟩:=compileGood B good (by intro x hx;obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp hx;exact ((goodNodes _).2 _ m).trans (depth i))
  refine ⟨built.circ,⟨built.back,built.ors,?_⟩,⟨built.lv,built.levelsOK.1,fun j hj => ⟨built.bounded j hj,built.levelsOK.2 j hj⟩⟩,built.size ▸ size⟩
  intro b j;let i:=(b,j);obtain ⟨w,lim,_,val⟩:=built.has _ (availableMono (sub i) (availableOwn _))
  exact ⟨w,lim,val.trans (row i)⟩

theorem anyTree (T : Finset (Fin m)) (pos : T.Nonempty) (sz : T.card ≤ 2^h) :
    ∃ tree : Tree m,tree.bits=T ∧ tree.ht ≤ h := by
  classical
  let e:=Fintype.equivFinOfCardEq (α:=↥T) (n:=T.card) (Fintype.card_coe _)
  have nonzero:=Finset.card_pos.mpr pos
  let elem (j : Nat) : ↥T := e.symm ⟨j % T.card,Nat.mod_lt _ nonzero⟩
  let f (j : Nat) := Tree.leaf (elem j).val
  refine ⟨fold f h 0,?_,?_⟩
  · ext l;rw [foldBits]
    constructor
    · rintro ⟨j,_,_,hit⟩
      change l∈({(elem j).val} : Finset _) at hit
      exact Finset.mem_singleton.mp hit ▸ (elem j).property
    · intro hl;let x : ↥T:=⟨l,hl⟩
      let ix:=e x
      refine ⟨ix.val,Nat.zero_le _,by have :=ix.isLt;omega,?_⟩
      have eq : elem ix.val=x := by
        apply e.injective;change e (e.symm _) = e x;rw [Equiv.apply_symm_apply]
        exact Fin.ext (Nat.mod_eq_of_lt ix.isLt)
      simp [f,eq,Tree.bits,x]
  · simpa using foldDepth (p:=0) f h 0 (by intro j _ _;rfl)

theorem anyCircuit {B : Banks (Fin n)} (pow : d+1=2^h) (ok : allowed d B) :
    ∃ C,runs B C ∧ shallow (2*n) C h := by
  have existsTree (p : Bool × Fin n) := anyTree (h:=h) ((B p.1 p.2).image (token p.2))
    ((Finset.nonempty_iff_ne_empty.mpr (Finset.ne_empty_of_mem (ok.1 p.1 p.2).1)).image _)
    ((Finset.card_image_le).trans ((ok.1 p.1 p.2).2.trans pow.le))
  choose outs sem dep using existsTree
  obtain ⟨C,r,s,_⟩:=cook B outs sem dep le_rfl
  exact ⟨C,r,s⟩
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux

def snoc : (s : Nat) → Cube s → Bool → Cube (s+1)
  | 0,_,b => (b,())
  | s+1,(a,x),b => (a,snoc s x b)

theorem snocInject (s : Nat) (x y : Cube s) (u v : Bool) :
    snoc s x u=snoc s y v ↔ x=y ∧ u=v := by
  induction s with
  | zero => cases x;cases y;simp [snoc]
  | succ s ih => obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y;simp [snoc,ih,Prod.mk.injEq,and_assoc]

theorem unsnoc (s : Nat) (z : Cube (s+1)) : ∃ x b,z=snoc s x b := by
  induction s with
  | zero => obtain ⟨b,⟨⟩⟩:=z;exact ⟨(),b,rfl⟩
  | succ s ih =>
    obtain ⟨a,z⟩:=z;obtain ⟨x,b,rfl⟩:=ih z;exact ⟨(a,x),b,rfl⟩

theorem snocOrigin (s : Nat) : snoc s (origin s) false=origin (s+1) := by
  induction s with
  | zero => rfl
  | succ s ih => simp [snoc,origin,ih]

def parity : (s : Nat) → Cube s → Cube s → Bool
  | 0,_,_ => false
  | s+1,(a,x),(b,y) => (a && b) ^^ parity s x y

theorem paritySym (s : Nat) (x y : Cube s) : parity s x y=parity s y x := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y;rw [parity,parity,ih x y,Bool.and_comm]

theorem paritySnoc (s : Nat) (x y : Cube s) (u v : Bool) :
    parity (s+1) (snoc s x u) (snoc s y v)=(parity s x y ^^ (u && v)) := by
  induction s with
  | zero => cases u <;> cases v <;> rfl
  | succ s ih =>
    obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y
    change ((a && b) ^^ parity (s+1) (snoc s x u) (snoc s y v))=(((a && b) ^^ parity s x y) ^^ (u && v))
    rw [ih,Bool.xor_assoc]

theorem signSame (s : Nat) (x y : Cube s) (u : Bool) :
    sign (s+1) (snoc s x u) (snoc s y u)=sign s x y := by
  induction s with
  | zero => cases u <;> rfl
  | succ s ih => obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y;cases a <;> cases b <;> simp [snoc,sign,ih]

theorem signOther (s : Nat) (x y : Cube s) (u : Bool) :
    sign (s+1) (snoc s x u) (snoc s y (!u))=if parity s x y=u then 1 else -1 := by
  induction s generalizing u with
  | zero => cases u <;> rfl
  | succ s ih =>
    obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y
    have l:=ih x y false;have r:=ih x y true
    have l':=ih y x false;have r':=ih y x true
    simp only [Bool.not_true,Bool.not_false,←paritySym s x y] at l r l' r'
    cases a <;> cases b <;> cases u <;> cases e:parity s x y <;>
      simp only [snoc,sign,parity,Bool.not_true,Bool.not_false,l,r,l',r',e] <;> decide
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
abbrev Node (t : Nat) := PEqualNP.Outside.L_lib_1943_aux.Core.Tree t
def rank (s : Nat) (x : Cube s) := if x=origin s then s else s-1
def rawAt (f : Cube (s+1) → Fin t) (b : Bool) := fun y => f (snoc s y b)

def Pbits (f : Cube s → Fin t) (x : Cube s) (p : Bool) (l : Fin t) :=
  ∃ y, parity s x y=p ∧ f y=l
def Rbits (f g : Cube s → Fin t) (x : Cube s) (l : Fin t) :=
  ∃ y, sign s x y=1 ∧ (if y=x then g y else f y)=l

theorem parOrigin (s : Nat) (y : Cube s) : parity s (origin s) y=false := by
  induction s with
  | zero => rfl
  | succ s ih => obtain ⟨b,y⟩:=y;simp [origin,parity,ih]

theorem psplit (f : Cube (s+1) → Fin t) (x : Cube s) (u p : Bool) (l : Fin t) :
    Pbits f (snoc s x u) p l ↔
      Pbits (rawAt f false) x p l ∨ Pbits (rawAt f true) x (p ^^ u) l := by
  constructor
  · rintro ⟨z,test,val⟩;obtain ⟨y,b,rfl⟩:=unsnoc s z
    rw [paritySnoc] at test
    cases b
    · exact Or.inl ⟨y,by simpa using test,val⟩
    · refine Or.inr ⟨y,?_,val⟩
      cases e:parity s x y <;> cases u <;> cases p <;> simp_all
  · rintro (⟨y,test,val⟩|⟨y,test,val⟩)
    · exact ⟨snoc s y false,by rw [paritySnoc];simpa using test,val⟩
    · refine ⟨snoc s y true,?_,val⟩;rw [paritySnoc,test];cases p <;> cases u <;> rfl

theorem pwhole (f : Cube (s+1) → Fin t) (p : Bool) (l : Fin t) :
    Pbits f (snoc s (origin s) true) p l ↔ Pbits (rawAt f p) (origin s) false l := by
  rw [psplit];cases p <;> simp [Pbits,parOrigin]

theorem rsplit (f g : Cube (s+1) → Fin t) (x : Cube s) (u : Bool) (l : Fin t) :
    Rbits f g (snoc s x u) l ↔ Rbits (rawAt f u) (rawAt g u) x l ∨ Pbits (rawAt f (!u)) x u l := by
  have self (y : Cube s) : snoc s y u=snoc s x u ↔ y=x := (snocInject s y x u u).trans (by simp)
  have diff (y : Cube s) : snoc s y (!u)≠snoc s x u := by intro e;have b:=((snocInject s y x (!u) u).mp e).2;cases u <;> contradiction
  constructor
  · rintro ⟨z,h,v⟩;obtain ⟨y,b,rfl⟩:=unsnoc s z
    by_cases bu:b=u
    · subst b;rw [signSame] at h
      exact Or.inl ⟨y,h,by simpa only [self,rawAt] using v⟩
    · have eq : b= !u := by cases u <;> cases b <;> simp_all
      subst b;rw [signOther] at h
      exact Or.inr ⟨y,by split at h <;> first | assumption | omega,by simpa [diff,rawAt] using v⟩
  · rintro (⟨y,h,v⟩|⟨y,h,v⟩)
    · exact ⟨snoc s y u,(signSame s x y u).trans h,by simpa only [self,rawAt] using v⟩
    · exact ⟨snoc s y (!u),by simp [signOther,h],by simpa [diff,rawAt] using v⟩

theorem rwhole (f g : Cube (s+1) → Fin t) (l : Fin t) :
    Rbits f g (snoc s (origin s) true) l ↔ Rbits (rawAt f true) (rawAt g true) (origin s) l := by
  rw [rsplit];simp [Pbits,parOrigin]

theorem rankUp (s : Nat) (x : Cube s) (u : Bool) :
    rank (s+1) (snoc s x u)=if x=origin s ∧ u=false then s+1 else s := by
  have e : snoc s x u=origin (s+1) ↔ x=origin s ∧ u=false := by rw [←snocOrigin,snocInject]
  simp [rank,e]

theorem enoughRank (s : Nat) (x : Cube s) (ne : x≠origin s) : rank s x+1 ≤ s := by
  cases s with
  | zero => cases x;exact (ne rfl).elim
  | succ s => simp [rank,ne]
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical

noncomputable def glue (s : Nat) : Cube s × Bool ≃ Cube (s+1) :=
  Equiv.ofBijective (fun p => snoc s p.1 p.2) ⟨by
    rintro ⟨x,u⟩ ⟨y,v⟩ e;obtain ⟨rfl,rfl⟩:=(snocInject _ _ _ _ _).mp e;rfl,by
    intro z;obtain ⟨x,b,rfl⟩:=unsnoc s z;exact ⟨(x,b),rfl⟩⟩

structure Layer (f g : Cube s → Fin t) where
  p : Cube s → Bool → Node t
  r : Cube s → Node t
  pool : Finset (Node t)
  parMem : ∀ x b,x≠origin s ∨ b=false → ∀ l,l∈(p x b).bits ↔ Pbits f x b l
  rowMem : ∀ x l,l∈(r x).bits ↔ Rbits f g x l
  parHt : ∀ x b,(p x b).ht ≤ rank s x
  rowHt : ∀ x,(r x).ht ≤ rank s x
  parSub : ∀ x b,(p x b).nodes ⊆ pool
  rowSub : ∀ x,(r x).nodes ⊆ pool
  price : pool.card ≤ 3*s*2^s

noncomputable def parUp {f g : Cube (s+1) → Fin t} (K : (b : Bool) → Layer (rawAt f b) (rawAt g b)) (x : Cube s) (u p : Bool) : Node t :=
  if x=origin s ∧ u=true then (K p).p x false
  else .join ((K false).p x p) ((K true).p x (p ^^ u))
noncomputable def rowUp {f g : Cube (s+1) → Fin t} (K : (b : Bool) → Layer (rawAt f b) (rawAt g b)) (x : Cube s) (u : Bool) : Node t :=
  if x=origin s ∧ u=true then (K u).r x
  else .join ((K u).r x) ((K (!u)).p x u)

theorem parSem {f g : Cube (s+1) → Fin t} (K : (b : Bool) → Layer (rawAt f b) (rawAt g b))
    (x : Cube s) (u p : Bool) (valid : snoc s x u≠origin (s+1) ∨ p=false) (l) :
    l∈(parUp K x u p).bits ↔ Pbits f (snoc s x u) p l := by
  unfold parUp
  split
  · rename_i hit;obtain ⟨rfl,rfl⟩:=hit
    exact ((K p).parMem _ _ (Or.inr rfl) l).trans (pwhole _ _ _).symm
  · rename_i no
    have ok : x≠origin s ∨ p=false := by
      by_cases h:x=origin s
      · subst x;cases u <;> simp_all [snocOrigin]
      · exact Or.inl h
    have alt : x≠origin s ∨ (p ^^ u)=false := by
      rcases ok with h|h
      · exact Or.inl h
      · subst p;by_cases eq:x=origin s
        · subst x;cases u <;> simp_all
        · exact Or.inl eq
    rw [psplit];exact Finset.mem_union.trans (or_congr ((K false).parMem _ _ ok l) ((K true).parMem _ _ alt l))

theorem rowSem {f g : Cube (s+1) → Fin t} (K : (b : Bool) → Layer (rawAt f b) (rawAt g b))
    (x : Cube s) (u : Bool) (l) : l∈(rowUp K x u).bits ↔ Rbits f g (snoc s x u) l := by
  unfold rowUp
  split
  · rename_i hit;obtain ⟨rfl,rfl⟩:=hit
    exact ((K true).rowMem _ l).trans (rwhole _ _ _).symm
  · rename_i no
    have ok : x≠origin s ∨ u=false := by by_cases eq:x=origin s <;> cases u <;> simp_all
    rw [rsplit];exact Finset.mem_union.trans (or_congr ((K u).rowMem _ _) ((K (!u)).parMem _ _ ok _))

theorem liftHt {f g : Cube (s+1) → Fin t} (K : (b : Bool) → Layer (rawAt f b) (rawAt g b))
    (x : Cube s) (u p : Bool) :
    (parUp K x u p).ht ≤ rank (s+1) (snoc s x u) ∧ (rowUp K x u).ht ≤ rank (s+1) (snoc s x u) := by
  have a:=(K p).parHt x false;have b:=(K false).parHt x p;have c:=(K true).parHt x (p ^^ u)
  have z:=(K u).rowHt x;have v:=(K (!u)).parHt x u
  rw [rankUp]
  by_cases eq : x=origin s
  · cases u <;> simp [parUp,rowUp,rankUp,eq,rank,PEqualNP.Outside.L_lib_1943_aux.Core.Tree.ht] at * <;> omega
  · have h:=enoughRank s x eq
    simp [parUp,rowUp,rankUp,eq,PEqualNP.Outside.L_lib_1943_aux.Core.Tree.ht] <;> omega
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open scoped Classical
open PEqualNP.Outside.L_lib_1943_aux.Core.Tree

theorem joinStock {a b : Node t} {P : Finset (Node t)} (ha : a.nodes ⊆ P) (hb : b.nodes ⊆ P) :
    (join a b).nodes ⊆ insert (join a b) P := by
  intro z h;rcases Finset.mem_insert.mp h with eq|sub
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · exact Finset.mem_insert.mpr (Or.inr ((Finset.mem_union.mp sub).elim (fun h => ha h) (fun h => hb h)))

theorem nodeBank (s : Nat) (f g : Cube s → Fin t) : Nonempty (Layer f g) := by
  classical
  induction s with
  | zero =>
    refine ⟨⟨fun x _ => .leaf (f x),fun x => .leaf (g x),∅,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro x b ok l;cases x;rcases ok with h|rfl
      · exact (h rfl).elim
      · simp [Pbits,parity,bits,eq_comm];exact ⟨fun h => ⟨(),h⟩,fun ⟨y,h⟩ => by cases y;exact h⟩
    · intro x l;cases x;simp [Rbits,sign,bits,eq_comm];exact ⟨fun h => ⟨(),h⟩,fun ⟨y,h⟩ => by cases y;exact h⟩
    · intro x b;simp [ht]
    · intro x;simp [ht]
    · simp [nodes]
    · simp [nodes]
    · simp
  | succ s ih =>
    let K (b : Bool) := Classical.choice (ih (rawAt f b) (rawAt g b))
    let dec:= (glue s).symm
    let p (z : Cube (s+1)) := parUp K (dec z).1 (dec z).2
    let r (z : Cube (s+1)) := rowUp K (dec z).1 (dec z).2
    have src z : snoc s (dec z).1 (dec z).2=z := (glue s).apply_symm_apply z
    let old := (K false).pool ∪ (K true).pool
    let roots (z : Cube (s+1)) : Finset (Node t) := {r z,p z false,p z true}
    let new := Finset.univ.biUnion roots
    let pool:=old ∪ new
    have inside (b : Bool) : (K b).pool ⊆ old := by cases b <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
    have final (z : Cube (s+1)) (w : Node t) (mem : w∈roots z) (sub : w.nodes ⊆ insert w old) : w.nodes ⊆ pool := by
      apply sub.trans;apply Finset.insert_subset
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,mem⟩)
      · exact Finset.subset_union_left
    refine ⟨⟨p,r,pool,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro z b ok l;have a:=parSem K (dec z).1 (dec z).2 b (by rwa [src]) l
      rwa [src] at a
    · intro z l;have a:=rowSem K (dec z).1 (dec z).2 l; rwa [src] at a
    · intro z b;exact ((liftHt K (dec z).1 (dec z).2 b).1).trans (le_of_eq (congrArg (rank (s+1)) (src z)))
    · intro z;exact ((liftHt K (dec z).1 (dec z).2 false).2).trans (le_of_eq (congrArg (rank (s+1)) (src z)))
    · intro z b
      apply final z _ (by cases b <;> simp [roots])
      dsimp only [p,parUp];split
      · exact ((K b).parSub _ _).trans ((inside b).trans (Finset.subset_insert ..))
      · exact joinStock (((K false).parSub _ _).trans (inside false)) (((K true).parSub _ _).trans (inside true))
    · intro z
      apply final z _ (by simp [roots])
      dsimp only [r,rowUp];split
      · exact ((K _).rowSub _).trans ((inside _).trans (Finset.subset_insert ..))
      · exact joinStock (((K _).rowSub _).trans (inside _)) (((K _).parSub _ _).trans (inside _))
    · have oldBill:=Finset.card_union_le (K false).pool (K true).pool
      have newBill:=Finset.card_biUnion_le (s:=Finset.univ) (t:=roots)
      have per (x : Cube (s+1)) : (roots x).card≤3 := by
        have a:=Finset.card_insert_le (r x) ({p x false,p x true} : Finset (Node t))
        have b:=Finset.card_insert_le (p x false) ({p x true} : Finset (Node t))
        simp only [Finset.card_singleton] at b;dsimp [roots];omega
      have tot:=Finset.sum_le_sum (s:=Finset.univ) (fun x _ => per x)
      simp only [Finset.sum_const,Finset.card_univ,cubeCard,nsmul_eq_mul] at tot
      have bill:=Finset.card_union_le old new
      have a:=(K false).price;have b:=(K true).price
      change pool.card≤old.card+new.card at bill
      change old.card≤_ at oldBill
      change new.card≤_ at newBill
      change (∑ i,(roots i).card) ≤ Fintype.card (Cube (s+1))*3 at tot
      rw [cubeCard (s+1),pow_succ] at tot;rw [pow_succ];nlinarith
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open PEqualNP.Outside.L_lib_1943_aux.Core PEqualNP.CircuitLowerBounds
open scoped Classical

noncomputable def label (hn : 0<n) (e : Fin n ≃ Vertex s) (x : Cube s) : Fin n :=
  if ok : x≠origin s then e.symm ⟨x,ok⟩ else ⟨0,hn⟩
theorem labelSpec (hn : 0<n) (e : Fin n ≃ Vertex s) (i : Fin n) : label hn e (e i).val=i := by
  unfold label;rw [dif_pos (e i).property];exact e.symm_apply_apply i

def literal (i : Fin n) (b : Bool) : Fin (2*n) := ⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩

theorem bankRow (hn : 0<n) (e : Fin n ≃ Vertex s) (i : Fin n) (l : Fin (2*n)) :
    Rbits (fun x => literal (label hn e x) false) (fun x => literal (label hn e x) true) (e i).val l ↔
      l∈(maskBank e false i).image (token i) := by
  have lit (j : Fin n) :
      (if (e j).val=(e i).val then literal (label hn e (e j).val) true else literal (label hn e (e j).val) false)=token i j := by
    rw [labelSpec]
    have inj : (e j).val=(e i).val ↔ j=i := ⟨fun h => e.injective (Subtype.ext h),fun h => h ▸ rfl⟩
    by_cases h:j=i <;> simp [inj,h,literal,token]
  constructor
  · rintro ⟨y,yes,eq⟩
    have no : y≠origin s := by
      rintro rfl;exact dark e i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
    let v : Vertex s := ⟨y,no⟩
    let j:=e.symm v
    have val : (e j).val=y := congrArg Subtype.val (e.apply_symm_apply v)
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,val ▸ yes⟩,?_⟩
    exact (lit j).symm.trans (val ▸ eq)
  · intro m;obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp m
    exact ⟨(e j).val,(Finset.mem_filter.mp hj).2,(lit j).trans eq⟩

theorem smallCircuit (hn : 3≤n) (e : Fin n ≃ Vertex (h+1)) (dim : 2^(h+1)=n+1) :
    ∃ C,runs (maskBank e) C ∧ shallow (2*n) C h ∧ C.size ≤ 4*n*(h+1) := by
  classical
  have pos : 0<n := by omega
  let K:=Classical.choice (nodeBank (h+1) (fun x => literal (label pos e x) false) (fun x => literal (label pos e x) true))
  let out (p : Bool × Fin n) := K.r (e p.2).val
  apply cook (maskBank e) out
  · intro p;ext l;exact (K.rowMem _ l).trans (bankRow pos e p.2 l)
  · intro p;simpa [out,rank,(e p.2).property] using K.rowHt (e p.2).val
  · have sub : Finset.univ.biUnion (fun p => (out p).nodes) ⊆ K.pool := by
      intro x hx;obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp hx;exact K.rowSub _ hp
    have bill:=K.price
    rw [dim] at bill
    apply (Finset.card_le_card sub).trans (bill.trans _)
    have width : 3*(n+1)≤4*n := by omega
    calc
      3*(h+1)*(n+1)=3*(n+1)*(h+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ width
end PEqualNP.Outside.L_lib_1943_aux

namespace PEqualNP.Outside.L_lib_1943_aux
open PEqualNP.Outside.L_lib_1943_aux.Core PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
theorem runTest (A : Banks (Fin n)) (C : Circuit) :
    runs A C ↔ ReadsBack (2*n) C ∧ binaryOR C ∧ ∀ (b : Bool) (i : Fin n), ∃ w<2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h=l)))).getD w false =
        decide (∃ j ∈ A b i,l.val=2*j.val+(if j=i then 1 else 0)) := by
  have test (b : Bool) (i : Fin n) (l : Fin (2*n)) : l ∈ (A b i).image (token i) ↔ ∃ j ∈ A b i,l.val=2*j.val+(if j=i then 1 else 0) := by
    constructor
    · intro h;obtain ⟨j,hj,e⟩:=Finset.mem_image.mp h;exact ⟨j,hj,congrArg Fin.val e.symm⟩
    · rintro ⟨j,hj,e⟩;exact Finset.mem_image.mpr ⟨j,hj,Fin.ext e.symm⟩
  constructor
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun b i => ?_⟩
    obtain ⟨w,hw,out⟩:=all b i;refine ⟨w,hw,fun l => ?_⟩
    have spec : worth C (hot l) w=true ↔ l ∈ (A b i).image (token i) := by
      rw [←out];change _ ↔ l ∈ Finset.univ.filter (fun j : Fin (2*n) => worth C (hot j) w=true)
      rw [Finset.mem_filter];simp only [Finset.mem_univ,true_and]
    change worth C (hot l) w=_
    have ht:=spec.trans (test b i l)
    by_cases b : worth C (hot l) w=true
    · rw [b,decide_eq_true (ht.mp b)]
    · rw [Bool.eq_false_iff.mpr b,decide_eq_false (fun h => b (ht.mpr h))]
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun b i => ?_⟩
    obtain ⟨w,hw,out⟩:=all b i;refine ⟨w,hw,?_⟩;ext l
    change l ∈ Finset.univ.filter (fun j : Fin (2*n) => worth C (hot j) w=true) ↔ _
    rw [Finset.mem_filter,test];simp only [Finset.mem_univ,true_and]
    rw [show worth C (hot l) w=_ from out l,decide_eq_true_eq]

theorem vertexCard (s : Nat) : Fintype.card (Vertex s)=2^s-1 := by
  have h:=Fintype.card_subtype_compl (fun x : Cube s => x=origin s)
  rw [Fintype.card_subtype_eq,cubeCard] at h
  exact h
end PEqualNP.Outside.L_lib_1943_aux
open PEqualNP.Outside.L_lib_1943_aux in
theorem PEqualNP.Outside.L_lib_1943 : ∀ n : Nat, 1 ≤ n →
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
  ∀ h : Nat, 2 ≤ h →
    let d := 2^h-1
    let t := (d-1)/2
    n = 2*d+1 →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    ∃ M F C, valid M ∧ M false = M true ∧ near M F ∧
      F.card = (n.choose 2)*t*(t+1) ∧ makes M C ∧ shallow C h ∧ C.size ≤ 4*n*(h+1) := by
  intro n hn fits makes shallow h hh d t dim valid lost near
  have pow : d+1=2^h := by dsimp [d];have :=Nat.two_pow_pos h;omega
  have size : 2^(h+1)=n+1 := by rw [pow_succ,←pow,dim];omega
  have even : 2^h=4*2^(h-2) := by calc
    2^h=2^(2+(h-2)) := congrArg (fun k : Nat => 2^k) (by omega)
    _ = 4*2^(h-2) := by rw [pow_add];rfl
  have quarters : 2^(h+1)=4*(t+1) := by rw [pow_succ,even];dsimp [t,d];rw [even];have :=Nat.two_pow_pos (h-2);omega
  have card : Fintype.card (Vertex (h+1))=n := by rw [vertexCard,size];omega
  let e : Fin n ≃ Vertex (h+1) := (Fintype.equivFinOfCardEq card).symm
  let M:=maskBank e
  have a : allowed d M := maskGood e pow.symm
  have nval : Fintype.card (Fin n)=2*d+1 := by simpa using dim
  have reg:=extracted nval a
  let E:=cells M false
  have same : readBank E=M := recover nval a
  have criterion (B : Banks (Fin n)) : valid B ↔ allowed d B := by
    constructor
    · rintro ⟨bounds,cover,_⟩;exact ⟨bounds,cover⟩
    · intro ok;obtain ⟨C,computed,depth⟩:=anyCircuit pow ok
      exact ⟨ok.1,ok.2,C,(runTest B C).mp computed,depth⟩
  have count:=familyCount reg (optionProduct e quarters)
  have three : 3≤n := by have :=Nat.two_pow_pos (h-2);omega
  obtain ⟨C,computed,depth,sz⟩:=smallCircuit three e size
  refine ⟨M,family E,C,(criterion M).mpr a,rfl,?_,?_,(runTest M C).mp computed,depth,sz⟩
  · intro B
    have spec:=familySpec nval reg B
    change B∈family E ↔ _ at spec
    rw [same] at spec
    change B∈family E ↔ valid B ∧ loss M B=4
    rw [criterion];exact spec
  · simpa [E,Nat.mul_assoc] using count
