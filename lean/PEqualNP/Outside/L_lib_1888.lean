import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1888_aux.Core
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
end PEqualNP.Outside.L_lib_1888_aux.Core

namespace PEqualNP.Outside.L_lib_1888_aux.Core

structure Diagram (α : Type) [DecidableEq α] (raw total : Nat) where
  supp : Nat → Finset α
  level : Nat → Nat
  leaf : ∀ w < raw, (supp w).card ≤ 1
  node : ∀ w, raw ≤ w → w < total → ∃ a b, a<w ∧ b<w ∧ level a<level w ∧ level b<level w ∧
    supp w=supp a ∪ supp b

end PEqualNP.Outside.L_lib_1888_aux.Core

namespace PEqualNP.Outside.L_lib_1888_aux.Core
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

end PEqualNP.Outside.L_lib_1888_aux.Core

namespace PEqualNP.Outside.L_lib_1888_aux.Core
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
end PEqualNP.Outside.L_lib_1888_aux.Core

namespace PEqualNP.Outside.L_lib_1888_aux.Core.Tree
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

end PEqualNP.Outside.L_lib_1888_aux.Core.Tree

namespace PEqualNP.Outside.L_lib_1888_aux.Core.Tree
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

theorem joinCost (a b : Tree t) (P : Finset (Tree t)) :
    ((join a b).nodes\P).card  ≤  (a.nodes\P).card+(b.nodes\P).card+1 := by
  have sub : (join a b).nodes\P  ⊆  insert (.join a b) ((a.nodes\P) ∪ (b.nodes\P)) := by
    intro x hx;rcases Finset.mem_sdiff.mp hx with ⟨ma,mb⟩
    simp only [nodes,Finset.mem_insert,Finset.mem_union] at ma
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff];tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) 1))

theorem foldCost (f : Nat → Tree t) (P : Finset (Tree t)) (d s)
    (base : ∀ j, s ≤ j → j<s+2^d → (f j).nodes ⊆ P) :
    ((fold f d s).nodes\P).card < 2^d := by
  induction d generalizing s with
  | zero => have h:=base s le_rfl (by simp);simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr h]
  | succ d ih =>
    have a:=ih s (fun j lo hi => base j lo (by rw [pow_succ];omega))
    have b:=ih (s+2^d) (fun j lo hi => base j (by omega) (by rw [pow_succ];omega))
    have z:=joinCost (fold f d s) (fold f d (s+2^d)) P
    rw [fold,pow_succ];omega

theorem oneEdit (f g : Nat → Tree t) (P : Finset (Tree t)) (key d s : Nat)
    (same : ∀ j, s ≤ j → j<s+2^d → j≠key → f j=g j)
    (pure : (fold g d s).nodes ⊆ P) (leaf : (f key).nodes ⊆ P) :
    ((fold f d s).nodes\P).card  ≤  d := by
  induction d generalizing s with
  | zero =>
    have sub : (f s).nodes ⊆ P := by
      by_cases e : s=key
      · simpa [e] using leaf
      · rw [same s le_rfl (by simp) e];exact pure
    simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  | succ d ih =>
    let w:=2^d
    have pl : (fold g d s).nodes ⊆ P := Finset.subset_union_left.trans ((Finset.subset_insert ..).trans pure)
    have pr : (fold g d (s+w)).nodes ⊆ P := Finset.subset_union_right.trans ((Finset.subset_insert ..).trans pure)
    have sl : ∀ j, s ≤ j → j<s+w → j≠key → f j=g j := fun j lo hi => same j lo (by rw [pow_succ];dsimp [w] at hi;omega)
    have sr : ∀ j, s+w ≤ j → j<s+w+w → j≠key → f j=g j := fun j lo hi => same j (by omega) (by rw [pow_succ];dsimp [w] at hi;omega)
    have cost:=joinCost (fold f d s) (fold f d (s+w)) P
    change ((join _ _).nodes\P).card ≤ _ at cost ⊢
    by_cases left : key<s+w
    · have eq:=foldAgree d (s+w) (f:=f) (g:=g) (fun j lo hi => sr j lo hi (by omega))
      have small:=ih s sl pl
      have zr : ((fold f d (s+w)).nodes\P).card=0 := by rw [eq,Finset.sdiff_eq_empty_iff_subset.mpr pr,Finset.card_empty]
      exact cost.trans (by omega)
    · have eq:=foldAgree d s (f:=f) (g:=g) (fun j lo hi => sl j lo hi (by omega))
      have small:=ih (s+w) sr pr
      have zl : ((fold f d s).nodes\P).card=0 := by rw [eq,Finset.sdiff_eq_empty_iff_subset.mpr pl,Finset.card_empty]
      exact cost.trans (by omega)

end PEqualNP.Outside.L_lib_1888_aux.Core.Tree

namespace PEqualNP.Outside.L_lib_1888_aux.Core.Tree
open scoped Classical

theorem spliceCost (f g h : Nat → Tree t) (P : Finset (Tree t)) (key d s : Nat)
    (left : ∀ j, s ≤ j → j<s+2^d → j<key → h j=f j)
    (right : ∀ j, s ≤ j → j<s+2^d → key<j → h j=g j)
    (pf : (fold f d s).nodes ⊆ P) (pg : (fold g d s).nodes ⊆ P) (pk : (h key).nodes ⊆ P) :
    ((fold h d s).nodes\P).card ≤ d := by
  induction d generalizing s with
  | zero =>
    have sub : (h s).nodes ⊆ P := by
      rcases lt_trichotomy s key with l|e|r
      · rw [left s le_rfl (by simp) l];exact pf
      · simpa [e] using pk
      · rw [right s le_rfl (by simp) r];exact pg
    simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  | succ d ih =>
    let w:=2^d
    have lsub (v : Nat → Tree t) : (fold v d s).nodes ⊆ (fold v (d+1) s).nodes :=
      Finset.subset_union_left.trans (Finset.subset_insert ..)
    have rsub (v : Nat → Tree t) : (fold v d (s+w)).nodes ⊆ (fold v (d+1) s).nodes :=
      Finset.subset_union_right.trans (Finset.subset_insert ..)
    have within (j l : Nat) (which : l=s ∨ l=s+w) (lo : l ≤ j) (hi : j<l+w) :
        s ≤ j ∧ j<s+2^(d+1) := by rw [pow_succ];dsimp [w] at *;omega
    have half (l : Nat) (wh : l=s ∨ l=s+w) (af : (fold f d l).nodes ⊆ P) (ag : (fold g d l).nodes ⊆ P) :=
      ih l (fun j lo hi => left j (within j l wh lo hi).1 (within j l wh lo hi).2)
        (fun j lo hi => right j (within j l wh lo hi).1 (within j l wh lo hi).2) af ag
    have cost:=joinCost (fold h d s) (fold h d (s+w)) P
    by_cases first : key<s+w
    · have e:=foldAgree d (s+w) (f:=h) (g:=g) (fun j lo hi =>
        right j (within j _ (Or.inr rfl) lo hi).1 (within j _ (Or.inr rfl) lo hi).2 (by omega))
      have zero : ((fold h d (s+w)).nodes\P).card=0 := by
        rw [e,Finset.sdiff_eq_empty_iff_subset.mpr ((rsub g).trans pg),Finset.card_empty]
      have :=half s (Or.inl rfl) ((lsub f).trans pf) ((lsub g).trans pg)
      exact cost.trans (by omega)
    · have e:=foldAgree d s (f:=h) (g:=f) (fun j lo hi =>
        left j (within j _ (Or.inl rfl) lo hi).1 (within j _ (Or.inl rfl) lo hi).2 (by dsimp [w] at first;omega))
      have zero : ((fold h d s).nodes\P).card=0 := by
        rw [e,Finset.sdiff_eq_empty_iff_subset.mpr ((lsub f).trans pf),Finset.card_empty]
      have :=half (s+w) (Or.inr rfl) ((rsub f).trans pf) ((rsub g).trans pg)
      exact cost.trans (by omega)

end PEqualNP.Outside.L_lib_1888_aux.Core.Tree

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core
open scoped Classical

def bills {α : Type} [DecidableEq α] (N : Diagram α raw total) (row : Finset α) (bound : Nat) :=
  (Finset.range bound).filter (fun w => 2 ≤ (N.supp w).card ∧ N.supp w ⊆ row)

theorem forestCharge {α : Type} [DecidableEq α] (N : Diagram α raw total) (row : Finset α) (bound : Nat) :
    ∀ F : Finset Nat, (∀ w ∈ F, w<total ∧ N.supp w ⊆ row ∧ ((N.supp w).card ≤ 1 ∨ w<bound)) →
    (F.biUnion N.supp).card ≤ F.card+(bills N row bound).card := by
  induction bound with
  | zero =>
    intro F h
    have sum:=Finset.sum_le_sum (s:=F) (fun w hw => (h w hw).2.2.resolve_right (Nat.not_lt_zero _))
    have card:=Finset.card_biUnion_le (s:=F) (t:=N.supp)
    simpa [bills] using card.trans sum
  | succ k ih =>
    intro F h
    let cost:=bills N row k
    have mono : cost  ⊆  bills N row (k+1) := by
      intro v hv;rcases Finset.mem_filter.mp hv with ⟨hv,pr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have :=Finset.mem_range.mp hv;omega),pr⟩
    by_cases terminal : k ∉ F ∨ (N.supp k).card ≤ 1
    · have old (v) (hv : v ∈ F) : v<total ∧ N.supp v ⊆ row ∧ ((N.supp v).card ≤ 1 ∨ v<k) := by
        obtain ⟨a,b,c⟩:=h v hv;refine ⟨a,b,?_⟩
        by_cases vk : v=k
        · subst v;exact Or.inl (terminal.resolve_left (fun z => z hv))
        · omega
      exact (ih F old).trans (Nat.add_le_add_left (Finset.card_le_card mono) _)
    push_neg at terminal
    obtain ⟨hk,big⟩:=terminal
    obtain ⟨lim,inside,_⟩:=h k hk
    have gate : raw ≤ k := by by_contra! bad;have :=N.leaf k bad;omega
    obtain ⟨a,b,ak,bk,_,_,join⟩:=N.node k gate lim
    let rest:=F.erase k
    let newRoots:=insert a (insert b rest)
    have ok (v) (hv : v ∈ newRoots) : v<total ∧ N.supp v ⊆ row ∧ ((N.supp v).card ≤ 1 ∨ v<k) := by
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact ⟨by omega,(Finset.subset_union_left.trans (join ▸ inside)),Or.inr ak⟩
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact ⟨by omega,(Finset.subset_union_right.trans (join ▸ inside)),Or.inr bk⟩
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hv
      have :=h v mem;exact ⟨this.1,this.2.1,by omega⟩
    have keep : F.biUnion N.supp  ⊆  newRoots.biUnion N.supp := by
      intro x hx;obtain ⟨v,hv,inc⟩:=Finset.mem_biUnion.mp hx
      by_cases e : v=k
      · subst v;rw [join] at inc;rcases Finset.mem_union.mp inc with ha|hb
        · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self ..,ha⟩
        · exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hb⟩
      · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hv⟩)),inc⟩
    have pay : (bills N row (k+1)).card=(bills N row k).card+1 := by
      have pred : 2 ≤ (N.supp k).card ∧ N.supp k ⊆ row := ⟨by omega,inside⟩
      simp [bills,Finset.range_add_one,Finset.filter_insert,pred]
    have fs : rest.card+1=F.card := Finset.card_erase_add_one hk
    have step : newRoots.card ≤ F.card+1 := by
      have a1:=Finset.card_insert_le a (insert b rest);have b1:=Finset.card_insert_le b rest
      change (insert a (insert b rest)).card ≤ _;omega
    have charge:=(Finset.card_le_card keep).trans (ih newRoots ok)
    omega

theorem outputCharge {α : Type} [DecidableEq α] (N : Diagram α raw total) {w : Nat} (hw : w<total) :
    (N.supp w).card ≤ (bills N (N.supp w) total).card+1 := by
  have :=forestCharge N (N.supp w) total {w} (by intro v hv;obtain rfl:=Finset.mem_singleton.mp hv;exact ⟨hw,Finset.Subset.rfl,Or.inr hw⟩)
  simpa [Nat.add_comm] using this

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core
open scoped Classical
theorem allCharge {α I : Type} [DecidableEq α] [Fintype I] [DecidableEq I]
    (N : Diagram α raw total) (sz : raw ≤ total) (w : I → Nat) (valid : ∀ i,w i<total)
    (overlap : ∀ i j, i≠j → (N.supp (w i)∩N.supp (w j)).card ≤ 1) :
    ∑ i, ((N.supp (w i)).card-1)  ≤  total-raw := by
  let F:=fun i => bills N (N.supp (w i)) total
  have unit (i) : (N.supp (w i)).card-1  ≤  (F i).card := by
    have h:=outputCharge N (valid i);change _ ≤ (bills N (N.supp (w i)) total).card;omega
  have dis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro v a b
    obtain ⟨_,big,ai⟩:=Finset.mem_filter.mp a
    obtain ⟨_,_,aj⟩:=Finset.mem_filter.mp b
    have inside := Finset.card_le_card (Finset.subset_inter ai aj)
    have h := overlap i j ne;omega
  have sub : Finset.univ.biUnion F  ⊆  Finset.Ico raw total := by
    intro v hv;obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨bound,big,_⟩:=Finset.mem_filter.mp h
    refine Finset.mem_Ico.mpr ⟨?_,Finset.mem_range.mp bound⟩
    by_contra! hi;have := N.leaf v hi;omega
  have card:=Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Nat.card_Ico] at card
  exact (Finset.sum_le_sum (fun i _ => unit i)).trans card

def graphLine {q : Nat} [NeZero q] (line : ZMod q × ZMod q) : Finset (ZMod q × ZMod q) :=
  Finset.univ.image (fun x => (x,line.1*x+line.2))

theorem graphSize {q : Nat} [NeZero q] (line : ZMod q × ZMod q) :
    (graphLine line).card=q := by
  rw [graphLine,Finset.card_image_of_injective]
  · simp
  · intro x y h;exact congrArg Prod.fst h

theorem graphMember {q : Nat} [NeZero q] (line point : ZMod q × ZMod q) :
    point ∈ graphLine line ↔ point.2=line.1*point.1+line.2 := by
  constructor
  · intro h;obtain ⟨x,_,e⟩:=Finset.mem_image.mp h;cases e;rfl
  · intro h;exact Finset.mem_image.mpr ⟨point.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩

theorem graphOverlap {q : Nat} [Fact q.Prime] (a b : ZMod q × ZMod q) (ne : a≠b) :
    (graphLine a∩graphLine b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨ax,bx⟩:=Finset.mem_inter.mp hx;obtain ⟨ay,by'⟩:=Finset.mem_inter.mp hy
  rw [graphMember] at ax bx ay by'
  have equalProd : (a.1-b.1)*(x.1-y.1)=0 := by linear_combination -ax+bx+ay-by'
  rcases mul_eq_zero.mp equalProd with slope|coordinate
  · have he:=sub_eq_zero.mp slope
    rw [he] at ax
    exact (ne (Prod.ext he (by linear_combination -ax+bx))).elim
  · have he:=sub_eq_zero.mp coordinate
    exact Prod.ext he (by rw [ax,ay,he])

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
def representsBank (A : Fin n → Finset (Fin n)) (C : Circuit) := ReadsBack (2*n) C ∧ binaryOR C ∧
    ∀ i, ∃ w<2*n+C.size, actualBits (2*n) C w=(A i).image (token i)
theorem fromCircuit {p : Nat} (C : Circuit) (back : ReadsBack p C) (ors : binaryOR C) {α : Type}
    [DecidableEq α] [Fintype α] (enc : α → Fin p) (inj : Function.Injective enc) :
    ∃ N : Diagram α p (p+C.size), ∀ w, N.supp w=Finset.univ.filter (fun a => enc a ∈ actualBits p C w) := by
  let F:=fun w => Finset.univ.filter (fun a => enc a ∈ actualBits p C w)
  refine ⟨{supp:=F,level:=id,leaf:=?_,node:=?_},fun _ => rfl⟩
  · intro w hw
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have x:= (Finset.mem_filter.mp ha).2;have y:= (Finset.mem_filter.mp hb).2
    have eq:=bitsRaw (C:=C) (⟨w,hw⟩ : Fin p);dsimp only at eq
    rw [eq,Finset.mem_singleton] at x y;exact inj (x.trans y.symm)
  · intro w gate valid
    let j:=w-p
    have eq : p+j=w := by dsimp [j];omega
    have hj : j<C.size := by omega
    obtain ⟨a,b,pars,bits⟩:=bitsNode C back ors j hj
    have al:=back j hj a (by simp [pars]);have bl:=back j hj b (by simp [pars])
    refine ⟨a,b,by omega,by omega,by simpa using al.trans_eq eq,by simpa using bl.trans_eq eq,?_⟩
    ext t;simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,←eq,bits,Finset.mem_union]

theorem projectedLower {q n : Nat} [Fact q.Prime] {A : Fin n → Finset (Fin n)} {C : Circuit}
    (compiled : representsBank A C) (line : ZMod q × ZMod q → Fin n)
    (point : ZMod q × ZMod q → Fin (2*n)) (inj : Function.Injective point)
    (inc : ∀ u v, point v ∈ (A (line u)).image (token (line u)) ↔ v ∈ graphLine u) :
    q^2*(q-1) ≤ C.size := by
  obtain ⟨back,ors,root⟩:=compiled
  choose w lim out using root
  obtain ⟨N,proj⟩:=fromCircuit C back ors point inj
  have ids (u) : N.supp (w (line u))=graphLine u := by
    rw [proj,out];ext v;simp only [Finset.mem_filter,Finset.mem_univ,true_and,inc]
  have h:=allCharge N (Nat.le_add_right _ _) (fun u => w (line u)) (fun u => lim _) (by
    intro i j ne;rw [ids,ids];exact graphOverlap i j ne)
  simpa only [ids,graphSize,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_id,pow_two,Nat.add_sub_cancel_left] using h

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core
open scoped Classical

def flip (q Q u v : Nat) : Prop := u<Q^2 ∧ Q^2 ≤ v ∧ v<2*Q^2 ∧ u/Q<q ∧ u % Q<q ∧
  (v-Q^2)/Q<q ∧ (v-Q^2) % Q<q ∧ (v-Q^2) % Q=((u/Q)*((v-Q^2)/Q)+u % Q) % q

noncomputable def edge (q Q n x y : Nat) : Prop :=
  if x=n-1 then y % 2=0 else if y=n-1 then x % 2=1 else
  if x/2=y/2 then x % 2=0 ∧ y % 2=1 else
  if x/2<y/2 then ((x % 2=y % 2) ↔ ¬flip q Q (x/2) (y/2))
  else ¬((x % 2=y % 2) ↔ ¬flip q Q (y/2) (x/2))

noncomputable def masks (q Q n : Nat) (i : Fin n) :=
  Finset.univ.filter (fun j : Fin n => j=i ∨ edge q Q n i.val j.val)

theorem tournament {x y : Fin n} (ne : x≠y) : edge q Q n x y ∨ edge q Q n y x := by
  have v : x.val≠y.val := fun h => ne (Fin.ext h)
  by_cases last : x.val=n-1
  · have yl : y.val≠n-1 := by omega
    simp only [edge,if_pos last,if_neg yl];omega
  by_cases endY : y.val=n-1
  · simp only [edge,if_neg last,if_pos endY];omega
  simp only [edge,if_neg last,if_neg endY]
  by_cases e : x.val/2=y.val/2
  · rw [if_pos e,if_pos e.symm];omega
  rw [if_neg e,if_neg (Ne.symm e)]
  rcases lt_or_gt_of_ne e with l|r
  · rw [if_pos l,if_neg (by omega : ¬y.val/2<x.val/2)]
    by_cases h : x.val % 2=y.val % 2 <;> by_cases f : flip q Q (x.val/2) (y.val/2) <;> simp_all [eq_comm]
  · rw [if_neg (by omega : ¬x.val/2<y.val/2),if_pos r]
    by_cases h : x.val % 2=y.val % 2 <;> by_cases f : flip q Q (y.val/2) (x.val/2) <;> simp_all [eq_comm]

theorem fitsMasks (q Q n : Nat) : ∀ i z : Fin n,i≠z → ∃ j ∈ masks q Q n i,j ∈ masks q Q n z ∧ (j=i ↔ j≠z) := by
  intro i z ne
  rcases tournament (q:=q) (Q:=Q) ne with iz|zi
  · exact ⟨z,by simp [masks,iz],by simp [masks],by simp [Ne.symm ne]⟩
  · exact ⟨i,by simp [masks],by simp [masks,zi],by simp [ne]⟩

def pack {q : Nat} (Q : Nat) (u : ZMod q × ZMod q) := u.1.val*Q+u.2.val
theorem unpack {q Q : Nat} [NeZero q] (hq : q ≤ Q) (u : ZMod q × ZMod q) :
    pack Q u/Q=u.1.val ∧ pack Q u % Q=u.2.val ∧ pack Q u<Q^2 := by
  have a:=u.1.val_lt;have b:=u.2.val_lt;have p : 0<Q := by omega
  have div : pack Q u/Q=u.1.val := (chunkDiv _ _ _ p (by omega))
  have mod : pack Q u % Q=u.2.val := by simp [pack,Nat.add_mod,Nat.mod_eq_of_lt (show u.2.val<Q by omega)]
  have lim : u.1.val<Q := by omega
  exact ⟨div,mod,by rw [pow_two];exact (Nat.div_lt_iff_lt_mul p).mp (div ▸ lim)⟩
where
  chunkDiv (a b Q : Nat) (p : 0<Q) (sm : b<Q) : (a*Q+b)/Q=a := by
    rw [Nat.div_eq_iff p];omega

theorem packInj {q Q : Nat} [NeZero q] (hq : q ≤ Q) : Function.Injective (pack (q:=q) Q) := by
  intro x y e
  have a:=unpack hq x;have b:=unpack hq y;rw [e] at a
  exact Prod.ext (ZMod.val_injective q (a.1.symm.trans b.1)) (ZMod.val_injective q (a.2.1.symm.trans b.2.1))

theorem flipPack {q Q : Nat} [Fact q.Prime] (hq : q ≤ Q) (u v : ZMod q × ZMod q) :
    flip q Q (pack Q u) (Q^2+pack Q v) ↔ v ∈ graphLine u := by
  obtain ⟨ad,am,ar⟩:=unpack hq u
  obtain ⟨bd,bm,br⟩:=unpack hq v
  rw [graphMember]
  have value : (u.1*v.1+u.2).val=(u.1.val*v.1.val+u.2.val) % q := by
    rw [←ZMod.val_natCast];simp [ZMod.natCast_zmod_val]
  have iff : v.2.val=(u.1.val*v.1.val+u.2.val) % q ↔ v.2=u.1*v.1+u.2 := by
    rw [←value];exact (ZMod.val_injective q).eq_iff
  simp only [flip,Nat.add_sub_cancel_left,ad,am,bd,bm,iff,ar,u.1.val_lt,u.2.val_lt,v.1.val_lt,v.2.val_lt,true_and]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨by omega,by omega,h⟩

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.CircuitLowerBounds
open scoped Classical

def minus (j : Fin n) : Fin (2*n) := ⟨2*j.val,by omega⟩
theorem negSeen (i j : Fin n) (A : Finset (Fin n)) : minus j ∈ A.image (token i) ↔ j≠i ∧ j ∈ A := by
  constructor
  · intro h;obtain ⟨z,hz,e⟩:=Finset.mem_image.mp h
    have v:=congrArg Fin.val e
    change 2*z.val+(if z=i then 1 else 0)=2*j.val at v
    by_cases eq : z=i
    · rw [if_pos eq] at v;omega
    · rw [if_neg eq] at v;obtain rfl : z=j := Fin.ext (by omega)
      exact ⟨eq,hz⟩
  · rintro ⟨ne,h⟩;exact Finset.mem_image.mpr ⟨j,h,by simp [token,minus,ne]⟩

theorem incidenceLower {n q Q : Nat} [Fact q.Prime] (hq : q ≤ Q) (dim : n+1=8*Q^2) {C : Circuit}
    (hc : representsBank (masks q Q n) C) : q^2*(q-1) ≤ C.size := by
  have high (v : ZMod q × ZMod q) := (unpack hq v).2.2
  let L : ZMod q × ZMod q → Fin n := fun u => ⟨2*pack Q u,by have :=high u;omega⟩
  let V : ZMod q × ZMod q → Fin n := fun v => ⟨2*(Q^2+pack Q v)+1,by have :=high v;omega⟩
  apply projectedLower hc L (fun v => minus (V v))
  · intro a b eq
    have h:=congrArg Fin.val eq
    change 2*(2*(Q^2+pack Q a)+1)=2*(2*(Q^2+pack Q b)+1) at h
    exact packInj hq (by omega)
  · intro u v
    have l : (L u).val=2*pack Q u := rfl
    have r : (V v).val=2*(Q^2+pack Q v)+1 := rfl
    have a:=high u;have b:=high v
    have ne : V v≠L u := fun h => by have :=congrArg Fin.val h;omega
    rw [negSeen];simp only [ne,not_false_eq_true,true_and,masks,Finset.mem_filter,Finset.mem_univ,false_or]
    have ed : edge q Q n (L u).val (V v).val ↔ flip q Q (pack Q u) (Q^2+pack Q v) := by
      unfold edge
      rw [l,r]
      have e : 2*pack Q u/2=pack Q u := by omega
      have f : (2*(Q^2+pack Q v)+1)/2=Q^2+pack Q v := by omega
      have p : 2*pack Q u % 2=0 := by omega
      have k : (2*(Q^2+pack Q v)+1) % 2=1 := by omega
      simp only [if_neg (show 2*pack Q u≠n-1 by omega),if_neg (show 2*(Q^2+pack Q v)+1≠n-1 by omega),
        e,f,if_neg (show pack Q u≠Q^2+pack Q v by omega),if_pos (show pack Q u<Q^2+pack Q v by omega),p,k]
      tauto
    exact ⟨fun h => (ed.trans (flipPack hq u v)).mp h.2,fun h => ⟨ne,(ed.trans (flipPack hq u v)).mpr h⟩⟩
end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core
open scoped Classical
def index {n : Nat} (hn : 0<n) (v : Nat) : Fin n := ⟨min v (n-1),by omega⟩
theorem valIndex {n : Nat} (hn : 0<n) {j : Nat} (hj : j<n) : (index hn j).val=j := Nat.min_eq_left (by omega)
theorem indexSelf {n : Nat} (hn : 0<n) (i : Fin n) : index hn i.val=i := Fin.ext (valIndex hn i.isLt)
def color {n : Nat} (x : Fin n) := if x.val=n-1 then 1 else x.val % 2
def baseParity (x t : Nat) (b : Nat) := if t<x/2 then 1-b else b
noncomputable def flipped (q Q u t : Nat) := flip q Q (min u t) (max u t)
noncomputable def bval (q Q : Nat) (x : Fin n) (t : Nat) : Nat :=
  let b:=baseParity x.val t (color x)
  if flipped q Q (x.val/2) t then 1-b else b

def sideLit {n : Nat} (hn : 0<n) (b t : Nat) := minus (index hn (2*t+b))
def terminal {n : Nat} (hn : 0<n) (x : Fin n) :=
  if x.val=n-1 then token x x else if x.val % 2=0 then minus (index hn (x.val+1)) else minus (index hn (n-1))

noncomputable def leafLit {n : Nat} (hn : 0<n) (q Q G : Nat) (x : Fin n) (t : Nat) : Fin (2*n) :=
  if t=G then terminal hn x else if t=x.val/2 then token x x else sideLit hn (bval q Q x t) t

theorem evenOddEdge {q Q n G : Nat} (dim : n=2*G+1) (large : 2*Q^2 ≤ G) (x j : Fin n)
    (proper : j.val/2<G) (apart : j.val/2≠x.val/2) :
    edge q Q n x.val j.val ↔ j.val % 2=bval q Q x (j.val/2) := by
  have jlast : j.val≠n-1 := by omega
  unfold edge bval color baseParity flipped
  by_cases last : x.val=n-1
  · have xx : x.val/2=G := by omega
    have no : ¬flip q Q (j.val/2) G := by intro h;have :=h.2.2.1;omega
    simp [last,show (n-1)/2=G by omega,proper,Nat.min_eq_right proper.le,Nat.max_eq_left proper.le,no]
  · simp only [if_neg last,if_neg jlast,if_neg (Ne.symm apart)]
    by_cases lt : x.val/2<j.val/2
    · rw [if_pos lt,if_neg (by omega : ¬j.val/2<x.val/2)]
      simp only [Nat.min_eq_left lt.le,Nat.max_eq_right lt.le]
      by_cases b : flip q Q (x.val/2) (j.val/2) <;> simp [b] <;> omega
    · have lt' : j.val/2<x.val/2 := by omega
      rw [if_neg lt,if_pos lt'];simp only [Nat.min_eq_right lt'.le,Nat.max_eq_left lt'.le]
      by_cases b : flip q Q (j.val/2) (x.val/2) <;> simp [b] <;> omega

theorem bvalSmall (x : Fin n) (t : Nat) : bval q Q x t ≤ 1 := by
  simp only [bval];split
  · omega
  · unfold baseParity;split
    · omega
    · unfold color;split <;> omega

theorem layout {n q Q G : Nat} (hn : 0<n) (dim : n=2*G+1) (large : 2*Q^2 ≤ G) (x : Fin n) (l : Fin (2*n)) :
    (∃ t ≤ G, l=leafLit hn q Q G x t) ↔ l ∈ (masks q Q n x).image (token x) := by
  have self : token x x ∈ (masks q Q n x).image (token x) :=
    Finset.mem_image.mpr ⟨x,by simp [masks],rfl⟩
  constructor
  · rintro ⟨t,tg,rfl⟩
    by_cases last : t=G
    · rw [leafLit,if_pos last,terminal]
      split
      · exact self
      next nx =>
        split
        next even =>
          rw [negSeen];let j:=index hn (x.val+1)
          have v : j.val=x.val+1 := valIndex _ (by omega)
          change j≠x ∧ j ∈ masks q Q n x
          have diff : j≠x := by intro e;have :=congrArg Fin.val e;omega
          have jm : j.val≠n-1 := by omega
          have eq : x.val/2=j.val/2 := by omega
          exact ⟨diff,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (by simp [edge,nx,jm,eq,even];omega)⟩⟩
        next odd =>
          rw [negSeen]
          have v : (index hn (n-1)).val=n-1 := valIndex _ (by omega)
          exact ⟨fun eq => by have :=congrArg Fin.val eq;omega,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,Or.inr (by simp [edge,nx,v];omega)⟩⟩
    · rw [leafLit,if_neg last]
      split
      · exact self
      next away =>
        let b:=bval q Q x t
        have sb : b ≤ 1 := bvalSmall _ _
        let j:=index hn (2*t+b)
        have jv : j.val=2*t+b := valIndex _ (by omega)
        have grp : j.val/2=t := by omega
        have ne : j≠x := by intro eq;have :=congrArg Fin.val eq;omega
        apply (negSeen x j _).mpr
        refine ⟨ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ?_⟩⟩
        apply (evenOddEdge dim large x j (by omega) (by omega)).mpr
        rw [grp];change j.val % 2=b;omega
  · intro mem
    obtain ⟨j,inc,rfl⟩:=Finset.mem_image.mp mem
    by_cases eq : j=x
    · subst j
      refine ⟨x.val/2,by omega,?_⟩
      by_cases tail : x.val/2=G
      · have endx : x.val=n-1 := by omega
        simp [leafLit,tail,terminal,endx]
      · simp [leafLit,tail]
    obtain ⟨_,allow⟩:=Finset.mem_filter.mp inc
    have ed:=allow.resolve_left eq
    have xv : j.val≠x.val := fun h => eq (Fin.ext h)
    have negLit : token x j=minus j := by simp [token,minus,eq]
    rw [negLit]
    by_cases endj : j.val=n-1
    · have notx : x.val≠n-1 := by omega
      have odd : x.val % 2=1 := by simpa [edge,notx,endj] using ed
      exact ⟨G,le_rfl,by simp only [leafLit,if_pos rfl,terminal,if_neg notx,if_neg (show x.val % 2≠0 by omega)];rw [←endj,indexSelf];simp⟩
    have jg : j.val/2<G := by omega
    by_cases together : j.val/2=x.val/2
    · have notx : x.val≠n-1 := by omega
      have eo : x.val % 2=0 ∧ j.val % 2=1 := by simpa [edge,notx,endj,together] using ed
      have v : x.val+1=j.val := by omega
      exact ⟨G,le_rfl,by simp [leafLit,terminal,notx,eo.1,v,indexSelf]⟩
    · have bv:=(evenOddEdge dim large x j jg together).mp ed
      refine ⟨j.val/2,jg.le,?_⟩
      have val : 2*(j.val/2)+bval q Q x (j.val/2)=j.val := by omega
      simp [leafLit,jg.ne,together,sideLit,val,indexSelf]

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core
open scoped Classical
theorem flippedCases : flipped q Q u t ↔ flip q Q u t ∨ flip q Q t u := by
  unfold flipped
  rcases le_total u t with le|le
  · rw [Nat.min_eq_left le,Nat.max_eq_right le]
    have no : ¬flip q Q t u := fun h => by have a:=h.1;have b:=h.2.1;omega
    simp [no]
  · rw [Nat.min_eq_right le,Nat.max_eq_left le]
    have no : ¬flip q Q u t := fun h => by have a:=h.1;have b:=h.2.1;omega
    simp [no]

def slab (Q u : Nat) := if u<Q^2 then 1 else 0
theorem inSlab {q Q u t : Nat} (h : flipped q Q u t) :
    slab Q u * Q^2 ≤ t ∧ t<slab Q u * Q^2+Q^2 := by
  rcases flippedCases.mp h with e|e
  · simp [slab,e.1];have b:=e.2.2.1;exact ⟨e.2.1,by omega⟩
  · simp [slab,show ¬u<Q^2 from Nat.not_lt_of_ge e.2.1,e.1]

theorem divPack {Q j : Nat} (p : Nat) (hj : j<Q) :
    (p*Q+j)/Q=p ∧ (p*Q+j) % Q=j := by
  have pos : 0<Q := by omega
  refine ⟨(Nat.div_eq_iff pos).mpr ⟨by omega,by omega⟩,?_⟩
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj]

theorem oneFiber {q Q u p : Nat} (hp : p<Q) (a b : Nat) (ha : a<Q) (hb : b<Q)
    (fa : flipped q Q u (slab Q u*Q^2+p*Q+a)) (fb : flipped q Q u (slab Q u*Q^2+p*Q+b)) : a=b := by
  have ua:=divPack p ha;have ub:=divPack p hb
  by_cases line : u<Q^2
  · simp only [slab,if_pos line,one_mul,flippedCases] at fa fb
    have impossible (j : Nat) : ¬flip q Q (Q^2+p*Q+j) u := fun h => (Nat.not_lt_of_ge h.2.1) line
    have ff:= (fa.resolve_right (impossible a)).2.2.2.2.2.2.2
    have gg:= (fb.resolve_right (impossible b)).2.2.2.2.2.2.2
    rw [Nat.add_assoc,Nat.add_sub_cancel_left,ua.1,ua.2] at ff
    rw [Nat.add_assoc,Nat.add_sub_cancel_left,ub.1,ub.2] at gg;exact ff.trans gg.symm
  · simp only [slab,if_neg line,zero_mul,zero_add,flippedCases] at fa fb
    have impossible (j : Nat) : ¬flip q Q u j := fun h => line h.1
    have a':=fa.resolve_left (impossible _);have b':=fb.resolve_left (impossible _)
    have fa:=a'.2.2.2.2.2.2.2;have fb:=b'.2.2.2.2.2.2.2
    have av:=a'.2.2.2.2.1;have bv:=b'.2.2.2.2.1
    rw [ua.1,ua.2] at fa;rw [ub.1,ub.2] at fb
    rw [ua.2] at av;rw [ub.2] at bv
    have same : a ≡ b [MOD q] := Nat.ModEq.add_left_cancel' _ (fa.symm.trans fb)
    change a % q=b % q at same;simpa [Nat.mod_eq_of_lt av,Nat.mod_eq_of_lt bv] using same

def marked (q Q u : Nat) := ∃ z : Nat, (z=0 ∨ z=Q^2) ∧ z ≤ u ∧ (u-z)/Q<q ∧ (u-z) % Q<q ∧ u-z<Q^2

theorem markedOfFlip (h : flipped q Q u t) : marked q Q u := by
  rcases flippedCases.mp h with a|a
  · exact ⟨0,Or.inl rfl,Nat.zero_le _,by simpa using a.2.2.2.1,by simpa using a.2.2.2.2.1,by simpa using a.1⟩
  · exact ⟨Q^2,Or.inr rfl,a.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,by have :=a.2.2.1;omega⟩

theorem markedBound (n q Q : Nat) : (Finset.univ.filter (fun x : Fin n => marked q Q (x.val/2))).card  ≤  4*q^2 := by
  let code := fun v : (Fin 2 × Fin 2) × (Fin q × Fin q) =>
    2*(v.1.1.val*Q^2+v.2.1.val*Q+v.2.2.val)+v.1.2.val
  have enc : (Finset.univ.filter (fun x : Fin n => marked q Q (x.val/2))).image Fin.val  ⊆  Finset.univ.image code := by
    intro a ha;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨z,which,lo,ax,ay,_⟩:=(Finset.mem_filter.mp hx).2
    let u:=x.val/2
    let part : Fin 2 := if z=0 then 0 else 1
    have zp : part.val*Q^2=z := by
      rcases which with rfl|rfl
      · simp [part]
      · by_cases zero : Q=0 <;> simp [part,zero]
    refine Finset.mem_image.mpr ⟨((part,⟨x.val % 2,by omega⟩),(⟨(u-z)/Q,ax⟩,⟨(u-z) % Q,ay⟩)),Finset.mem_univ _,?_⟩
    change 2*(part.val*Q^2+(u-z)/Q*Q+(u-z) % Q)+x.val % 2=x.val
    rw [zp,Nat.add_assoc,Nat.div_add_mod'];dsimp [u];omega
  have s:=Finset.card_le_card enc
  rw [Finset.card_image_of_injective _ Fin.val_injective] at s
  apply s.trans
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod,pow_two]

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.Outside.L_lib_1888_aux.Core.Tree
open scoped Classical
abbrev ORTree := PEqualNP.Outside.L_lib_1888_aux.Core.Tree

theorem chargeSplit {α : Type} [DecidableEq α] (A P Z : Finset α) :
    (A\P).card  ≤  (A\(P∪Z)).card+(Z\P).card := by
  have sub : A\P  ⊆  (A\(P∪Z))∪(Z\P) := by intro x; simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)

theorem chargeSplitTwo {α : Type} [DecidableEq α] (A P Z V : Finset α) :
    (A\P).card  ≤  (A\(P∪Z∪V)).card+(Z\P).card+(V\P).card := by
  have sub : V\(P∪Z)  ⊆  V\P := by intro x;simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  have a:=chargeSplit A P Z;have b:=chargeSplit A (P∪Z) V;have c:=Finset.card_le_card sub;omega

theorem edited (f g : Nat → ORTree t) (P : Finset (ORTree t)) (key d s : Nat)
    (same : ∀ j,s ≤ j → j<s+2^d → j≠key → f j=g j) :
    ((fold f d s).nodes\P).card  ≤  d+((fold g d s).nodes\P).card+((f key).nodes\P).card := by
  let Z:=(fold g d s).nodes
  let V:=(f key).nodes
  have a:=oneEdit f g (P∪Z∪V) key d s same (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
  have b:=chargeSplitTwo (fold f d s).nodes P Z V
  change ((fold f d s).nodes\(P∪Z∪V)).card ≤ d at a
  dsimp only [Z,V] at a b;omega

theorem regroup (f : Nat → ORTree t) (a b s o : Nat) :
    fold f (a+b) (s+o*2^a) = fold (fun j => fold f a (s+j*2^a)) b o := by
  induction b generalizing o with
  | zero => rfl
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega,fold,fold,ih,
      show s+o*2^a+2^(a+b)=s+(o+2^b)*2^a by rw [pow_add];ring,ih]

theorem biPrice {ι α : Type} [DecidableEq ι] [DecidableEq α] (I : Finset ι) (F : ι → Finset α) (k : Nat)
    (h : ∀ i ∈ I, (F i).card ≤ k) : (I.biUnion F).card ≤ I.card*k := by
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum h

theorem combineBudget {α : Type} [DecidableEq α] (F : Fin n → Finset α) (P : Finset α)
    (M : Finset (Fin n)) (c s : Nat) (h : ∀ i,(F i\P).card ≤ c+if i ∈ M then s else 0) :
    (Finset.univ.biUnion F).card  ≤  P.card+n*c+M.card*s := by
  have sub : Finset.univ.biUnion F  ⊆  P∪Finset.univ.biUnion (fun i => F i\P) := by
    intro x hx;obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hx
    by_cases paid : x ∈ P
    · exact Finset.mem_union_left _ paid
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hi,paid⟩⟩)
  have cu:=(Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have add:=Finset.card_biUnion_le (s:=Finset.univ) (t:=fun i => F i\P)
  have sm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at sm
  simp at sm
  omega

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.Outside.L_lib_1888_aux.Core.Tree
open scoped Classical

def fixedLeaf {n : Nat} (hn : 0<n) (b j : Nat) := PEqualNP.Outside.L_lib_1888_aux.Core.Tree.leaf (sideLit hn b j)
theorem lightCost {n : Nat} (hn : 0<n) (b d s : Nat) : (fold (fixedLeaf hn b) d s).nodes.card<2^d := by
  simpa using foldCost (fixedLeaf hn b) ∅ d s (by intro _ _ _;exact Finset.empty_subset _)
def grid {n : Nat} (hn : 0<n) (Q d a b : Nat) := fold (fixedLeaf hn b) d (a*Q)
def variant {n : Nat} (hn : 0<n) (Q d a b c : Nat) :=
  fold (fun j => fixedLeaf hn (if j=a*Q+c then 1-b else b) j) d (a*Q)
structure Stock {n : Nat} (hn : 0<n) (Q d h : Nat) (P : Finset (ORTree (2*n))) : Prop where
  full : ∀ b<2,(fold (fixedLeaf hn b) h 0).nodes ⊆ P
  plain : ∀ a<2*Q,∀ b<2,(grid hn Q d a b).nodes ⊆ P
  changed : ∀ a<2*Q,∀ b<2,∀ c<Q,(variant hn Q d a b c).nodes ⊆ P

theorem buildStock {n : Nat} (hn : 0<n) (d h : Nat) :
    let Q:=2^d
    ∃ P, Stock hn Q d h P ∧ P.card ≤ 2*2^h+4*Q^2+4*Q^2*d := by
  let Q:=2^d
  let fulls := fun i : Fin 2 => (fold (fixedLeaf hn i.val) h 0).nodes
  let gs := fun j : Fin (2*Q) × Fin 2 => (grid hn Q d j.1.val j.2.val).nodes
  let F:=Finset.univ.biUnion fulls
  let H:=Finset.univ.biUnion gs
  let base:=F∪H
  have fsub (i : Fin 2) : fulls i ⊆ base := (Finset.subset_biUnion_of_mem fulls (Finset.mem_univ i)).trans Finset.subset_union_left
  have gsub (j : Fin (2*Q) × Fin 2) : gs j ⊆ base := (Finset.subset_biUnion_of_mem gs (Finset.mem_univ j)).trans Finset.subset_union_right
  have fc : F.card ≤ 2*2^h := by
    have k:=biPrice Finset.univ fulls (2^h) (fun i _ => (lightCost hn i.val h 0).le)
    simpa using k
  have gc : H.card ≤ 4*Q^2 := by
    have k:=biPrice Finset.univ gs Q (fun i _ => (lightCost hn i.2.val d (i.1.val*Q)).le)
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at k
    exact k.trans_eq (by ring)
  let V:=fun i : (Fin (2*Q) × Fin 2) × Fin Q => (variant hn Q d i.1.1.val i.1.2.val i.2.val).nodes
  let Z:=Finset.univ.biUnion (fun i => V i\base)
  have vc : Z.card ≤ 4*Q^2*d := by
    have each (i) : (V i\base).card ≤ d := by
      apply oneEdit _ (fixedLeaf hn i.1.2.val) _ (i.1.1.val*Q+i.2.val) d _
      · intro j _ _ ne;simp [ne]
      · exact gsub i.1
      · exact Finset.empty_subset _
    have k:=biPrice Finset.univ (fun i => V i\base) d (fun i _ => each i)
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at k
    exact k.trans_eq (by ring)
  refine ⟨base∪Z,⟨fun b hb => (fsub ⟨b,hb⟩).trans Finset.subset_union_left,
    fun a ha b hb => (gsub (⟨a,ha⟩,⟨b,hb⟩)).trans Finset.subset_union_left,?_⟩,?_⟩
  · intro a ha b hb c hc x hx
    let i : (Fin (2*Q) × Fin 2) × Fin Q := ((⟨a,ha⟩,⟨b,hb⟩),⟨c,hc⟩)
    by_cases paid : x ∈ base
    · exact Finset.mem_union_left _ paid
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hx,paid⟩⟩)
  · have a:=Finset.card_union_le F H;have b:=Finset.card_union_le base Z
    change base.card ≤ F.card+H.card at a
    change _ ≤ 2*2^h+4*Q^2+4*Q^2*d;omega

def bareLeaf {n : Nat} (hn : 0<n) (x : Fin n) (j : Nat) :=
  if j=x.val/2 then PEqualNP.Outside.L_lib_1888_aux.Core.Tree.leaf (token x x) else fixedLeaf hn (baseParity x.val j (color x)) j
def baseLeaf {n : Nat} (hn : 0<n) (G : Nat) (x : Fin n) (j : Nat) :=
  if j=G then PEqualNP.Outside.L_lib_1888_aux.Core.Tree.leaf (terminal hn x) else bareLeaf hn x j

theorem baseline {n Q d h : Nat} (hn : 0<n) (G : Nat) (x : Fin n) {P} (stock : Stock hn Q d h P) :
    ((fold (baseLeaf hn G x) h 0).nodes\P).card ≤ 2*h := by
  have b : color x ≤ 1 := by unfold color;split <;> omega
  have core := spliceCost (fixedLeaf hn (1-color x)) (fixedLeaf hn (color x)) (bareLeaf hn x) P (x.val/2) h 0
    (fun j _ _ hj => by simp [bareLeaf,baseParity,hj,hj.ne])
    (fun j _ _ hj => by simp [bareLeaf,baseParity,hj.not_gt,hj.ne'])
    (stock.full _ (by omega)) (stock.full _ (by omega)) (by simp [bareLeaf,nodes])
  have extra:=edited (baseLeaf hn G x) (bareLeaf hn x) P G h 0 (fun j _ _ ne => by simp [baseLeaf,ne])
  simp [baseLeaf,nodes] at extra
  omega
end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.Outside.L_lib_1888_aux.Core.Tree
open scoped Classical

noncomputable def rowLeaf {n : Nat} (hn : 0<n) (q Q G : Nat) (x : Fin n) (j : Nat) : ORTree (2*n) :=
  .leaf (leafLit hn q Q G x j)
theorem rowSame {n : Nat} (hn : 0<n) (q Q G : Nat) (x : Fin n) (j : Nat) (h : ¬flipped q Q (x.val/2) j) :
    rowLeaf hn q Q G x j=baseLeaf hn G x j := by
  simp only [rowLeaf,leafLit,baseLeaf,bareLeaf]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  simp [bval,h,fixedLeaf]

theorem bandPrepared {n q Q G d h : Nat} (hn : 0<n) (width : Q=2^d) (big : 2*Q^2 ≤ G)
    (x : Fin n) (p : Nat) (hp : p<Q) {P} (stock : Stock hn Q d h P) :
    (fold (rowLeaf hn q Q G x) d (slab Q (x.val/2)*Q^2+p*Q)).nodes ⊆ P := by
  let u:=x.val/2
  let a:=slab Q u * Q+p
  let base:=a*Q
  have align : slab Q u * Q^2+p*Q=base := by dsimp [base,a];ring
  change (fold _ d (slab Q u * Q^2+p*Q)).nodes ⊆ P
  rw [align]
  have aa : a<2*Q := by unfold a slab;split <;> omega
  let b:= if u<Q^2 then color x else 1-color x
  have cb : color x ≤ 1 := by unfold color;split <;> omega
  have bsmall : b<2 := by dsimp [b];split <;> omega
  let start:=slab Q u*Q^2
  have pq : p*Q+Q ≤ Q^2 := by
    have t:=Nat.mul_le_mul_right Q (show p+1 ≤ Q by omega)
    simpa [pow_two,Nat.add_mul] using t
  have keys (j : Nat) (lo : base ≤ j) (hi : j<base+Q) : j≠G ∧ j≠u ∧ baseParity x.val j (color x)=b := by
    by_cases line : u<Q^2
    · have shift : slab Q u=1 := if_pos line
      rw [shift,one_mul] at align
      have less : u<j := by omega
      exact ⟨by omega,by omega,by simp [baseParity,b,line,show ¬j<x.val/2 from Nat.not_lt_of_ge less.le]⟩
    · have shift : slab Q u=0 := if_neg line
      rw [shift,zero_mul,zero_add] at align
      have less : j<u := by omega
      exact ⟨by omega,by omega,by simp [baseParity,b,line,show j<x.val/2 from less]⟩
  have ev (j : Nat) (lo : base ≤ j) (hi : j<base+Q) :
      rowLeaf hn q Q G x j=fixedLeaf hn (if flipped q Q u j then 1-b else b) j := by
    obtain ⟨ng,nu,eq⟩:=keys j lo hi
    have ne : j≠x.val/2 := nu
    simp only [rowLeaf,leafLit,if_neg ng,if_neg ne,bval,eq,fixedLeaf];rfl
  by_cases changed : ∃ c<Q, flipped q Q u (base+c)
  · obtain ⟨c,hc,fl⟩:=changed
    have unique (j) (lo : base ≤ j) (hi : j<base+Q) : flipped q Q u j ↔ j=base+c := by
      constructor
      · intro fj
        have e : j=base+(j-base) := by omega
        have f1 : flipped q Q u (slab Q u*Q^2+p*Q+(j-base)) := by rw [align,←e];exact fj
        have f2 : flipped q Q u (slab Q u*Q^2+p*Q+c) := by rwa [align]
        have :=oneFiber hp (j-base) c (by omega) hc f1 f2;omega
      · rintro rfl;exact fl
    have eq : fold (rowLeaf hn q Q G x) d base=variant hn Q d a b c := by
      apply foldAgree
      intro j lo hi;rw [←width] at hi
      rw [ev j lo hi,unique j lo hi]; by_cases v : j=a*Q+c <;> simp [base,v]
    rw [eq];exact stock.changed _ aa _ bsmall _ hc
  · have eq : fold (rowLeaf hn q Q G x) d base=grid hn Q d a b := by
      apply foldAgree
      intro j lo hi;rw [←width] at hi
      have no : ¬flipped q Q u j := fun h => changed ⟨j-base,by omega,by simpa [Nat.add_sub_of_le lo] using h⟩
      rw [ev j lo hi,if_neg no]
    rw [eq];exact stock.plain _ aa _ bsmall

theorem slabBudget {n q Q G d h : Nat} (hn : 0<n) (width : Q=2^d) (big : 2*Q^2 ≤ G)
    (x : Fin n) {P} (stock : Stock hn Q d h P) :
    ((fold (rowLeaf hn q Q G x) (d+d) (slab Q (x.val/2)*Q^2)).nodes\P).card<Q := by
  let s:=slab Q (x.val/2)*Q^2
  have regrouped:=regroup (rowLeaf hn q Q G x) d d s 0
  simp only [Nat.zero_mul,Nat.add_zero] at regrouped
  change ((fold _ (d+d) s).nodes\P).card<Q
  rw [regrouped,width]
  apply foldCost
  intro j _ hi
  rw [←width]
  exact bandPrepared hn width big x j (by simpa [width] using hi) stock

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.Outside.L_lib_1888_aux.Core.Tree PEqualNP.CircuitLowerBounds

open scoped Classical

theorem rowBill {n q Q G d h : Nat} (hn : 0<n) (width : Q=2^d) (big : 2*Q^2 ≤ G) (dep : h=(d+d)+2)
    (x : Fin n) {P} (stock : Stock hn Q d h P) :
    ((fold (rowLeaf hn q Q G x) h 0).nodes\P).card  ≤  2*h+2+if marked q Q (x.val/2) then Q else 0 := by
  classical
  let f:=rowLeaf hn q Q G x
  let g:=baseLeaf hn G x
  have base:=baseline hn G x stock
  by_cases paid : marked q Q (x.val/2)
  · rw [if_pos paid]
    let u:=x.val/2;let a:=slab Q u
    let V:=fun (F : Nat → ORTree (2*n)) j => fold F (d+d) (j*Q^2)
    have pow : 2^(d+d)=Q^2 := by rw [pow_add,←width,pow_two]
    have eq (F : Nat → ORTree (2*n)) : fold F h 0=fold (V F) 2 0 := by
      simpa only [dep,Nat.zero_add,Nat.zero_mul,pow,V] using regroup F (d+d) 2 0 0
    have same (j : Nat) (ne : j≠a) : V f j=V g j := by
      apply foldAgree
      intro k lo hi
      apply rowSame
      intro fl
      have loc:=inSlab fl
      change a*Q^2 ≤ k ∧ k<a*Q^2+Q^2 at loc
      have pos : 0<Q^2 := by rw [width];positivity
      rw [pow] at hi
      have v1 : k/Q^2=j := (Nat.div_eq_iff pos).mpr ⟨lo,by omega⟩
      have v2 : k/Q^2=a := (Nat.div_eq_iff pos).mpr ⟨loc.1,by omega⟩
      exact ne (v1.symm.trans v2)
    have cost:=edited (V f) (V g) P a 2 0 (fun j _ _ ne => same j ne)
    rw [←eq f,←eq g] at cost
    have slabCost:=slabBudget (q:=q) hn width big x stock
    change ((V f a).nodes\P).card<Q at slabCost
    change ((fold f h 0).nodes\P).card ≤ _
    change ((fold g h 0).nodes\P).card ≤ 2*h at base
    omega
  · rw [if_neg paid]
    have eq : fold f h 0=fold g h 0 := foldAgree h 0 (fun j _ _ => rowSame _ _ _ _ _ _ (fun h => paid (markedOfFlip h)))
    change ((fold f h 0).nodes\P).card ≤ _;rw [eq];exact base.trans (by omega)

theorem compileMasks (A : Fin n → Finset (Fin n)) (outs : Fin n → ORTree (2*n))
    (row : ∀ i,(outs i).bits=(A i).image (token i)) (depth : ∀ i,(outs i).ht ≤ h)
    (size : (Finset.univ.biUnion (fun i => (outs i).nodes)).card ≤ s) :
    ∃ C, representsBank A C ∧ shallow (2*n) C h ∧ C.size ≤ s := by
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
  intro i;obtain ⟨w,lim,_,val⟩:=built.has _ (availableMono (sub i) (availableOwn _))
  exact ⟨w,lim,val.trans (row i)⟩

theorem incidenceUpper {q Q n h d : Nat} (hn : 0<n) (width : Q=2^d) (short : Q<2*q)
    (dep : h=2*d+2) (dim : n+1=2^(h+1)) :
    ∃ C, representsBank (masks q Q n) C ∧ shallow (2*n) C h ∧ C.size ≤ 8*q^3+8*n*(h+1) := by
  classical
  have area : 2^h=4*Q^2 := by rw [dep,show 2*d=d+d by omega,pow_add (2:Nat) (d+d) 2,pow_add (2:Nat) d d,←width];ring
  have N : n+1=8*Q^2 := by rw [dim,pow_succ,area];ring
  let G:=2^h-1
  have slots : G+1=2^h := by dsimp [G];have :=Nat.two_pow_pos h;omega
  have wide : 2*Q^2 ≤ G := by
    have : 0<Q^2 := by rw [width];positivity
    omega
  have dimension : n=2*G+1 := by omega
  let out:=fun x : Fin n => fold (rowLeaf hn q Q G x) h 0
  obtain ⟨P,stock,price⟩:=buildStock hn d h
  rw [←width] at stock price
  let M:=Finset.univ.filter (fun x : Fin n => marked q Q (x.val/2))
  have bill (x : Fin n) : ((out x).nodes\P).card  ≤  2*h+2+if x ∈ M then Q else 0 := by
    simpa only [M,Finset.mem_filter,Finset.mem_univ,true_and,out] using rowBill hn width wide (by omega) x stock
  have total:=combineBudget (fun i => (out i).nodes) P M _ _ bill
  apply compileMasks _ out
  · intro x;ext l
    rw [←layout hn dimension wide x l]
    change l ∈ (fold _ h 0).bits ↔ _;rw [foldBits]
    simp only [Nat.zero_add,rowLeaf,bits,Finset.mem_singleton,zero_le,true_and,←slots,Nat.lt_succ_iff]
  · intro x;simpa using foldDepth (p:=0) (rowLeaf hn q Q G x) h 0 (by intro j _ _;rfl)
  · have mc : M.card ≤ 4*q^2 := markedBound ..
    have saved : M.card*Q ≤ 8*q^3 := by
      calc
        _  ≤  (4*q^2)*(2*q) := Nat.mul_le_mul mc short.le
        _ = _ := by ring
    have hd : d ≤ h := by omega
    have sq : 4*Q^2 ≤ n := by omega
    have pm : 4*Q^2*d ≤ n*h := Nat.mul_le_mul sq hd
    have small : 2*2^h ≤ 2*n := by omega
    have price' : P.card ≤ 3*n+n*h := by omega
    rw [Nat.mul_add] at total
    calc
      _  ≤  P.card+n*(2*h)+n*2+M.card*Q := by omega
      _  ≤  (3*n+n*h)+n*(2*h)+n*2+8*q^3 := by omega
      _  ≤  8*q^3+8*n*(h+1) := by nlinarith

end PEqualNP.Outside.L_lib_1888_aux

namespace PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux.Core PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
theorem bankTest (A : Fin n → Finset (Fin n)) (C : Circuit) :
    representsBank A C ↔ ReadsBack (2*n) C ∧ binaryOR C ∧ ∀ (_ : Bool) (i : Fin n), ∃ w<2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h=l)))).getD w false =
        decide (∃ j ∈ A i,l.val=2*j.val+(if j=i then 1 else 0)) := by
  have test (i : Fin n) (l : Fin (2*n)) : l ∈ (A i).image (token i) ↔ ∃ j ∈ A i,l.val=2*j.val+(if j=i then 1 else 0) := by
    constructor
    · intro h;obtain ⟨j,hj,e⟩:=Finset.mem_image.mp h;exact ⟨j,hj,congrArg Fin.val e.symm⟩
    · rintro ⟨j,hj,e⟩;exact Finset.mem_image.mpr ⟨j,hj,Fin.ext e.symm⟩
  constructor
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun _ i => ?_⟩
    obtain ⟨w,hw,out⟩:=all i;refine ⟨w,hw,fun l => ?_⟩
    have spec : worth C (hot l) w=true ↔ l ∈ (A i).image (token i) := by
      rw [←out];change _ ↔ l ∈ Finset.univ.filter (fun j : Fin (2*n) => worth C (hot j) w=true)
      rw [Finset.mem_filter];simp only [Finset.mem_univ,true_and]
    change worth C (hot l) w=_
    have ht:=spec.trans (test i l)
    by_cases b : worth C (hot l) w=true
    · rw [b,decide_eq_true (ht.mp b)]
    · rw [Bool.eq_false_iff.mpr b,decide_eq_false (fun h => b (ht.mpr h))]
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun i => ?_⟩
    obtain ⟨w,hw,out⟩:=all false i;refine ⟨w,hw,?_⟩;ext l
    change l ∈ Finset.univ.filter (fun j : Fin (2*n) => worth C (hot j) w=true) ↔ _
    rw [Finset.mem_filter,test];simp only [Finset.mem_univ,true_and]
    rw [show worth C (hot l) w=_ from out l,decide_eq_true_eq]

end PEqualNP.Outside.L_lib_1888_aux
open PEqualNP.Outside.L_lib_1888_aux in
theorem PEqualNP.Outside.L_lib_1888 : ∀ n : Nat, 3 ≤ n →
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
  ∀ q d : Nat, Nat.Prime q → q ≤ 2^d → 2^d < 2*q →
  let Q := 2^d
  let h := 2*d+2
  n+1 = 2^(h+1) →
  let flip := fun (u v : Nat) =>
    u < Q^2 ∧ Q^2 ≤ v ∧ v < 2*Q^2 ∧ u/Q < q ∧ u % Q < q ∧
    (v-Q^2)/Q < q ∧ (v-Q^2) % Q < q ∧
    (v-Q^2) % Q = ((u/Q)*((v-Q^2)/Q) + u % Q) % q
  let edge := fun (x y : Nat) =>
    if x = n-1 then y % 2 = 0 else if y = n-1 then x % 2 = 1 else
    if x/2 = y/2 then x % 2 = 0 ∧ y % 2 = 1 else
    if x/2 < y/2 then ((x % 2 = y % 2) ↔ ¬ flip (x/2) (y/2))
    else ¬ ((x % 2 = y % 2) ↔ ¬ flip (y/2) (x/2))
  let M := fun (_ : Bool) (i : Fin n) =>
    Finset.univ.filter (fun j : Fin n => j = i ∨ edge i.val j.val)
  fits M ∧ (∀ C, makes M C → q^2*(q-1) ≤ C.size) ∧
    ∃ C, makes M C ∧ shallow C h ∧ C.size ≤ 8*q^3+8*n*(h+1) := by
  intro n hn fit make sh q d prime width count Q h dim flip' edge' M
  haveI : Fact q.Prime := ⟨prime⟩
  have arithmetic : n+1=8*Q^2 := by
    rw [dim,show h+1=d+d+3 by dsimp [h];omega,pow_add (2:Nat) (d+d) 3,pow_add (2:Nat) d d]
    dsimp [Q];ring
  have same (b : Bool) (i : Fin n) : M b i = masks q Q n i := by
    classical
    ext j
    dsimp only [M,masks]
    rw [Finset.mem_filter,Finset.mem_filter]
    have ee : edge' i.val j.val ↔ edge q Q n i.val j.val := by
      dsimp only [edge',edge,flip',PEqualNP.Outside.L_lib_1888_aux.flip]
      split_ifs <;> rfl
    exact and_congr_right (fun _ => or_congr_right ee)
  have criterion (C : PEqualNP.CircuitLowerBounds.Circuit) : make M C ↔ representsBank (masks q Q n) C := by
    rw [bankTest]
    dsimp only [make]
    simp only [same,PEqualNP.Outside.L_lib_1888_aux.Core.binaryOR]
  refine ⟨?_,?_,?_⟩
  · dsimp only [fit];simp only [same];exact fitsMasks q Q n
  · intro C hc;exact incidenceLower width arithmetic ((criterion C).mp hc)
  · obtain ⟨C,bank,depth,price⟩:=incidenceUpper (q:=q) (Q:=Q) (d:=d) (by omega : 0<n) rfl count rfl dim
    exact ⟨C,(criterion C).mpr bank,depth,price⟩
