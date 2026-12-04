import Mathlib.Combinatorics.SimpleGraph.Paths
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136588

-- Certificate reused from 4a7cd775089cbcd35483e2bfdd8d6de055272853,
-- lean/PEqualNP/Outside/L_meta_10818.lean, Apache-2.0.
-- Unused declarations and base-table entries are omitted, and the remaining
-- references are reindexed. The core is relabeled below.
namespace Cert
lemma bFT:(false=true)=False:=Bool.false_eq_true
lemma bTA {b:Bool}:(true&&b)=b:=Bool.true_and b
lemma bOT {a b:Bool}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma bAT {a b:Bool}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma bNF:(!false)=true:=Bool.not_false
lemma bNT {b:Bool}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma lAA {α:Type _} (l1 l2 l3:List α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma lMC {α β:Type _} {f : α->β} {a : α} {l:List α}:(a::l).map f=f a::l.map f:=List.map_cons
lemma lMM {α:Type _} {a b : α} {l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma lRC {α:Type _} {a : α} {l:List α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma lFC {α β:Type _} {f : α->β->β} {b : β} {a : α} {l:List α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma lAL {α:Type _} {p : α->Bool} {l:List α}:l.all p=true↔ ∀x∈l,p x=true:=List.all_eq_true
lemma lAN {α:Type _} {p : α->Bool} {l:List α}:l.any p=true↔ ∃x∈l,p x=true:=List.any_eq_true
lemma nTB {n i:Nat}:(2^n-1).testBit i=decide (i<n):=by simp [Nat.testBit_two_pow_sub_one]
lemma nEQ {x y:Nat} (h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma nTO {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp [Nat.testBit_or]
lemma nTA {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp [Nat.testBit_and]
lemma nTX {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^y.testBit i):=by simp [Nat.testBit_xor]
lemma nTS {x k i:Nat}:(x>>>k).testBit i=x.testBit (k+i):=by simp [Nat.testBit_shiftRight]
lemma nLO {x y:Nat}:Nat.lor x y=x|||y:=Nat.lor_eq
lemma nLA {x y:Nat}:Nat.land x y=x&&&y:=Nat.land_eq
lemma nXO {x y:Nat}:Nat.xor x y=x^^^y:=Nat.xor_eq
lemma nZT {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma lMA {α β:Type _} {f : α->β} {l1 l2:List α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma lLM {α β:Type _} (f : α->β) {l:List α}:(l.map f).length=l.length:=List.length_map f
lemma lRR {α:Type _} {l:List α}:l.reverse.reverse=l:=List.reverse_reverse l
lemma It {α:Type _} {l:List α}:l++[]=l:=List.append_nil l
lemma lCA {α:Type _} {a : α} {l1 l2:List α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma lPM {α:Type _} {a : α} {l₁ l₂:List α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma nAC (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma nAZ {a:Nat}:a+0=a:=Nat.add_zero a
lemma nZL (a:Nat) : 0<=a:=Nat.zero_le a
lemma bOS {a:Bool}:(a||a)=a:=Bool.or_self a
lemma Hh {a:Bool}:(a||true)=true:=Bool.or_true a
lemma Hi {a:Bool}:(true||a)=true:=Bool.true_or a
lemma Hg {a:Bool}:(a&&true)=a:=Bool.and_true a
lemma bBT {a:Bool}:(a ^^true)=!a:=Bool.bne_true a
lemma n2P (n:Nat) : 0<2^n:=Nat.two_pow_pos n
lemma Fe {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma fCD {α β γ:Type _} (f : β->γ) (g : α->β):f ∘ g=fun x=>f (g x):=Function.comp_def f g
lemma lPR {α:Type _} (l:List α):l.Perm l:=List.Perm.refl l
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
lemma lPC {α:Type _} (x : α) {l1 l2:List α} (h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n : ℕ):=(Fin n->Bool)->Bool
def q3 (gs:List Gate) (w:List Bool):List Bool:=
 gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
  q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀w:List Bool,
  ∃t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil=>intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih=>
  intro w
  obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
  refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false)::t,?_,by simp [hl]⟩
  have:q3 (g::gs) w
   =q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
  (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
lemma ve (gs:List Gate) (w:List Bool) (i : ℕ) (h:i<w.length) :
  (q3 gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=y1 gs w
 rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
  (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j<L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
  (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n):=
 (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
  i∈(l.map F).foldr (· ∪ ·) ∅ ↔ ∃a∈l,i∈F a:=by
 induction l with
 | nil=>simp
 | cons b l ih=>simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
  i∈yb L g↔ ∃a∈g.inputs,i∈L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)):=
 gs.foldl (fun L g=>L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=>{i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop:=
 L.length=w.length/\w.length=w'.length/\
  ∀j : ℕ,(∀i∈L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
  ∀(L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
   q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil=>intro L w w' h;exact h
 | cons g gs ih=>
  intro L w w' h
  obtain ⟨h1,h2,h3⟩:=h
  apply ih (L++[yb L g])
   (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
   (w'++[g.op.eval (g.inputs.map fun i=>w'.getD i false)])
  refine ⟨by simp [h1],by simp [h2],?_⟩
  intro j hj
  by_cases hjl:j=L.length
  ·
   subst hjl
   rw [z0] at hj
   rw [h1,z0,h2,z0]
   congr 1
   apply List.map_congr_left
   intro a ha
   exact h3 a (fun i hi=>hj i ((kf L g i).2 ⟨a,ha,hi⟩))
  ·
   rw [q8 _ _ _ _ hjl] at hj
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
  q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j<n
 ·
  have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
  simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def Cnt {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))):Prop:=
 ∀W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card<=t+W.card
lemma q166 {n : ℕ}:Cnt 0 (qr n):=by
 intro W
 refine le_trans Finset.card_biUnion_le ?_
 rw [zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _
 by_cases hjn:j<n
 . simp [qr,hjn]
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q194 {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))) (g:Gate) (hg:g.inputs.length<=2)
  (h:Cnt t L):Cnt (t+1) (L++[yb L g]):=by
 intro W
 by_cases hW:L.length∈W
 ·
  have AY:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
    ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j=>L.getD j ∅):=by
   intro i hi
   rw [Finset.mem_biUnion] at hi⊢
   obtain ⟨j,hjW,hij⟩:=hi
   by_cases hjl:j=L.length
   ·
    subst hjl
    rw [z0] at hij
    obtain ⟨a,ha,hia⟩:=(kf L g i).1 hij
    exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
   ·
    rw [q8 _ _ _ _ hjl] at hij
    exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
  have hc1:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card-1)+2:=by
   refine le_trans (Finset.card_union_le _ _) ?_
   rw [Finset.card_erase_of_mem hW]
   exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
  have hWpos : 1<=W.card:=Finset.card_pos.2 ⟨_,hW⟩
  have:=h (W.erase L.length ∪ g.inputs.toFinset)
  have:=Finset.card_le_card AY
  omega
 ·
  have heq:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
    =(W.biUnion fun j=>L.getD j ∅):=by
   apply Finset.biUnion_congr rfl
   intro j hj
   exact q8 _ _ _ _ (fun e=>hW (e ▸ hj))
  rw [heq]
  have:=h W
  omega
lemma q118 {n : ℕ} (gs:List Gate):∀(t : ℕ) (L:List (Finset (Fin n))),
  (∀g∈gs,Ok g)->Cnt t L->Cnt (t+gs.length) (zb gs L):=by
 induction gs with
 | nil=>intro t L _ h;exact h
 | cons g gs ih=>
  intro t L hok h
  have:=ih (t+1) (L++[yb L g]) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
   (q194 t L g (hok g List.mem_cons_self).2 h)
  rw [lLC,show t+(gs.length+1)=t+1+gs.length by omega]
  exact this
lemma q117 (n : ℕ) (f:(Fin n->Bool)->Bool) (T:Finset (Fin n))
  (Ay:∀i∈T,∃x:Fin n->Bool,f (Function.update x i (!x i))≠f x)
  (s : ℕ) (h:HasCircuitSize n f s):T.card<=s+1:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht:C.gates.length<=s:=hsz
 set S:=(zb C.gates (qr n)).getD C.output ∅ with hS
 have Cl:T ⊆ S:=by
  intro i hiT
  by_contra hi
  obtain ⟨x,hx⟩:=Ay i hiT
  apply hx
  have hag:=(k6 (Function.update x i (!x i)) x C.gates _ _ _
   (j4 _ _)).2.2 C.output (by
    intro k hk
    have:k≠i:=fun e=>hi (e ▸ hk)
    simp [fUN this])
  rw [←hev,←hev]
  exact hag
 have hc:=q118 C.gates 0 (qr n) ok q166 {C.output}
 simp only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] at hc
 rw [←hS] at hc
 have:=Finset.card_le_card Cl
 omega
def vg (g:Gate):Gate:=
 match g.op with
 | GateOp.not=>⟨GateOp.not,g.inputs.take 1⟩
 | _=>g
lemma q107 (g:Gate) (F : ℕ->Bool) :
  (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op<;>simp only [vg]
 cases inputs<;>simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,AM⟩:=h
 rcases hop with h | h | h
 ·
  have:op=GateOp.and:=h
  subst this;exact ⟨⟨Or.inl rfl,AM⟩,by simp [vg]⟩
 ·
  have:op=GateOp.or:=h
  subst this;exact ⟨⟨Or.inr (Or.inl rfl),AM⟩,by simp [vg]⟩
 ·
  have:op=GateOp.not:=h
  subst this
  refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _=> ?_⟩<;>simp [vg]<;>omega
lemma jd (gs:List Gate):∀w:List Bool,
  q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil=>intro w;rfl
 | cons g gs ih=>
  intro w
  have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
   (w++[(vg g).op.eval ((vg g).inputs.map fun i=>w.getD i false)]):=rfl
  have s2:q3 (g::gs) w
   =q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c=>c
 | Sum.inr j=>w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _=>True
 | Sum.inr j=>j<m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | []=>(none,Sum.inl true)
 | Sum.inl c::_=>(none,Sum.inl (!c))
 | Sum.inr j::_=>(some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | []=>(none,Sum.inl true)
 | [Sum.inl c]=>(none,Sum.inl c)
 | [Sum.inr j]=>(none,Sum.inr j)
 | [Sum.inl c,Sum.inl d]=>(none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j]=>(none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c]=>(none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k]=>(some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _=>(none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | []=>(none,Sum.inl false)
 | [Sum.inl c]=>(none,Sum.inl c)
 | [Sum.inr j]=>(none,Sum.inr j)
 | [Sum.inl c,Sum.inl d]=>(none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j]=>(none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c]=>(none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k]=>(some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _=>(none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat:=
 match op with
 | GateOp.and=>ko m ins
 | GateOp.or=>ji m ins
 | GateOp.not=>wr m ins
 | _=>(none,Sum.inl false)
def q161 (m : ℕ) (g:Gate):Prop:=
 (g.op=GateOp.not/\∃j,j<m/\g.inputs=[j])\/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\∃j k,j<m/\k<m/\g.inputs=[j,k])
lemma j2 {m : ℕ} {g:Gate} (h:q161 m g):∀a∈g.inputs,a<m:=by
 rcases h with ⟨_,j,hj,hin⟩ | ⟨_,j,k,hj,hk,hin⟩
 . intro a ha;simp [hin] at ha;omega
 . intro a ha;simp [hin] at ha;rcases ha with rfl | rfl<;>omega
def yq (n : ℕ) (gs:List Gate):Prop:=
 ∀p g,gs[p]?=some g->q161 (n+p) g
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
  ∀g∈(qg op m ins).1,Ok g:=by
 intro g hg
 cases op<;>simp only [qg] at hg
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [ko] at hg<;>(subst hg;simp [Ok])
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [ji] at hg<;>(subst hg;simp [Ok])
 ·
  rcases ins with _ | ⟨a,l⟩<;>(try cases a)<;>
   simp [wr] at hg<;>(subst hg;simp [Ok])
 . simp at hg
 . simp at hg
lemma q80 (op:GateOp) (m : ℕ) (ins:List Stat)
  (hv:∀s∈ins,qn m s) :
  ∀g∈(qg op m ins).1,q161 m g:=by
 intro g hg
 cases op<;>simp only [qg] at hg
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [ko] at hg
  subst hg
  exact Or.inr ⟨Or.inl rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [ji] at hg
  subst hg
  exact Or.inr ⟨Or.inr rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 ·
  rcases ins with _ | ⟨a,l⟩<;>(try cases a)<;>simp [wr] at hg
  subst hg
  exact Or.inl ⟨rfl,_,hv (Sum.inr _) (by simp),rfl⟩
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
  (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (AM:ins.length<=2)
  (ER:op=GateOp.not->ins.length<=1) (hc:∃c,Sum.inl c∈ins) :
  (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp_all [qg,ko]
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp_all [qg,ji]
 ·
  have:=ER rfl
  rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩<;>(try cases a)<;>simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
  (w:List Bool) (ins:List Stat) (AM:ins.length<=2)
  (hv:∀s∈ins,qn w.length s) :
  qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2/\
  ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
   =op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
  . simp [qg,ko,qn,ze,GateOp.eval]
  . cases a<;>simp_all [qg,ko,qn,ze,GateOp.eval,q3]
  ·
   cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e)<;>
    simp_all [qg,ko,qn,ze,GateOp.eval,q3]
  . simp at AM
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
  . simp [qg,ji,qn,ze,GateOp.eval]
  . cases a<;>simp_all [qg,ji,qn,ze,GateOp.eval,q3]
  ·
   cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e)<;>
    simp_all [qg,ji,qn,ze,GateOp.eval,q3]
  . simp at AM
 ·
  rcases ins with _ | ⟨a,l⟩
  . simp [qg,wr,qn,ze,GateOp.eval]
  . cases a<;>simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate:=
 (acc.1++[(qg g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).2],
  acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate:=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
 elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
  elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil=>intro acc;rfl
 | cons g gs ih=>
  intro acc
  rw [k4,ih]
  simp only [qa,lLA,lLC,List.length_nil]
  omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀acc:List Stat × List Gate,
  k<acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil=>intro acc _;rfl
 | cons g gs ih=>
  intro acc hk
  rw [k4,ih (qa n acc g) (by simp [qa];omega)]
  exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o<;>simp
lemma q156 (n : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (∀g∈acc.2,Ok g)->∀g∈(elim n gs acc).2,Ok g:=by
 induction gs with
 | nil=>intro acc h;exact h
 | cons g gs ih=>
  intro acc h
  apply ih (qa n acc g)
  intro g' hg'
  rcases List.mem_append.1 hg' with h1 | h1
  . exact h g' h1
  . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc;simp [elim]
 | cons g gs ih=>
  intro acc
  have h1:=ih (qa n acc g)
  have h2:(qa n acc g).2.length<=acc.2.length+1:=by
   simp only [qa,lLA]
   have:=y2 (qg g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1
   omega
  rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (∀g∈gs,NOk g)->k<acc.1.length->(∃c,acc.1.getD k (Sum.inl false)=Sum.inl c)->
  (∃g∈gs,k∈g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih=>
  intro acc hok hk hc hex
  rw [k4,lLC]
  by_cases hkg:k∈g.inputs
  ·
   obtain ⟨c,hc⟩:=hc
   have BW:=hok g List.mem_cons_self
   have EE:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1=none:=by
    apply jh
    . exact BW.1.1
    . simpa using BW.1.2
    . intro h;simpa using BW.2 h
    . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
   have h2:(qa n acc g).2.length=acc.2.length:=by
    show (acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList).length=_
    rw [EE];simp
   have:=q29 n gs (qa n acc g)
   omega
  ·
   have KZ:∃g' ∈gs,k∈g'.inputs:=by
    obtain ⟨g',hg',hk'⟩:=hex
    rcases List.mem_cons.1 hg' with rfl | h
    . exact absurd hk' hkg
    . exact ⟨g',h,hk'⟩
   have h1:=ih (qa n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
    (by simp [qa];omega)
    (by
     obtain ⟨c,hc⟩:=hc
     refine ⟨c,?_⟩
     simp only [qa]
     rw [q8 _ _ _ _ (by omega)];exact hc)
    KZ
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
    simp only [qa,lLA]
    have:=y2 (qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1
    omega
   omega
lemma km {m m' : ℕ} (h:m<=m'):∀s:Stat,qn m s->qn m' s
 | Sum.inl _,_=>trivial
 | Sum.inr _,hj=>lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀s:Stat,qn w.length s->
  ze (w++t) s=ze w s
 | Sum.inl _,_=>rfl
 | Sum.inr _,hj=>List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop:=
 acc.1.length=w.length/\∀i : ℕ,
  qn (n+acc.2.length) (acc.1.getD i (Sum.inl false))/\
  ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
  ∀(w:List Bool) (acc:List Stat × List Gate),(∀g∈gs,Ok g)->Inv n y w acc->
   Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=>intro w acc _ h;exact h
 | cons g gs ih=>
  intro w acc hok h
  apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n acc g)
   (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
  obtain ⟨hl,hi⟩:=h
  set w':=q3 acc.2 y with hw'
  have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
  set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with Fa
  have Dr:=hok g List.mem_cons_self
  have hs:=kn g.op Dr.1 w' ins (by simpa [Fa] using Dr.2)
   (by
    intro s hs
    obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
    rw [lw'];exact (hi a).1)
  rw [lw'] at hs
  set r:=qg g.op (n+acc.2.length) ins with hr
  have Iq:ins.map (ze w')=g.inputs.map fun i=>w.getD i false:=by
   rw [Fa,Fe]
   apply List.map_congr_left
   intro a _
   exact (hi a).2
  have CD:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
   rw [zd]
  obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
  refine ⟨by simp [qa,hl],?_⟩
  intro i
  show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false))/\
   ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
  rw [CD,lLA,←nAA]
  by_cases hil:i=acc.1.length
  ·
   subst hil
   rw [z0,hl,z0]
   exact ⟨hs.1,by rw [hs.2,Iq]⟩
  ·
   rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
   refine ⟨km (by omega) _ (hi i).1,?_⟩
   rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
   exact (hi i).2
lemma q100 (n : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (∀g∈gs,Ok g)->(∀i,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)))->
  yq n acc.2->yq n (elim n gs acc).2:=by
 induction gs with
 | nil=>intro acc _ _ hc;exact hc
 | cons g gs ih=>
  intro acc hok hv hc
  have Aa:=ih (qa n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
  apply Aa
  ·
   intro i
   set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with Fa
   have Dr:=hok g List.mem_cons_self
   have hs:=kn g.op Dr.1 (List.replicate (n+acc.2.length) false) ins
    (by simpa [Fa] using Dr.2)
    (by
     intro s hs
     obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
     simpa using hv a)
   simp only [List.length_replicate] at hs
   show qn (n+(acc.2++_).length) ((acc.1++[_]).getD i (Sum.inl false))
   rw [lLA,←nAA]
   by_cases hil:i=acc.1.length
   . subst hil;rw [z0];exact hs.1
   . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
  ·
   intro p g' hp
   simp only [qa] at hp
   by_cases hlt:p<acc.2.length
   ·
    rw [List.getElem?_append_left hlt] at hp
    exact hc p g' hp
   ·
    rw [List.getElem?_append_right (by omega)] at hp
    set r:=qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false)) with hr
    cases ho:r.1 with
    | none=>simp [ho] at hp
    | some g0=>
     rw [ho] at hp
     have hp0:p-acc.2.length=0:=by
      have:=(List.getElem?_eq_some_iff.1 hp).1
      simp at this;omega
     have EG:p=acc.2.length:=by omega
     rw [hp0] at hp
     simp at hp
     subst hp
     rw [EG]
     exact q80 g.op (n+acc.2.length) _ (by
      intro s hs
      obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
      exact hv a) g0 (by rw [←hr,ho];rfl)
def qd (n : ℕ) (b:Bool):List Stat:=
 List.ofFn (fun i:Fin n=>Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
  (qd n b).getD n (Sum.inl false)=Sum.inl b:=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
  Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n=>(Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 ·
  subst hin
  simp only [qd]
  rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
  exact ⟨trivial,rfl⟩
 ·
  simp only [qd]
  rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
  by_cases hlt:i<n
  . simp [hlt,qn,ze,q3]
  ·
   rw [lGD _ _ (by omega),lGD _ _ (by omega)]
   exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
  List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀L:List (Finset (Fin (n+1))),
  (∀g∈gs,n∉g.inputs)->(∀j : ℕ,j≠n->Fin.last n∉L.getD j ∅)->
  ∀j : ℕ,j≠n->Fin.last n∉(zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
  intro L hno h
  apply ih (L++[yb L g]) (fun g' hg' =>hno g' (List.mem_cons_of_mem _ hg'))
  intro j hj
  by_cases hjl:j=L.length
  ·
   subst hjl
   rw [z0]
   intro Bd
   obtain ⟨a,ha,hia⟩:=(kf L g _).1 Bd
   exact h a (fun e=>hno g List.mem_cons_self (e ▸ ha)) hia
  . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j<m) :
  (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀j : ℕ,j≠n->
  Fin.last n∉(qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j<n+1
 ·
  have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
  rw [e,Finset.mem_singleton]
  intro e'
  exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
  (Ay:∃x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
  (hnc:∃y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
  (h:HasCircuitSize (n+1) f s) :
  ∃s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool=>f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht:C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have BW:∀g∈gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact q45 g0 (ok g0 hg0)
 have Dq:∀x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
  intro x
  rw [hgs,jd,←hev x];rfl
 set acc:=elim n gs (qd n b,[]) with Cc
 have Bp:∀y:Fin n->Bool,
   Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
  intro y
  rw [q134]
  exact j7 n _ (by simp) gs _ _ (fun g hg=>(BW g hg).1) (q159 n b y)
 have Ae:∀y:Fin n->Bool,
   ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
    =f (Fin.snoc y b):=by
  intro y
  rw [((Bp y).2 C.output).2,Dq]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  rw [←Ae y,←Ae y',hst];rfl
 | inr j=>
  have AM:acc.2.length+1<=s:=by
   by_cases CT:∃g∈gs,n∈g.inputs
   ·
    have:=zt n n gs (qd n b,[]) BW (by simp [qd])
     ⟨b,z2 _ _ _ _ (by simp)⟩ CT
    rw [←Cc] at this
    have hl:gs.length=C.gates.length:=by simp [hgs]
    simp only [List.length_nil,zero_add] at this
    omega
   ·
    exfalso
    push Not at CT
    have Dt:C.output≠n:=by
     intro e
     rw [e,Cc,wy n n _ gs _ (by simp [qd])] at hst
     have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b:=
      z2 _ _ _ _ (by simp)
     rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
     cases hst
    obtain ⟨x,hx⟩:=Ay
    apply hx
    have hns:=jr n gs (qr (n+1)) CT (yi n) C.output Dt
    have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
      intro k hk
      have:k≠Fin.last n:=fun e=>hns (e ▸ hk)
      simp [fUN this])
    rw [←Dq,←Dq]
    exact hag
  refine ⟨acc.2.length,AM,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=Ae y
  rw [hst] at this
  exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
  (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (AM:ins.length<=2)
  (ER:op=GateOp.not->ins.length<=1) (b:Bool)
  (Dm:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
  (hc:Sum.inl b∈ins):∃c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 ·
  have:=Dm rfl
  subst this
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
   simp_all [qg,ko]
 ·
  have:=hor rfl
  subst this
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
   simp_all [qg,ji]
 ·
  have:=ER rfl
  rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩<;>(try cases a)<;>simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
  (hk:k∈g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
  (qa n acc g).2.length=acc.2.length:=by
 have EE:(qg g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1=none:=by
  apply jh
  . exact hg.1.1
  . simpa using hg.1.2
  . intro h;simpa using hg.2 h
  . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
  (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [EE];simp
def wl (g:Gate):Bool:=
 match g.op with
 | GateOp.or=>true
 | _=>false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
  (hk:k∈g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
  ∃c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
   =(qg g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=>by simpa using hg.2 h)
  (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
  zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀L:List (Finset (Fin n)),
  (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil=>intro L;rfl
 | cons g gs ih=>
  intro L
  have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
  rw [h,ih]
  simp only [lLA,lLC,List.length_nil]
  omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
  ∀L:List (Finset (Fin (n+1))),
  (∀g∈gs,∀a∈g.inputs,¬ D a)->(∀j : ℕ,¬ D j->Fin.last n∉L.getD j ∅)->
  ∀j : ℕ,¬ D j->Fin.last n∉(zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
  intro L hno h
  apply ih (L++[yb L g]) (fun g' hg' =>hno g' (List.mem_cons_of_mem _ hg'))
  intro j hj
  by_cases hjl:j=L.length
  ·
   subst hjl
   rw [z0]
   intro Bd
   obtain ⟨a,ha,hia⟩:=(kf L g _).1 Bd
   exact h a (hno g List.mem_cons_self a ha) hia
  . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (BW:∀g∈gs,NOk g) (o : ℕ)
  (Ay:Fin.last n∈(zb gs (qr (n+1))).getD o ∅)
  (Dt:∀b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
  ∃b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
  intro e
  apply Dt false false
  rw [e,wy n n _ gs _ (by simp [qd])]
  exact kp n false
 by_cases CT:∃g∈gs,n∈g.inputs
 swap
 ·
  exfalso
  push Not at CT
  exact jr n gs (qr (n+1)) CT (yi n) o hon Ay
 obtain ⟨g,hg,hng⟩:=CT
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=BW g hg
 have If:∀g' ∈pre,NOk g':=fun g' h=>BW g' (List.mem_append_left _ h)
 have FC:∀g' ∈post,NOk g' :=
  fun g' h=>BW g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have Bu:∀b,elim n (pre++g::post) (qd n b,[])
   =elim n post (qa n (elim n pre (qd n b,[])) g):=
  fun b=>by rw [jz,k4]
 have hAn:∀b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
  intro b
  rw [wy n n _ pre _ (by simp [qd])]
  exact kp n b
 have hAl:∀b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
  intro b
  rw [q50]
  simp [qd]
 have hA2:∀b,(elim n pre (qd n b,[])).2.length<=0+pre.length:=
  fun b=>q29 n pre (qd n b,[])
 have hB2:=fun b=>vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀b,(qa n (elim n pre (qd n b,[])) g).1.length
   =n+1+pre.length+1:=by
  intro b
  simp [qa,hAl b]
 have hBn:∀b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
   =Sum.inl b:=by
  intro b
  show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
  rw [q8 _ _ _ _ (by rw [hAl b];omega)]
  exact hAn b
 have hF:=fun b=>q29 n post (qa n (elim n pre (qd n b,[])) g)
 have AM:(pre++g::post).length=pre.length+post.length+1:=by
  simp only [lLA,lLC];omega
 by_cases h1:∃g' ∈pre,n∈g'.inputs
 ·
  refine ⟨false,?_⟩
  have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length:=
   zt n n pre (qd n false,[]) If (by simp [qd])
    ⟨false,kp n false⟩ h1
  have:=hF false
  have:=hB2 false
  rw [Bu,AM]
  omega
 by_cases h2:∃g' ∈post,n∈g'.inputs
 ·
  refine ⟨false,?_⟩
  have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) FC
   (by rw [hBl];omega) ⟨false,hBn false⟩ h2
  have:=hA2 false
  have:=hB2 false
  rw [Bu,AM]
  omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
  (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃g' ∈post,(n+1+pre.length)∈g'.inputs
 ·
  have a1:=zt n (n+1+pre.length) post
   (qa n (elim n pre (qd n (wl g),[])) g) FC
   (by rw [hBl];omega) ⟨c,hc⟩ h3
  have:=hA2 (wl g)
  have:=hB2 (wl g)
  rw [Bu,AM]
  omega
 ·
  exfalso
  have hom:o≠n+1+pre.length:=by
   intro e
   apply Dt (wl g) c
   rw [Bu,e,wy n _ _ post _ (by rw [hBl];omega)]
   exact hc
  push Not at h1 h2 h3
  have hs:zb (pre++g::post) (qr (n+1))
    =zb post (zb pre (qr (n+1))
     ++[yb (zb pre (qr (n+1))) g]):=by
   rw [q53];rfl
  rw [hs] at Ay
  have hL:=jr n pre (qr (n+1)) h1 (yi n)
  have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
   rw [q54]
   simp [qr]
  refine q124 n (fun j=>j=n\/j=n+1+pre.length) post _ ?_ ?_ o
   (by simp [hon,hom]) Ay
  ·
   intro g' hg' a ha hD
   rcases hD with rfl | rfl
   . exact h2 g' hg' ha
   . exact h3 g' hg' ha
  ·
   intro j hj
   have hj':j≠n/\j≠n+1+pre.length:=by
    constructor
    . exact fun e=>hj (Or.inl e)
    . exact fun e=>hj (Or.inr e)
   rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
   exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
  (Ay:∃x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
  (hnc:∀b:Bool,∃y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
  (h:HasCircuitSize (n+1) f s) :
  ∃(b:Bool) (s' : ℕ),s'+2<=s/\
   HasCircuitSize n (fun y:Fin n->Bool=>f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht:C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have BW:∀g∈gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact q45 g0 (ok g0 hg0)
 have Dq:∀x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
  intro x
  rw [hgs,jd,←hev x];rfl
 have Bp:∀(b:Bool) (y:Fin n->Bool),
   Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
    (elim n gs (qd n b,[])):=by
  intro b y
  rw [q134]
  exact j7 n _ (by simp) gs _ _ (fun g hg=>(BW g hg).1) (q159 n b y)
 have Ae:∀(b:Bool) (y:Fin n->Bool),
   ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
    ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
  intro b y
  rw [((Bp b y).2 C.output).2,Dq]
 have Dt:∀b c,
   (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
  intro b c hst
  obtain ⟨y,y',hne⟩:=hnc b
  apply hne
  rw [←Ae b y,←Ae b y',hst];rfl
 have Ik:Fin.last n∈(zb gs (qr (n+1))).getD C.output ∅:=by
  by_contra hns
  obtain ⟨x,hx⟩:=Ay
  apply hx
  have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
   (j4 _ _)).2.2 C.output (by
    intro k hk
    have:k≠Fin.last n:=fun e=>hns (e ▸ hk)
    simp [fUN this])
  rw [←Dq,←Dq]
  exact hag
 obtain ⟨b,hb⟩:=q173 n gs BW C.output Ik Dt
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c=>exact absurd hst (Dt b c)
 | inr j=>
  refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
   ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=Ae b y
  rw [hst] at this
  exact this
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ:=
 if h:w<n then (π ⟨w,h⟩ : ℕ) else w-n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate:=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit:=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop:=
 n<=W.length/\W'.length+n=W.length+m/\
  ∀w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
  (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
   ((jt n m π g).inputs.map fun i=>W'.getD i false)
   =g.op.eval (g.inputs.map fun i=>W.getD i false):=by
  simp only [jt,Fe]
  congr 1
  apply List.map_congr_left
  intro a _
  exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 ·
  have hlt:wmap n m π w<W'.length:=by
   unfold wmap
   split
   . have:=(π ⟨w,by assumption⟩).2;omega
   . omega
  rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
  exact h3 w
 ·
  have he:wmap n m π w=W'.length:=by
   unfold wmap
   split
   . omega
   . omega
  rw [he,hw,z0,z0]
 ·
  have hge:W'.length+1<=wmap n m π w:=by
   unfold wmap
   split
   . omega
   . omega
  rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
  ∀W W':List Bool,Rel n m π W W' ->
   Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil=>intro W W' h;exact h
 | cons g gs ih=>
  intro W W' h
  exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
  Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 ·
  rename_i hw
  rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
  simp
 ·
  rename_i hw
  rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
  (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=>h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 ·
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 ·
  intro x
  show _=h (x ∘ π)
  rw [←hev (x ∘ π)]
  have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
  exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
  (Fin.snoc (fun j:Fin n=>x (Equiv.swap p (Fin.last n) j.castSucc)) b :
    Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
   =Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 ·
  subst hj
  rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 ·
  have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
   intro e
   apply hj
   have:=congrArg (Equiv.swap p (Fin.last n)) e
   rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
  obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
  rw [←ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
  (Ay:∃x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
  (hnc:∃x y:Fin (n+1)->Bool,
   f (Function.update x p b)≠f (Function.update y p b))
  (h:HasCircuitSize (n+1) f s) :
  ∃s' : ℕ,s'+1<=s/\
   HasCircuitSize (n+1) (fun x=>f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
  rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have Ey:∃x:Fin (n+1)->Bool,
   (fun x=>f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
    ≠(fun x=>f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=Ay
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Function.update_comp_equiv,hsl,hss]
  have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
  rw [this];exact hx0
 have Ds:∃y y':Fin n->Bool,
   (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
  obtain ⟨x,y,hxy⟩:=hnc
  refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only
  rw [ks,ks]
  exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s Ey Ds hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n=>σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool=>
   (fun y:Fin n->Bool=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
    (x ∘ fun j:Fin n=>σ j.castSucc))
   =fun x=>f (Function.update x p b):=by
  funext x
  simp only
  exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
  (Ay:∃x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
  (hnc:∀b:Bool,∃x y:Fin (n+1)->Bool,
   f (Function.update x p b)≠f (Function.update y p b))
  (h:HasCircuitSize (n+1) f s) :
  ∃(b:Bool) (s' : ℕ),s'+2<=s/\
   HasCircuitSize (n+1) (fun x=>f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
  rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have Ey:∃x:Fin (n+1)->Bool,
   (fun x=>f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
    ≠(fun x=>f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=Ay
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Function.update_comp_equiv,hsl,hss]
  have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
  rw [this];exact hx0
 have Ds:∀b:Bool,∃y y':Fin n->Bool,
   (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
  intro b
  obtain ⟨x,y,hxy⟩:=hnc b
  refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only
  rw [ks,ks]
  exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s Ey Ds hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n=>σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool=>
   (fun y:Fin n->Bool=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
    (x ∘ fun j:Fin n=>σ j.castSucc))
   =fun x=>f (Function.update x p b):=by
  funext x
  simp only
  exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
def val (gs:List Gate) (n : ℕ) (a : ℕ):BFn n:=
 fun x=>(q3 gs (List.ofFn x)).getD a false
lemma q172 (gs:List Gate) (n : ℕ) (i:Fin n):val gs n i=fun x=>x i:=by
 funext x
 unfold val
 rw [ve _ _ _ (by simp)]
 simp
lemma q60 {α:Type} (gs:List α) (p : ℕ) (g : α) (hp:gs[p]?=some g) :
  ∃pre post,gs=pre++g::post/\pre.length=p:=by
 have hlt:p<gs.length:=(List.getElem?_eq_some_iff.1 hp).1
 have Ap:gs[p]=g:=(List.getElem?_eq_some_iff.1 hp).2
 refine ⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have h1:gs=gs.take p++gs.drop p:=(List.take_append_drop p gs).symm
 have h2:gs.drop p=gs[p]::gs.drop (p+1):=List.drop_eq_getElem_cons hlt
 exact h1.trans (by rw [h2,Ap])
lemma q103 (n : ℕ) (gs:List Gate) (p : ℕ) (g:Gate) (hp:gs[p]?=some g)
  (hlt:∀a∈g.inputs,a<n+p) (x:Fin n->Bool) :
  val gs n (n+p) x=g.op.eval (g.inputs.map fun a=>val gs n a x):=by
 obtain ⟨pre,post,rfl,AM⟩:=q60 gs p g hp
 unfold val
 have h1:q3 (pre++g::post) (List.ofFn x)=q3 post
   (q3 pre (List.ofFn x) ++
    [g.op.eval (g.inputs.map fun i=>(q3 pre (List.ofFn x)).getD i false)]):=by
  rw [zd];rfl
 have hl:(q3 pre (List.ofFn x)).length=n+p:=by
  rw [qu];simp [AM]
 rw [h1,ve _ _ _ (by simp [hl]),z2 _ _ _ _ hl]
 congr 1
 apply List.map_congr_left
 intro a ha
 have hal:=hlt a ha
 have e1:=ve post (q3 pre (List.ofFn x) ++
    [g.op.eval (g.inputs.map fun i=>(q3 pre (List.ofFn x)).getD i false)]) a
    (by simp [hl];omega)
 rw [e1,List.getD_append _ _ _ _ (by omega)]
def vi (n : ℕ):List Stat:=List.ofFn fun i:Fin n=>Sum.inr (i : ℕ)
lemma q165 (n : ℕ) (y:Fin n->Bool) :
  Inv n (List.ofFn y) (List.ofFn y) (vi n,[]):=by
 refine ⟨by simp [vi],?_⟩
 intro i
 by_cases hlt:i<n
 . simp [vi,hlt,qn,ze,q3]
 ·
  rw [lGD _ _ (by simp [vi];omega),
   lGD _ _ (by simp;omega)]
  exact ⟨trivial,rfl⟩
lemma q48 (n : ℕ) (f:BFn n) (s : ℕ)
  (hnc:∃y y':Fin n->Bool,f y≠f y') (h:HasCircuitSize n f s) :
  ∃gs o,yq n gs/\gs.length<=s/\o<n+gs.length/\∀x,val gs n o x=f x:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht:C.gates.length<=s:=hsz
 set acc:=elim n C.gates (vi n,[]) with Cc
 have Bp:∀y:Fin n->Bool,Inv n (List.ofFn y) (q3 C.gates (List.ofFn y)) acc:=
  fun y=>j7 n _ (by simp) C.gates _ _ ok (q165 n y)
 have hcl:yq n acc.2:=by
  apply q100 n C.gates (vi n,[]) ok
  ·
   intro i
   by_cases hlt:i<n
   . simp [vi,hlt,qn]
   . rw [lGD _ _ (by simp [vi];omega)];trivial
  . intro p g hp;simp at hp
 have AM:acc.2.length<=s:=by
  have:=q29 n C.gates (vi n,[])
  rw [←Cc] at this
  simp only [List.length_nil,zero_add] at this
  omega
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  have e1:=((Bp y).2 C.output).2
  have e2:=((Bp y').2 C.output).2
  rw [hst] at e1 e2
  have h1:(q3 C.gates (List.ofFn y)).getD C.output false=f y:=hev y
  have h2:(q3 C.gates (List.ofFn y')).getD C.output false=f y':=hev y'
  rw [←h1,←h2,←e1,←e2];rfl
 | inr j=>
  have hj:j<n+acc.2.length:=by
   obtain ⟨y,_,_⟩:=hnc
   have:=((Bp y).2 C.output).1
   rw [hst] at this
   exact this
  refine ⟨acc.2,j,hcl,AM,hj,?_⟩
  intro x
  have e1:=((Bp x).2 C.output).2
  rw [hst] at e1
  exact e1.trans (hev x)
def qk {α:Type} (b:Bool) (x : α) (xs:List α):List α:=
 if b then x::xs else xs
def Run {α:Type} (inv : α->α) (meet join : α->α->α) (y : α) (t : ℕ) (ws:List α):Prop:=
 ∀P : ℕ->List α->Prop,P 0 [y]->
  (∀{s xs zs},List.Perm xs zs->P s xs->P s zs)->
  (∀{s a r} (neg save:Bool),P s ((if neg then inv a else a)::qk save a r)->
   P (s+1) (a::r))->
  (∀{s a b r} (c ka kb:Bool),
   P s ((if c then meet a b else join a b)::qk ka a (qk kb b r))->
   P (s+1) (a::b::r))->P t ws
lemma Run.done {α inv meet join y} : @Run α inv meet join y 0 [y]:=fun _ d _ _ _=>d
lemma Run.perm {α inv meet join y s xs zs} (p:List.Perm xs zs)
  (h : @Run α inv meet join y s xs):Run inv meet join y s zs:=
 fun P d q u b=>q p (h P d q u b)
lemma Run.one {α inv meet join y s a r} (neg save:Bool)
 (h : @Run α inv meet join y s ((if neg then inv a else a)::qk save a r)) :
 Run inv meet join y (s+1) (a::r):=fun P d q u b=>u neg save (h P d q u b)
lemma Run.two {α inv meet join y s a b r} (c ka kb:Bool)
 (h : @Run α inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))) :
 Run inv meet join y (s+1) (a::b::r):=fun P d q u v=>v c ka kb (h P d q u v)
lemma Run.fold {α inv meet join y} {P:∀t ws,@Run α inv meet join y t ws->Prop}
  (done:P 0 [y] Run.done)
  (perm:∀{s xs zs} (hp:List.Perm xs zs) (h:Run inv meet join y s xs),
   P s xs h->P s zs (Run.perm hp h))
  (one:∀{s a r} (neg save:Bool)
   (h:Run inv meet join y s ((if neg then inv a else a)::qk save a r)),
   P _ _ h->P _ _ (Run.one neg save h))
  (two:∀{s a b r} (c ka kb:Bool)
   (h:Run inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))),
   P _ _ h->P _ _ (Run.two c ka kb h))
  {t ws} (h:Run inv meet join y t ws):P t ws h:=by
 have hex:=h (fun s xs=> ∃h':Run inv meet join y s xs,P s xs h')
  ⟨Run.done,done⟩
  (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
  (fun n k ⟨h',ih⟩=>⟨Run.one n k h',one n k h' ih⟩)
  (fun c a b ⟨h',ih⟩=>⟨Run.two c a b h',two c a b h' ih⟩)
 exact hex.elim fun _ hp=>hp
lemma wd {α β:Type} (e : α->β) (b:Bool) (x : α) (xs:List α) :
 (qk b x xs).map e=qk b (e x) (xs.map e):=by cases b<;>simp [qk]
lemma wa {α:Type} (b:Bool) (x a : α) (xs:List α) :
 a∈qk b x xs↔(b=true/\a=x)\/a∈xs:=by cases b<;>simp [qk]
lemma q36 {α:Type} (b:Bool) (x : α) (xs:List α) (h:xs.Nodup) (hx:x∉xs) :
  (qk b x xs).Nodup:=by
 cases b
 . simpa [qk] using h
 . simpa [qk] using And.intro hx h
lemma Run.map {α β:Type} (e : α->β) {inv : α->α} {meet join : α->α->α}
  {inv' : β->β} {meet' join' : β->β->β}
  (hi:∀a,e (inv a)=inv' (e a)) (hm:∀a b,e (meet a b)=meet' (e a) (e b))
  (hj:∀a b,e (join a b)=join' (e a) (e b))
  {y : α} {s : ℕ} {ws:List α} (h:Run inv meet join y s ws) :
  Run inv' meet' join' (e y) s (ws.map e):=by
 induction h using Run.fold with
 | done=>exact Run.done
 | perm hp _ ih=>exact Run.perm (hp.map e) ih
 | @one s a rest neg save _ ih=>
  have e1:((if neg then inv a else a)::qk save a rest).map e
    =(if neg then inv' (e a) else e a)::qk save (e a) (rest.map e):=by
   cases neg<;>simp [wd,hi]
  rw [e1] at ih
  exact Run.one neg save ih
 | @two s a b rest conj ka kb _ ih=>
  have e1:((if conj then meet a b else join a b)::qk ka a (qk kb b rest)).map e
    =(if conj then meet' (e a) (e b) else join' (e a) (e b))
     :: qk ka (e a) (qk kb (e b) (rest.map e)):=by
   cases conj<;>simp [wd,hm,hj]
  rw [e1] at ih
  exact Run.two conj ka kb ih
def wn (n : ℕ) (gs:List Gate) (o a : ℕ):Prop:=
 ∀P : ℕ->Prop,P o->
  (∀q g,gs[q]?=some g->P (n+q)->∀u∈g.inputs,P u)->P a
lemma q34 (n : ℕ) (gs:List Gate) (o : ℕ):wn n gs o o:=
 fun _ ho _=>ho
lemma q33 {n : ℕ} {gs:List Gate} {o q u : ℕ} {g:Gate}
  (hq:gs[q]?=some g) (hr:wn n gs o (n+q)) (hu:u∈g.inputs) :
  wn n gs o u:=
 fun P ho hs=>hs q g hq (hr P ho hs) u hu
lemma q66 {n : ℕ} {gs:List Gate} {o a : ℕ} (h:wn n gs o a) :
  a=o\/∃q g,gs[q]?=some g/\a∈g.inputs/\wn n gs o (n+q):=by
 apply h (fun x=>x=o\/∃q g,gs[q]?=some g/\x∈g.inputs/\wn n gs o (n+q))
 . exact Or.inl rfl
 ·
  intro q g hq hP u hu
  refine Or.inr ⟨q,g,hq,hu,?_⟩
  rcases hP with rfl | ⟨q',g',hq',Gc,hr'⟩
  . exact q34 n gs (n+q)
  . exact q33 hq' hr' Gc
def q11 (n : ℕ) (gs:List Gate) (o p a : ℕ):Prop:=
 a=o\/∃q,p<=q/\∃g,gs[q]?=some g/\a∈g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def AD (gs:List Gate) (n o p : ℕ):List ℕ:=
 (List.range (n+p)).filter (fun a=>decide (q11 n gs o p a))
lemma qw (gs:List Gate) (n o p a : ℕ) :
  a∈AD gs n o p↔a<n+p/\q11 n gs o p a:=by
 simp [AD]
lemma vy (gs:List Gate) (n o p : ℕ):(AD gs n o p).Nodup:=
 List.Nodup.filter _ List.nodup_range
abbrev BE {n : ℕ}:BFn n->BFn n:=fun a x=> !a x
abbrev AU {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x=>a x&&b x
abbrev AV {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x=>a x||b x
lemma q73 (n : ℕ) (gs:List Gate) (o : ℕ) (hcl:yq n gs)
  (p : ℕ) (g:Gate) (hg:gs[p]?=some g) (hr:wn n gs o (n+p)) (a : ℕ) :
  a∈AD gs n o (p+1)↔
   a=n+p\/(a∈AD gs n o p/\(a∈g.inputs->q11 n gs o (p+1) a)):=by
 rw [qw,qw]
 constructor
 ·
  rintro ⟨hlt,hl⟩
  by_cases ha:a=n+p
  . exact Or.inl ha
  ·
   refine Or.inr ⟨⟨by omega,?_⟩,fun _=>hl⟩
   rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
   . exact Or.inl h
   . exact Or.inr ⟨q,by omega,g',hg',hin,hrq⟩
 ·
  rintro (rfl | ⟨⟨hlt,hl⟩,himp⟩)
  ·
   refine ⟨by omega,?_⟩
   rcases q66 hr with h | ⟨q,g',hg',hin,hrq⟩
   . exact Or.inl h
   ·
    refine Or.inr ⟨q,?_,g',hg',hin,hrq⟩
    have:=j2 (hcl q g' hg') _ hin
    omega
  ·
   refine ⟨by omega,?_⟩
   rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
   . exact Or.inl h
   ·
    by_cases hqp:q=p
    ·
     subst hqp
     rw [hg] at hg'
     cases hg'
     exact himp hin
    . exact Or.inr ⟨q,by omega,g',hg',hin,hrq⟩
def gfn {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)):BFn n:=
 fun x=>A.any (fun a=>x a)||E.any (fun e=>x e.1&&x e.2)
def j9 {α:Type} [BEq α]:List α->List α->List α
 | [],acc=>acc.reverse
 | a::t,acc=>if acc.contains a then j9 t acc else j9 t (a::acc)
def q206 {α:Type} [BEq α] (l:List α):List α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀(l acc:List α) (x : α),
  x∈j9 l acc↔x∈l\/x∈acc
 | [],acc,x=>by simp [j9]
 | a::t,acc,x=>by
  simp only [j9]
  by_cases h:acc.contains a=true
  ·
   simp only [h,↓reduceIte,ww,lMM]
   have ha:a∈acc:=by simpa using h
   constructor
   ·
    rintro (ht | Cc)
    . exact Or.inl (Or.inr ht)
    . exact Or.inr Cc
   ·
    rintro ((rfl | ht) | Cc)
    . exact Or.inr ha
    . exact Or.inl ht
    . exact Or.inr Cc
  ·
   simp only [h,bFT,↓reduceIte,ww,lMM]
   tauto
lemma q23 {α:Type} [DecidableEq α] (l:List α) (x : α) :
  x∈q206 l↔x∈l:=by
 simpa [q206] using ww l [] x
def EV {n : ℕ} (A:List (Fin n)) (p:Fin n):List (Fin n):=
 A.filter (·!=p)
def CA {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n):=
 E.filter (fun e=>e.1!=p&&e.2!=p)
def nbrs {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n):=
 E.filterMap (fun e=>if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def Ce {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n):=
 q206 (A++nbrs E p)
def EW {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n):=
 let A1:=Ce A E p
 E.filter (fun e=>e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def By {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):Bool:=
 A.contains p||
  (E.all (fun e=>e.1!=e.2)&&
   E.any (fun e=>(e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def EI {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k)) (π:Fin n->Fin k):Bool:=
 E.all (fun e=>Eb.any (fun e' =>(π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))&&
 Eb.all (fun e' =>E.any (fun e=>(π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma q176 {n : ℕ} (A:List (Fin n)) (hnd:A.Nodup) :
  ∀s : ℕ,HasCircuitSize n (gfn A []) s->A.length-1<=s:=by
 intro s h
 have hd:=q117 n (gfn A []) A.toFinset (by
  intro i hi
  have hiA:i∈A:=List.mem_toFinset.1 hi
  refine ⟨fun _=>false,?_⟩
  have h0:gfn A [] (fun _=>false)=false:=by simp [gfn]
  have h1:gfn A [] (Function.update (fun _=>false) i true)=true:=by
   simp only [gfn,List.any_nil,Bool.or_false,lAN]
   exact ⟨i,hiA,by simp⟩
  simpa [h0,h1]) s h
 rw [List.toFinset_card_of_nodup hnd] at hd
 omega
lemma q99 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n))
  (h:(!A.isEmpty||!E.isEmpty)=true) :
  ∃x y:Fin n->Bool,gfn A E x≠gfn A E y:=by
 refine ⟨fun _=>false,fun _=>true,?_⟩
 have h0:gfn A E (fun _=>false)=false:=by simp [gfn]
 have h1:gfn A E (fun _=>true)=true:=by
  cases A with
  | cons a t=>simp [gfn]
  | nil=>
   cases E with
   | nil=>simp at h
   | cons e t=>simp [gfn]
 rw [h0,h1];decide
lemma q154 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
  (h:By A E p=true) :
  ∃x:Fin n->Bool,gfn A E (Function.update x p (!x p))≠gfn A E x:=by
 simp only [By,bOT,bAT,List.contains_eq_mem,decide_eq_true_eq,
  lAL,lAN,bne_iff_ne,beq_iff_eq,bNT,
  decide_eq_false_iff_not] at h
 rcases h with hpA | ⟨CG,⟨e,heE,⟨rfl,hqA⟩ | ⟨rfl,hqA⟩⟩⟩
 ·
  refine ⟨fun _=>false,?_⟩
  have h0:gfn A E (fun _=>false)=false:=by simp [gfn]
  have h1:gfn A E (Function.update (fun _=>false) p true)=true:=by
   simp only [gfn,bOT,lAN]
   exact Or.inl ⟨p,hpA,by simp⟩
  simpa [h0,h1]
 ·
  have hne:e.1≠e.2:=CG e heE
  refine ⟨fun i=>decide (i=e.2),?_⟩
  have h0:gfn A E (fun i=>decide (i=e.2))=false:=by
   simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
   refine ⟨fun a ha hEq=>hqA (hEq ▸ ha),fun e' he' => ?_⟩
   intro ⟨h1,h2⟩
   exact CG e' he' (h1.trans h2.symm)
  have h1:gfn A E (Function.update (fun i=>decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
   simp only [gfn,bOT,lAN,bAT]
   refine Or.inr ⟨e,heE,?_,?_⟩
   . simp [hne]
   . simp [fUN (Ne.symm hne)]
  rw [h0,h1];decide
 ·
  have hne:e.1≠e.2:=CG e heE
  refine ⟨fun i=>decide (i=e.1),?_⟩
  have h0:gfn A E (fun i=>decide (i=e.1))=false:=by
   simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
   refine ⟨fun a ha hEq=>hqA (hEq ▸ ha),fun e' he' => ?_⟩
   intro ⟨h1,h2⟩
   exact CG e' he' (h1.trans h2.symm)
  have h1:gfn A E (Function.update (fun i=>decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
   simp only [gfn,bOT,lAN,bAT]
   refine Or.inr ⟨e,heE,?_,?_⟩
   . simp [fUN hne]
   . simp [Ne.symm hne]
  rw [h0,h1];decide
lemma zo {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n) :
  (fun x=>gfn A E (Function.update x p false))=gfn (EV A p) (CA E p):=by
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,EV,CA,bOT,lAN,List.mem_filter,
  bAT,bne_iff_ne]
 constructor
 ·
  rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
  ·
   by_cases hap:a=p
   . subst hap;simp at hxa
   . exact Or.inl ⟨a,⟨ha,hap⟩,by simpa [fUN hap] using hxa⟩
  ·
   by_cases h1p:e.1=p
   . rw [h1p,fUS] at h1;cases h1
   ·
    by_cases h2p:e.2=p
    . rw [h2p,fUS] at h2;cases h2
    ·
     exact Or.inr ⟨e,⟨he,h1p,h2p⟩,
      by simpa [fUN h1p] using h1,
      by simpa [fUN h2p] using h2⟩
 ·
  rintro (⟨a,⟨ha,hap⟩,hxa⟩ | ⟨e,⟨he,h1p,h2p⟩,h1,h2⟩)
  . exact Or.inl ⟨a,ha,by simpa [fUN hap] using hxa⟩
  ·
   exact Or.inr ⟨e,he,
    by simpa [fUN h1p] using h1,
    by simpa [fUN h2p] using h2⟩
lemma q109 {n : ℕ} (E:List (Fin n × Fin n)) (p q:Fin n) :
  q∈nbrs E p↔ ∃e∈E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only [nbrs,List.mem_filterMap,beq_iff_eq]
 constructor
 ·
  rintro ⟨e,he,h⟩
  split_ifs at h with h1 h2
  . cases h;exact ⟨e,he,Or.inl ⟨h1,rfl⟩⟩
  . cases h;exact ⟨e,he,Or.inr ⟨h1,h2,rfl⟩⟩
 ·
  rintro ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2,h3⟩⟩
  . exact ⟨e,he,by rw [if_pos h1,h2]⟩
  . exact ⟨e,he,by rw [if_neg h1,if_pos h2,h3]⟩
lemma kx {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
  (hpA : !A.contains p=true) (CG:E.all (fun e=>e.1!=e.2)=true) :
  (fun x=>gfn A E (Function.update x p true))=gfn (Ce A E p) (EW A E p):=by
 have Jt:p∉A:=by simpa [List.contains_eq_mem] using hpA
 have hne:∀e∈E,e.1≠e.2:=by simpa [lAL,bne_iff_ne] using CG
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,EW,bOT,lAN,bAT,List.mem_filter,
  bne_iff_ne,bNT,List.contains_eq_mem,decide_eq_false_iff_not]
 constructor
 ·
  rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
  ·
   have hap:a≠p:=fun h=>Jt (h ▸ ha)
   refine Or.inl ⟨a,?_,by simpa [fUN hap] using hxa⟩
   rw [Ce,q23];exact List.mem_append_left _ ha
  ·
   by_cases h1p:e.1=p
   ·
    have h2p:e.2≠p:=fun h=>hne e he (h1p.trans h.symm)
    refine Or.inl ⟨e.2,?_,by simpa [fUN h2p] using h2⟩
    rw [Ce,q23];exact List.mem_append_right _ ((q109 E p e.2).2 ⟨e,he,Or.inl ⟨h1p,rfl⟩⟩)
   ·
    by_cases h2p:e.2=p
    ·
     refine Or.inl ⟨e.1,?_,by simpa [fUN h1p] using h1⟩
     rw [Ce,q23];exact List.mem_append_right _ ((q109 E p e.1).2 ⟨e,he,Or.inr ⟨h1p,h2p,rfl⟩⟩)
    ·
     have hx1:x e.1=true:=by simpa [fUN h1p] using h1
     have hx2:x e.2=true:=by simpa [fUN h2p] using h2
     by_cases m1:e.1∈Ce A E p
     . exact Or.inl ⟨e.1,m1,hx1⟩
     ·
      by_cases m2:e.2∈Ce A E p
      . exact Or.inl ⟨e.2,m2,hx2⟩
      . exact Or.inr ⟨e,⟨he,⟨⟨h1p,h2p⟩,m1⟩,m2⟩,hx1,hx2⟩
 ·
  rintro (⟨a,ha,hxa⟩ | ⟨e,⟨he,⟨⟨h1p,h2p⟩,_⟩,_⟩,hx1,hx2⟩)
  ·
   rw [Ce,q23,List.mem_append] at ha
   rcases ha with haA | han
   ·
    have hap:a≠p:=fun h=>Jt (h ▸ haA)
    exact Or.inl ⟨a,haA,by simpa [fUN hap] using hxa⟩
   ·
    obtain ⟨e,he,⟨h1,rfl⟩ | ⟨h1,h2,rfl⟩⟩:=(q109 E p a).1 han
    ·
     have h2p:e.2≠p:=fun h=>hne e he (h1.trans h.symm)
     exact Or.inr ⟨e,he,by simp [h1],by simpa [fUN h2p] using hxa⟩
    . exact Or.inr ⟨e,he,by simpa [fUN h1] using hxa,by simp [h2]⟩
  ·
   exact Or.inr ⟨e,he,
    by simpa [fUN h1p] using hx1,
    by simpa [fUN h2p] using hx2⟩
lemma q190 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (Ay:By A E p=true)
  (hA:A'=EV A p) (hE:E'=CA E p)
  (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
  (ih:∀s,HasCircuitSize (n+1) (gfn A' E') s->k<=s) :
  ∀s,HasCircuitSize (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have Cz:(fun x=>gfn A E (Function.update x p false))=gfn A' E':=by
  rw [hA,hE];exact zo A E p
 have Ds:∃x y,gfn A E (Function.update x p false)≠gfn A E (Function.update y p false):=by
  obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
  exact ⟨x,y,by simpa [congrFun Cz] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p false s (q154 A E p Ay) Ds h
 rw [Cz] at h'
 have:=ih s' h'
 omega
lemma q189 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (Ay:By A E p=true)
  (hpA : !A.contains p=true) (CG:E.all (fun e=>e.1!=e.2)=true)
  (hA:A'=Ce A E p) (hE:E'=EW A E p)
  (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
  (ih:∀s,HasCircuitSize (n+1) (gfn A' E') s->k<=s) :
  ∀s,HasCircuitSize (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have Cz:(fun x=>gfn A E (Function.update x p true))=gfn A' E':=by
  rw [hA,hE];exact kx A E p hpA CG
 have Ds:∃x y,gfn A E (Function.update x p true)≠gfn A E (Function.update y p true):=by
  obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
  exact ⟨x,y,by simpa [congrFun Cz] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p true s (q154 A E p Ay) Ds h
 rw [Cz] at h'
 have:=ih s' h'
 omega
lemma q155 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
  (p:Fin (n+1))
  (A0:List (Fin (n+1))) (E0:List (Fin (n+1) × Fin (n+1)))
  (A1:List (Fin (n+1))) (E1:List (Fin (n+1) × Fin (n+1))) (k : ℕ)
  (Ay:By A E p=true)
  (hpA : !A.contains p=true) (CG:E.all (fun e=>e.1!=e.2)=true)
  (hA0:A0=EV A p) (hE0:E0=CA E p)
  (hA1:A1=Ce A E p) (hE1:E1=EW A E p)
  (FA:(!A0.isEmpty||!E0.isEmpty)=true)
  (Ko:(!A1.isEmpty||!E1.isEmpty)=true)
  (ih0:∀s,HasCircuitSize (n+1) (gfn A0 E0) s->k<=s)
  (ih1:∀s,HasCircuitSize (n+1) (gfn A1 E1) s->k<=s) :
  ∀s,HasCircuitSize (n+1) (gfn A E) s->k+2<=s:=by
 intro s h
 have Ju:(fun x=>gfn A E (Function.update x p false))=gfn A0 E0:=by
  rw [hA0,hE0];exact zo A E p
 have Jv:(fun x=>gfn A E (Function.update x p true))=gfn A1 E1:=by
  rw [hA1,hE1];exact kx A E p hpA CG
 have hnc:∀b:Bool,∃x y,gfn A E (Function.update x p b)≠gfn A E (Function.update y p b):=by
  intro b
  cases b with
  | false=>
   obtain ⟨x,y,hxy⟩:=q99 A0 E0 FA
   exact ⟨x,y,by simpa [congrFun Ju] using hxy⟩
  | true=>
   obtain ⟨x,y,hxy⟩:=q99 A1 E1 Ko
   exact ⟨x,y,by simpa [congrFun Jv] using hxy⟩
 obtain ⟨b,s',hs',h'⟩:=q141 n (gfn A E) p s (q154 A E p Ay) hnc h
 cases b with
 | false=>rw [Ju] at h';have:=ih0 s' h';omega
 | true=>rw [Jv] at h';have:=ih1 s' h';omega
lemma q204 {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
  (π:Fin n->Fin k) (Hs:EI E Eb π=true) :
  (fun y:Fin k->Bool=>gfn [] E (y ∘ π))=gfn [] Eb:=by
 simp only [EI,bAT,lAL,lAN,
  bOT,beq_iff_eq] at Hs
 obtain ⟨h1,h2⟩:=Hs
 funext y
 apply Bool.eq_iff_iff.2
 simp only [gfn,List.any_nil,Bool.false_or,lAN,bAT,Function.comp_apply]
 constructor
 ·
  rintro ⟨e,he,hy1,hy2⟩
  obtain ⟨e',he',⟨a,b⟩ | ⟨a,b⟩⟩:=h1 e he
  . exact ⟨e',he',a ▸ hy1,b ▸ hy2⟩
  . exact ⟨e',he',b ▸ hy2,a ▸ hy1⟩
 ·
  rintro ⟨e',he',hy1,hy2⟩
  obtain ⟨e,he,⟨a,b⟩ | ⟨a,b⟩⟩:=h2 e' he'
  . exact ⟨e,he,a.symm ▸ hy1,b.symm ▸ hy2⟩
  . exact ⟨e,he,a.symm ▸ hy2,b.symm ▸ hy1⟩
lemma q191 {n k val : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
  (π:Fin n->Fin k) (Hs:EI E Eb π=true)
  (hb:∀s : ℕ,HasCircuitSize k (gfn [] Eb) s->val<=s) :
  ∀s : ℕ,HasCircuitSize n (gfn [] E) s->val<=s:=by
 intro s h
 have h':=yn π (gfn [] E) s h
 rw [q204 E Eb π Hs] at h'
 exact hb s h'
lemma q202 {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
  xs.length<=s+1:=by
 induction h using Run.fold with
 | done=>simp
 | perm hp _ ih=>rwa [←hp.length_eq]
 | one neg save h ih=>cases save<;>simp_all [qk]<;>omega
 | two conj ka kb h ih=>cases ka<;>cases kb<;>simp_all [qk]<;>omega
lemma q101 {m : ℕ} {g:Gate} (h:q161 m g):NOk g:=by
 rcases h with ⟨hop,j,_,hin⟩ | ⟨hop,j,k,_,_,hin⟩
 . exact ⟨⟨by simp [hop],by simp [hin]⟩,fun _=>by simp [hin]⟩
 ·
  refine ⟨⟨?_,by simp [hin]⟩,fun ER=> ?_⟩
  . rcases hop with h1 | h1<;>simp [h1]
  . rcases hop with h1 | h1<;>rw [h1] at ER<;>cases ER
lemma ja {n : ℕ} {gs:List Gate} (h:yq n gs):∀g∈gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp,rfl⟩:=List.getElem_of_mem hg
 exact q101 (h p gs[p] (List.getElem?_eq_getElem hp))
lemma q157 {n : ℕ} {gs:List Gate} (h:yq n gs) (p : ℕ):yq n (gs.take p):=by
 intro q g hq
 have hlt:q<(gs.take p).length:=(List.getElem?_eq_some_iff.1 hq).1
 have hqp:q<p:=by simp at hlt;omega
 rw [List.getElem?_take_of_lt hqp] at hq
 exact h q g hq
def KE (R : ℕ->Prop) (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop:=
 acc.1.length=w.length/\
 (∀i : ℕ,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)))/\
 (∀i : ℕ,R i->ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false)
lemma q175 (R : ℕ->Prop) (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
  ∀(w:List Bool) (acc:List Stat × List Gate),(∀g∈gs,Ok g)->
   (∀q g,gs[q]?=some g->R (acc.1.length+q)->∀a∈g.inputs,R a)->
   KE R n y w acc->
   KE R n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=>intro w acc _ _ h;exact h
 | cons g gs ih=>
  intro w acc hok hR h
  apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n acc g)
   (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
  ·
   intro q g' hq hRq a ha
   have AM:(qa n acc g).1.length=acc.1.length+1:=by simp [qa]
   rw [AM] at hRq
   exact hR (q+1) g' (by simpa using hq) (by simpa [nAA,nAC 1 q] using hRq) a ha
  ·
   obtain ⟨hl,hv,he⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with Fa
   have Dr:=hok g List.mem_cons_self
   have hs:=kn g.op Dr.1 w' ins (by simpa [Fa] using Dr.2)
    (by
     intro s hs
     obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
     rw [lw'];exact hv a)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have CD:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
    rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_,?_⟩
   ·
    intro i
    show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false))
    rw [lLA,←nAA]
    by_cases hil:i=acc.1.length
    . subst hil;rw [z0];exact hs.1
    . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
   ·
    intro i hi
    show ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
    rw [CD]
    by_cases hil:i=acc.1.length
    ·
     subst hil
     rw [z0,hl,z0,hs.2]
     congr 1
     rw [Fa,Fe]
     apply List.map_congr_left
     intro a ha
     exact he a (hR 0 g rfl (by simpa using hi) a ha)
    ·
     rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     rw [ht,jg _ _ _ (by rw [lw'];exact hv i)]
     exact he i hi
lemma y7 (n : ℕ) (f:BFn n) (pre post:List Gate) (g:Gate) (o : ℕ)
  (hcl:yq n (pre++g::post)) (ho:o<n+(pre++g::post).length)
  (hev:∀x,val (pre++g::post) n o x=f x)
  (hnc:∃y y':Fin n->Bool,f y≠f y')
  (st:Stat) (hstV:qn (n+pre.length) st)
  (IC:(∀x,ze (q3 pre (List.ofFn x)) st=val (pre++g::post) n (n+pre.length) x)\/
       ¬ wn n (pre++g::post) o (n+pre.length)) :
  ∃gs' o',yq n gs'/\gs'.length<=pre.length+post.length/\
   o' <n+gs'.length/\∀x,val gs' n o' x=f x:=by
 set gs:=pre++g::post with hgs
 set p:=pre.length with hp
 set acc0:List Stat × List Gate:=(vi (n+p)++[st],pre) with Cq
 set acc:=elim n post acc0 with Cc
 have FB:∀g' ∈post,Ok g':=fun g' hg' =>
  (ja hcl g' (List.mem_append_right _ (List.mem_cons_of_mem _ hg'))).1
 have JM:yq n pre:=by
  have:pre=gs.take p:=by simp [hgs,hp]
  rw [this];exact q157 hcl p
 have hv0:∀i,qn (n+acc0.2.length) (acc0.1.getD i (Sum.inl false)):=by
  intro i
  simp only [Cq,hp]
  by_cases hip:i=n+pre.length
  . subst hip;rw [z2 _ _ _ _ (by simp [vi])];exact hstV
  ·
   rw [q8 _ _ _ _ (by simp [vi];omega)]
   by_cases hlt:i<n+pre.length
   . simp [vi,hlt,qn]
   . rw [lGD _ _ (by simp [vi];omega)];trivial
 have Bk:yq n acc.2:=q100 n post acc0 FB hv0 JM
 have HU:acc.2.length<=pre.length+post.length:=by
  simpa [Cc,Cq] using q29 n post acc0
 have EB:∀x:Fin n->Bool,
   qn (n+acc.2.length) (acc.1.getD o (Sum.inl false))/\
   ze (q3 acc.2 (List.ofFn x)) (acc.1.getD o (Sum.inl false))=f x:=by
  intro x
  have Bu:q3 gs (List.ofFn x)=q3 post (q3 (pre++[g]) (List.ofFn x)):=by
   have:gs=(pre++[g])++post:=by simp [hgs]
   rw [this,zd]
  have hl1:(q3 (pre++[g]) (List.ofFn x)).length=n+p+1:=by
   rw [qu];simp [hp];omega
  have Hc:∀i<n+p,(q3 (pre++[g]) (List.ofFn x)).getD i false=
    (q3 pre (List.ofFn x)).getD i false:=by
   intro i hi
   rw [zd,ve _ _ _ (by rw [qu];simp;omega)]
  rcases IC with JZ | LX
  ·
   have IJ:Inv n (List.ofFn x) (q3 (pre++[g]) (List.ofFn x)) acc0:=by
    refine ⟨by simp [Cq,vi,hl1],?_⟩
    intro i
    refine ⟨hv0 i,?_⟩
    simp only [Cq]
    by_cases hip:i=n+p
    ·
     subst hip
     rw [z2 _ _ _ _ (by simp [vi])]
     have h1:=JZ x
     unfold val at h1
     rw [Bu,ve _ _ _ (by omega)] at h1
     exact h1
    ·
     rw [q8 _ _ _ _ (by simp [vi];omega)]
     by_cases hlt:i<n+p
     ·
      simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
        Option.getD_some,ze]
      exact (Hc i hlt).symm
     ·
      rw [lGD _ _ (by simp [vi];omega),
         lGD _ _ (by omega)];rfl
   have Cz:=j7 n (List.ofFn x) (by simp) post _ acc0 FB IJ
   rw [←Bu] at Cz
   have h1:=Cz.2 o
   exact ⟨h1.1,h1.2.trans (hev x)⟩
  ·
   have IJ:KE (wn n gs o) n (List.ofFn x) (q3 (pre++[g]) (List.ofFn x)) acc0:=by
    refine ⟨by simp [Cq,vi,hl1],hv0,?_⟩
    intro i hi
    simp only [Cq]
    have hne:i≠n+p:=fun e=>LX (e ▸ hi)
    rw [q8 _ _ _ _ (by simp [vi];omega)]
    by_cases hlt:i<n+p
    ·
     simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
      Option.getD_some,ze]
     exact (Hc i hlt).symm
    ·
     rw [lGD _ _ (by simp [vi];omega),
        lGD _ _ (by omega)];rfl
   have hR:∀q g',post[q]?=some g'->wn n gs o (acc0.1.length+q)->∀a∈g'.inputs,wn n gs o a:=by
    intro q g' hq hRq a ha
    have Ke:gs[p+1+q]?=some g':=by
     have:gs=(pre++[g])++post:=by simp [hgs]
     rw [this,List.getElem?_append_right (by simp [hp])]
     simpa [hp,Nat.add_sub_cancel_left] using hq
    have IT:acc0.1.length=n+p+1:=by simp [Cq,vi]
    rw [IT] at hRq
    exact q33 Ke (by simpa [nAA] using hRq) ha
   have Cz:=q175 (wn n gs o) n (List.ofFn x) (by simp) post _ acc0 FB hR IJ
   rw [←Bu] at Cz
   exact ⟨Cz.2.1 o,(Cz.2.2 o (q34 n gs o)).trans (hev x)⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  have e1:=(EB y).2
  have e2:=(EB y').2
  rw [hst] at e1 e2
  exact e1.symm.trans e2
 | inr j=>
  obtain ⟨y,_,_⟩:=hnc
  have hj:=(EB y).1
  rw [hst] at hj
  refine ⟨acc.2,j,Bk,HU,hj,?_⟩
  intro x
  have e:=(EB x).2
  rw [hst] at e
  exact e
structure MinClean (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ):Prop where
 hcl:yq n gs
 ho:o<n+gs.length
 hev:∀x,val gs n o x=f x
 Ks:∀p<gs.length,wn n gs o (n+p)
 JO:∀p<gs.length,∀c:Bool,val gs n (n+p)≠fun _=>c
 HX:∀p<gs.length,∀u<n+p,val gs n (n+p)≠val gs n u
open Classical in
lemma q56 (n : ℕ) (f:BFn n) (s : ℕ)
  (hnc:∃y y':Fin n->Bool,f y≠f y') (h:HasCircuitSize n f s) :
  ∃gs o,MinClean n f gs o/\gs.length<=s:=by
 have hex:∃k,∃gs o,yq n gs/\gs.length=k/\o<n+gs.length/\∀x,val gs n o x=f x:=by
  obtain ⟨gs,o,hcl,AM,ho,hev⟩:=q48 n f s hnc h
  exact ⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find hex with hk
 obtain ⟨gs,o,hcl,AM,ho,hev⟩:=Nat.find_spec hex
 have hle:k<=s:=by
  obtain ⟨gs0,o0,hcl0,IT,ho0,hev0⟩:=q48 n f s hnc h
  exact le_trans (Nat.find_min' hex ⟨gs0,o0,hcl0,rfl,ho0,hev0⟩) IT
 have Cx:∀gs' o',yq n gs'->o' <n+gs'.length->(∀x,val gs' n o' x=f x)->gs.length<=gs'.length:=by
  intro gs' o' Bk ho' Gp
  rw [AM]
  exact Nat.find_min' hex ⟨gs',o',Bk,rfl,ho',Gp⟩
 refine ⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 ·
  intro p hp
  by_contra hnr
  obtain ⟨g0,hg0⟩:∃g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
  subst hpl;subst hgs
  obtain ⟨gs',o',Bk,HU,ho',Gp⟩:=
   y7 n f pre post g0 o hcl ho hev hnc (Sum.inl false) trivial (Or.inr hnr)
  have:=Cx gs' o' Bk ho' Gp
  simp at this;omega
 ·
  intro p hp c heqc
  obtain ⟨g0,hg0⟩:∃g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
  subst hpl;subst hgs
  obtain ⟨gs',o',Bk,HU,ho',Gp⟩:=
   y7 n f pre post g0 o hcl ho hev hnc (Sum.inl c) trivial
    (Or.inl fun x=>by rw [heqc];rfl)
  have:=Cx gs' o' Bk ho' Gp
  simp at this;omega
 ·
  intro p hp u hu hequ
  obtain ⟨g0,hg0⟩:∃g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
  subst hpl;subst hgs
  obtain ⟨gs',o',Bk,HU,ho',Gp⟩:=
   y7 n f pre post g0 o hcl ho hev hnc (Sum.inr u) hu
    (Or.inl fun x=>by
     rw [hequ];unfold val
     rw [zd,ve _ _ _ (by rw [qu];simp;omega)];rfl)
  have:=Cx gs' o' Bk ho' Gp
  simp at this;omega
def wf (n : ℕ) (v:Fin n):List Stat:=
 List.ofFn fun i:Fin n=>if i=v then Sum.inl false else Sum.inr (i : ℕ)
lemma q139 (n : ℕ) (v:Fin n) (x:Fin n->Bool) :
  Inv n (List.ofFn x) (List.ofFn (Function.update x v false)) (wf n v,[]):=by
 refine ⟨by simp [wf],?_⟩
 intro i
 by_cases hlt:i<n
 ·
  by_cases hiv:(⟨i,hlt⟩:Fin n)=v
  . subst hiv;simp [wf,hlt,qn,ze]
  . simp [wf,hlt,hiv,qn,ze,q3,fUN hiv]
 ·
  rw [lGD _ _ (by simp [wf];omega),
   lGD _ _ (by simp;omega)]
  exact ⟨trivial,rfl⟩
lemma wz (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (v:Fin n) (B : ℕ)
  (hcl:yq n gs) (hev:∀x,val gs n o x=f x)
  (FA:∃x y:Fin n->Bool,f (Function.update x v false)≠f (Function.update y v false))
  (hlb:∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->B<=s') :
  (∀c,(elim n gs (wf n v,[])).1.getD o (Sum.inl false)≠Sum.inl c)/\
  B<=(elim n gs (wf n v,[])).2.length:=by
 set acc:=elim n gs (wf n v,[]) with Cc
 have Bp:∀x,Inv n (List.ofFn x) (q3 gs (List.ofFn (Function.update x v false))) acc:=
  fun x=>j7 n _ (by simp) gs _ _ (fun g hg=>(ja hcl g hg).1) (q139 n v x)
 have Ae:∀x,ze (q3 acc.2 (List.ofFn x)) (acc.1.getD o (Sum.inl false))
   =f (Function.update x v false):=fun x=>((Bp x).2 o).2.trans (hev _)
 have hno:∀c,acc.1.getD o (Sum.inl false)≠Sum.inl c:=by
  intro c hc
  obtain ⟨x,y,hne⟩:=FA
  apply hne
  rw [←Ae x,←Ae y,hc];rfl
 refine ⟨hno,?_⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c=>exact absurd hst (hno c)
 | inr j=>
  apply hlb acc.2.length
  refine ⟨⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
  intro x;have:=Ae x;rw [hst] at this;exact this
lemma k3 (n u w : ℕ) (gs:List Gate):∀acc:List Stat × List Gate,
  (∀g∈gs,NOk g)->u<acc.1.length->w<acc.1.length->
  (∃cu,acc.1.getD u (Sum.inl false)=Sum.inl cu)->
  (∃cw,acc.1.getD w (Sum.inl false)=Sum.inl cw)->
  (∃g₁∈gs,u∈g₁.inputs)->
  (∃g₂∈gs,w∈g₂.inputs)->
  (∀g∈gs,¬ (u∈g.inputs/\w∈g.inputs))->
  (elim n gs acc).2.length+2<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _ _ _ h1 _ _;obtain ⟨g,hg,_⟩:=h1;simp at hg
 | cons g gs ih=>
  intro acc hok hu hw hcu hcw hg1 hg2 Fp
  rw [k4,lLC]
  have hgn:NOk g:=hok g List.mem_cons_self
  have Kd:∀g' ∈gs,NOk g':=fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg')
  by_cases hug:u∈g.inputs
  ·
   have hwg:w∉g.inputs:=fun h=>Fp g List.mem_cons_self ⟨hug,h⟩
   obtain ⟨cu,hcu⟩:=hcu
   have h0:=vs n acc g hgn u hug cu hcu
   have Kb:∃g' ∈gs,w∈g'.inputs:=by
    obtain ⟨g',hg',hw'⟩:=hg2
    rcases List.mem_cons.1 hg' with rfl | Bd
    . exact absurd hw' hwg
    . exact ⟨g',Bd,hw'⟩
   have h1:=zt n w gs (qa n acc g) Kd (by simp [qa];omega)
    (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
    Kb
   omega
  ·
   by_cases hwg:w∈g.inputs
   ·
    obtain ⟨cw,hcw⟩:=hcw
    have h0:=vs n acc g hgn w hwg cw hcw
    have Ka:∃g' ∈gs,u∈g'.inputs:=by
     obtain ⟨g',hg',hu'⟩:=hg1
     rcases List.mem_cons.1 hg' with rfl | Bd
     . exact absurd hu' hug
     . exact ⟨g',Bd,hu'⟩
    have h1:=zt n u gs (qa n acc g) Kd (by simp [qa];omega)
     (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
     Ka
    omega
   ·
    have Ka:∃g' ∈gs,u∈g'.inputs:=by
     obtain ⟨g',hg',hu'⟩:=hg1
     rcases List.mem_cons.1 hg' with rfl | Bd
     . exact absurd hu' hug
     . exact ⟨g',Bd,hu'⟩
    have Kb:∃g' ∈gs,w∈g'.inputs:=by
     obtain ⟨g',hg',hw'⟩:=hg2
     rcases List.mem_cons.1 hg' with rfl | Bd
     . exact absurd hw' hwg
     . exact ⟨g',Bd,hw'⟩
    have h1:=ih (qa n acc g) Kd (by simp [qa];omega) (by simp [qa];omega)
     (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
     (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
     Ka Kb (fun g' hg' =>Fp g' (List.mem_cons_of_mem _ hg'))
    have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1
     omega
    omega
inductive AN {α:Type} (inv : α->α) (meet join : α->α->α) (zero one goal : α) :
  ℕ->List (α × ℕ)->Prop where
 | done (tg : ℕ):AN inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs->
   AN inv meet join zero one goal s xs->
   AN inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Bool) :
   ta≠1->ta≠2->(ta=3->save=false)->
   inv a≠zero->inv a≠one->inv a≠a->(∀x∈r,x.1≠inv a)->
   AN inv meet join zero one goal s
    ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)->
   AN inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Bool) :
   ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false)->
   join a b≠zero->join a b≠one->
   join a b≠a->join a b≠b->(∀x∈r,x.1≠join a b)->
   AN inv meet join zero one goal s
    ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))->
   AN inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Bool) :
   ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false)->
   meet a b≠zero->meet a b≠one->
   meet a b≠a->meet a b≠b->(∀x∈r,x.1≠meet a b)->
   AN inv meet join zero one goal s
    ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))->
   AN inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma AN.toRun {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s : ℕ} {ws:List (α × ℕ)} (h:AN inv meet join zero one goal s ws) :
  Run inv meet join goal s (ws.map Prod.fst):=by
 induction h with
 | done _=>exact Run.done
 | perm hp _ ih=>exact Run.perm (hp.map Prod.fst) ih
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih=>
  have e:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map Prod.fst)
    =(if true then inv a else a)::qk save a (r.map Prod.fst):=by
   cases save<;>simp [qk]
  rw [e] at ih
  exact Run.one true save ih
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
  have e:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map Prod.fst)
    =(if false then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
   cases ka<;>cases kb<;>simp [qk]
  rw [e] at ih
  exact Run.two false ka kb ih
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
  have e:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map Prod.fst)
    =(if true then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
   cases ka<;>cases kb<;>simp [qk]
  rw [e] at ih
  exact Run.two true ka kb ih
lemma AN.len_le {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s : ℕ} {ws:List (α × ℕ)} (h:AN inv meet join zero one goal s ws) :
  ws.length<=s+1:=by
 have:=q202 h.toRun
 simpa using this
lemma AN.map {α β:Type} (e : α->β) (Cu:Function.Injective e)
  {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {inv' : β->β} {meet' join' : β->β->β} {zero' one' goal' : β}
  (h0:e zero=zero') (h1:e one=one') (hg:e goal=goal')
  (hi:∀a,e (inv a)=inv' (e a))
  (hm:∀a b,e (meet a b)=meet' (e a) (e b))
  (hj:∀a b,e (join a b)=join' (e a) (e b))
  {s : ℕ} {ws:List (α × ℕ)} (h:AN inv meet join zero one goal s ws) :
  AN inv' meet' join' zero' one' goal' s (ws.map fun p=>(e p.1,p.2)):=by
 induction h with
 | done tg=>rw [←hg];exact AN.done tg
 | perm hp _ ih=>exact AN.perm (hp.map _) ih
 | @uNot s a ta r save h1t h2t h3t hnz hno hna hnr _ ih=>
  have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p=>(e p.1,p.2))
    =(inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p=>(e p.1,p.2)):=by
   cases save<;>simp [qk,hi]
  rw [e1] at ih
  refine AN.uNot save h1t h2t h3t ?_ ?_ ?_ ?_ ih
  . rw [←hi,←h0];exact fun h=>hnz (Cu h)
  . rw [←hi,←h1];exact fun h=>hno (Cu h)
  . rw [←hi];exact fun h=>hna (Cu h)
  ·
   intro x hx
   obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
   rw [←hi];exact fun h=>hnr y hy (Cu h)
 | @bOr s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih=>
  have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p=>(e p.1,p.2))
    =(join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p=>(e p.1,p.2))):=by
   cases ka<;>cases kb<;>simp [qk,hj]
  rw [e1] at ih
  refine AN.bOr ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
  . rw [←hj,←h0];exact fun h=>hnz (Cu h)
  . rw [←hj,←h1];exact fun h=>hno (Cu h)
  . rw [←hj];exact fun h=>hna (Cu h)
  . rw [←hj];exact fun h=>hnb (Cu h)
  ·
   intro x hx
   obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
   rw [←hj];exact fun h=>hnr y hy (Cu h)
 | @bAnd s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih=>
  have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p=>(e p.1,p.2))
    =(meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p=>(e p.1,p.2))):=by
   cases ka<;>cases kb<;>simp [qk,hm]
  rw [e1] at ih
  refine AN.bAnd ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
  . rw [←hm,←h0];exact fun h=>hnz (Cu h)
  . rw [←hm,←h1];exact fun h=>hno (Cu h)
  . rw [←hm];exact fun h=>hna (Cu h)
  . rw [←hm];exact fun h=>hnb (Cu h)
  ·
   intro x hx
   obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
   rw [←hm];exact fun h=>hnr y hy (Cu h)
def v3 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ):List Stat × List Gate:=
 elim n (gs.take p) (wf n v,[])
lemma vb (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (hp:p<=gs.length) :
  (v3 n gs v p).1.length=n+p:=by
 unfold v3
 rw [q50]
 simp [wf,List.length_take,Nat.min_eq_left hp]
lemma q30 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (g:Gate) (hg:gs[p]?=some g) :
  v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3
 have hlt:p<gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 rw [List.take_succ_eq_append_getElem hlt,hge,jz,k4]
 rfl
lemma zj (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) :
  elim n (gs.drop p) (v3 n gs v p)=elim n gs (wf n v,[]):=by
 unfold v3
 rw [←jz,List.take_append_drop]
def yf (n : ℕ) (gs:List Gate) (f:BFn n) (p a tg : ℕ):Prop:=
 match tg with
 | 0=>True
 | 1=> ∃v:Fin n,
  (∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
  (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false/\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2=> ∃v:Fin n,
  (∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
  (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl true/\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3=> ∃v:Fin n,
  (∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
  (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false/\
  (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+2
 | _=>False
lemma q12 {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ}
  (h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3=>omega
 | _+4=>exact False.elim h
lemma vv {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ} {g:Gate}
  (hg:gs[p]?=some g) (ha:a<n+p) (h:yf n gs f p a tg) :
  yf n gs f (p+1) a tg:=by
 have hlt:p<gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 have GZ:gs.drop p=g::gs.drop (p+1):=by rw [List.drop_eq_getElem_cons hlt,hge]
 have step_aux:∀v c B,
   (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl c->
   (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
   (v3 n gs v (p+1)).1.getD a (Sum.inl false)=Sum.inl c/\
   (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length<=
    (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
  intro v c B Ap hbd
  have Cf:=q30 n gs v p g hg
  have hfl:=vb n gs v p (by omega)
  constructor
  . rw [Cf];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact Ap
  ·
   have heq:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
    rw [zj,zj]
   have IU:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
    rw [Cf];simp only [qa,lLA]
    have:=y2 (qg g.op (n+(v3 n gs v p).2.length)
     (g.inputs.map fun i=>(v3 n gs v p).1.getD i (Sum.inl false))).1
    omega
   have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [GZ];simp
   rw [heq];omega
 match tg with
 | 0=>trivial
 | 1=>obtain ⟨v,hnc,Ap,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 1 Ap hbd⟩
 | 2=>obtain ⟨v,hnc,Ap,hbd⟩:=h;exact ⟨v,hnc,step_aux v true 1 Ap hbd⟩
 | 3=>obtain ⟨v,hnc,Ap,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 2 Ap hbd⟩
 | _+4=>exact False.elim h
lemma zr {n : ℕ} {gs:List Gate} {o p u : ℕ} {f:BFn n} {v:Fin n} {c:Bool}
  (hm:MinClean n f gs o) (hp:p<=gs.length)
  (Ln:u∈AD gs n o p)
  (hnc:∃x y,f (Function.update x v false)≠f (Function.update y v false))
  (KW:(v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c) :
  ∃g' ∈gs.drop p,u∈g'.inputs:=by
 have ⟨hlt,hl⟩:=(qw gs n o p u).1 Ln
 rcases hl with rfl | ⟨q,hq,g',hg',hin,_⟩
 ·
  exfalso
  have hfl:=vb n gs v p hp
  have heq:(elim n gs (wf n v,[])).1.getD u (Sum.inl false)=Sum.inl c:=by
   rw [←zj n gs v p,wy n u _ _ _ (by omega)];exact KW
  have Bp:∀x,Inv n (List.ofFn x) (q3 gs (List.ofFn (Function.update x v false))) (elim n gs (wf n v,[])):=
   fun x=>j7 n _ (by simp) gs _ _ (fun g hg=>(ja hm.hcl g hg).1) (q139 n v x)
  obtain ⟨x,y,hne⟩:=hnc
  apply hne
  have e1:=((Bp x).2 u).2.trans (hm.hev _)
  have e2:=((Bp y).2 u).2.trans (hm.hev _)
  rw [heq] at e1 e2
  exact e1.symm.trans e2
 ·
  have hqlt:q<gs.length:=(List.getElem?_eq_some_iff.1 hg').1
  have hqeq:gs[q]=g':=(List.getElem?_eq_some_iff.1 hg').2
  refine ⟨g',?_,hin⟩
  have:g'=(gs.drop p)[q-p]'(by simp;omega):=by
   rw [List.getElem_drop];simp [show p+(q-p)=q by omega,hqeq]
  rw [this]
  exact List.getElem_mem _
lemma q21 {n : ℕ} {gs:List Gate} {o p j : ℕ} {f:BFn n}
  (hm:MinClean n f gs o) (hp:p<gs.length)
  (Ae:∀x,val gs n (n+p) x=!(val gs n j x)) :
  ∀g' ∈gs.drop (p+1),¬ (j∈g'.inputs/\(n+p)∈g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have HA:p+1+r<gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=List.getElem?_eq_getElem HA
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by
  intro e;have h0:=Ae (fun _=>false);rw [e] at h0
  cases hv:val gs n (n+p) (fun _=>false)<;>rw [hv] at h0<;>cases h0
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;exact hne (hj.trans hnp.symm)
 ·
  rw [hin] at hj hnp;simp at hj hnp
  rcases hop with hop | hop
  ·
   apply hm.JO q HA false
   funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
   rcases hj with rfl | rfl<;>rcases hnp with h1 | h1
   . exact absurd h1.symm hne
   . rw [←h1,Ae x];cases val gs n j x<;>rfl
   . rw [←h1,Ae x];cases val gs n j x<;>rfl
   . exact absurd h1.symm hne
  ·
   apply hm.JO q HA true
   funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
   rcases hj with rfl | rfl<;>rcases hnp with h1 | h1
   . exact absurd h1.symm hne
   . rw [←h1,Ae x];cases val gs n j x<;>rfl
   . rw [←h1,Ae x];cases val gs n j x<;>rfl
   . exact absurd h1.symm hne
lemma q22 {n : ℕ} {gs:List Gate} {o p j k : ℕ} {f:BFn n}
  (hm:MinClean n f gs o) (hp:p<gs.length) (hjlt:j<n+p)
  (Ae:∀x,val gs n (n+p) x=(val gs n j x&&val gs n k x)) :
  ∀g' ∈gs.drop (p+1),¬ (j∈g'.inputs/\(n+p)∈g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have HA:p+1+r<gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=List.getElem?_eq_getElem HA
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by omega
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;omega
 ·
  rw [hin] at hj hnp;simp at hj hnp
  rcases hop with hop | hop
  ·
   apply hm.HX q HA (n+p) (by omega)
   funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
   rcases hj with rfl | rfl<;>rcases hnp with h1 | h1
   . exact absurd h1.symm hne
   . rw [←h1,Ae x];cases val gs n j x<;>cases val gs n k x<;>rfl
   . rw [←h1,Ae x];cases val gs n j x<;>cases val gs n k x<;>rfl
   . exact absurd h1.symm hne
  ·
   apply hm.HX q HA j (by omega)
   funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
   rcases hj with rfl | rfl<;>rcases hnp with h1 | h1
   . exact absurd h1.symm hne
   . rw [←h1,Ae x];cases val gs n j x<;>cases val gs n k x<;>rfl
   . rw [←h1,Ae x];cases val gs n j x<;>cases val gs n k x<;>rfl
   . exact absurd h1.symm hne
lemma q193 {n : ℕ} {gs:List Gate} (hcl:yq n gs) (p : ℕ) :
 ∀g∈gs.drop p,NOk g:=fun g hg=>ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma q123 (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (hm:MinClean n f gs o) :
  ∀d p,p+d=gs.length->
   ∀tg : ℕ->ℕ,(∀a∈AD gs n o p,yf n gs f p a (tg a))->
    AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f d
     ((AD gs n o p).map fun a=>(val gs n a,tg a)):=by
 intro d
 induction d with
 | zero=>
  intro p hp tg _
  have CS : [o].Perm (AD gs n o p):=by
   refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
   intro a
   rw [qw,List.mem_singleton]
   constructor
   . rintro rfl;exact ⟨by have:=hm.ho;omega,Or.inl rfl⟩
   ·
    rintro ⟨_,h | ⟨q,hq,g',hg',_,_⟩⟩
    . exact h
    . have:=(List.getElem?_eq_some_iff.1 hg').1;omega
  have hf:val gs n o=f:=funext hm.hev
  have h1:([(f,tg o)]).Perm ((AD gs n o p).map fun a=>(val gs n a,tg a)):=by
   rw [←hf];exact CS.map (fun a=>(val gs n a,tg a))
  exact AN.perm h1 (AN.done (tg o))
 | succ d ih=>
  intro p hp tg hok
  have Fc:p<gs.length:=by omega
  obtain ⟨g,hg⟩:∃g,gs[p]?=some g:=⟨gs[p],List.getElem?_eq_getElem Fc⟩
  have hr:wn n gs o (n+p):=hm.Ks p Fc
  have Aa:=q73 n gs o hm.hcl p g hg hr
  have hin:∀a∈g.inputs,a∈AD gs n o p:=fun a ha=>
   (qw _ _ _ _ _).2 ⟨j2 (hm.hcl p g hg) a ha,Or.inr ⟨p,le_rfl,g,hg,ha,hr⟩⟩
  have CD:∀a∈AD gs n o p,a≠n+p:=fun a ha=>
   Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
  have hvg:=q103 n gs p g hg (j2 (hm.hcl p g hg))
  have Gv:=vy gs n o p
  have GZ:gs.drop p=g::gs.drop (p+1):=by
   rw [List.drop_eq_getElem_cons Fc];have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2;rw [hge]
  have hgn:NOk g:=q101 (hm.hcl p g hg)
  have Bt:=q193 hm.hcl (p+1)
  have hnz:val gs n (n+p)≠fun _=>false:=hm.JO p Fc false
  have hno:val gs n (n+p)≠fun _=>true:=hm.JO p Fc true
  have hnd:∀a∈AD gs n o p,val gs n a≠val gs n (n+p):=fun a ha e=>
   hm.HX p Fc a ((qw _ _ _ _ _).1 ha).1 e.symm
  rcases hm.hcl p g hg with ⟨hop,j,hj,BY⟩ | ⟨hop,j,k,hj,hk,BY⟩
  ·
   have hjm:j∈AD gs n o p:=hin j (by simp [BY])
   have Ae:val gs n (n+p)=BE (val gs n j):=by
    funext x;rw [hvg x,hop,BY];simp [GateOp.eval]
   have Dk:∀v c B,
     (∃x y,f (Function.update x v false)≠f (Function.update y v false))->
     (v3 n gs v p).1.getD j (Sum.inl false)=Sum.inl c->
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
     2<=B/\
     (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c)/\
     (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
      (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
     (q11 n gs o (p+1) j->3<=B):=by
    intro v c B Au Ap hbd
    have Cf:=q30 n gs v p g hg
    have hfl:=vb n gs v p (by omega)
    have Lb:=vb n gs v (p+1) (by omega)
    have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
     rw [Cf];exact vs n _ g hgn j (by simp [BY]) c Ap
    have ES:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c):=by
     rw [Cf];simp only [qa]
     rw [z2 _ _ _ _ hfl,hop,BY]
     simp only [lMC,List.map_nil,Ap,qg,wr]
    have Ga:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
     rw [zj,zj]
    have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [GZ];simp
    have Ho:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
      (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
     rw [Ga,h0];omega
    have DZ:n+p∈AD gs n o (p+1):=(Aa (n+p)).2 (Or.inl rfl)
    have CU:=zr hm (by omega) DZ Au ES
    have GE:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) Bt
     (by omega) ⟨!c,ES⟩ CU
    refine ⟨by omega,ES,Ho,?_⟩
    intro DY
    have IM:j∈AD gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,DY⟩
    have Jo:(v3 n gs v (p+1)).1.getD j (Sum.inl false)=Sum.inl c:=by
     rw [Cf];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact Ap
    have JQ:=zr hm (by omega) IM Au Jo
    have Fp:=q21 hm Fc (fun x=>congrFun Ae x)
    have Kg:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
     Bt (by omega) (by omega) ⟨c,Jo⟩ ⟨!c,ES⟩ JQ CU Fp
    omega
   have ht1:tg j≠1:=by
    intro h1;have hw:=hok j hjm;rw [h1] at hw
    obtain ⟨v,Au,Ap,hbd⟩:=hw
    have:=(Dk v false 1 Au Ap hbd).1;omega
   have ht2:tg j≠2:=by
    intro h2;have hw:=hok j hjm;rw [h2] at hw
    obtain ⟨v,Au,Ap,hbd⟩:=hw
    have:=(Dk v true 1 Au Ap hbd).1;omega
   have ht3:tg j=3->decide (q11 n gs o (p+1) j)=false:=by
    intro h3;simp only [decide_eq_false_iff_not];intro DY
    have hw:=hok j hjm;rw [h3] at hw
    obtain ⟨v,Au,Ap,hbd⟩:=hw
    have:=(Dk v false 2 Au Ap hbd).2.2.2 DY;omega
   set tg' : ℕ->ℕ:=fun a=>
    if a=n+p then (if tg j=3 then 2 else 0)
    else if a=j then 0
    else tg a
   have Gw:∀a∈AD gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
    intro a ha
    simp only [tg']
    by_cases Ev:a=n+p
    ·
     subst Ev;simp only [↓reduceIte]
     by_cases h3:tg j=3
     ·
      simp only [h3,↓reduceIte]
      have hw:=hok j hjm;rw [h3] at hw
      obtain ⟨v,Au,Ap,hbd⟩:=hw
      obtain ⟨_,ES,Ho,_⟩:=Dk v false 2 Au Ap hbd
      exact ⟨v,Au,ES,by omega⟩
     . simp only [h3,↓reduceIte];trivial
    ·
     simp only [Ev,↓reduceIte]
     by_cases haj:a=j
     . simp only [haj,↓reduceIte];trivial
     ·
      simp only [haj,↓reduceIte]
      have ha0:a∈AD gs n o p:=by
       rcases (Aa a).1 ha with rfl | ⟨h1,_⟩
       . exact absurd rfl Ev
       . exact h1
      exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
   have IH:=ih (p+1) (by omega) tg' Gw
   have hp1:(AD gs n o p).Perm (j::(AD gs n o p).erase j):=List.perm_cons_erase hjm
   have hnr:((AD gs n o p).erase j).Nodup:=Gv.erase j
   have hp2:(AD gs n o (p+1)).Perm
     ((n+p)::qk (decide (q11 n gs o (p+1) j)) j ((AD gs n o p).erase j)):=by
    refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
    ·
     refine List.nodup_cons.2 ⟨?_,q36 _ _ _ hnr (by simp [Gv.mem_erase_iff])⟩
     rw [wa];rintro (⟨_,h⟩ | h)
     . exact CD j hjm h.symm
     . exact CD _ (List.mem_of_mem_erase h) rfl
    ·
     intro a
     rw [Aa a,lMM,wa,Gv.mem_erase_iff,BY,List.mem_singleton]
     simp only [decide_eq_true_eq]
     constructor
     ·
      rintro (h | ⟨h1,h2⟩)
      . exact Or.inl h
      ·
       by_cases haj:a=j
       . exact Or.inr (Or.inl ⟨haj ▸ h2 haj,haj⟩)
       . exact Or.inr (Or.inr ⟨haj,h1⟩)
     ·
      rintro (h | ⟨h1,rfl⟩ | ⟨h1,h2⟩)
      . exact Or.inl h
      . exact Or.inr ⟨hjm,fun _=>h1⟩
      . exact Or.inr ⟨h2,fun h=>absurd h h1⟩
   have Cw:((AD gs n o p).erase j).map (fun a=>(val gs n a,tg' a))=
     ((AD gs n o p).erase j).map (fun a=>(val gs n a,tg a)):=by
    apply List.map_congr_left
    intro a ha
    have h1:a≠j:=(Gv.mem_erase_iff.1 ha).1
    have h2:a≠n+p:=CD a (List.mem_of_mem_erase ha)
    simp [tg',h1,h2]
   have Cv:(qk (decide (q11 n gs o (p+1) j)) j ((AD gs n o p).erase j)).map (fun a=>(val gs n a,tg' a))=
     qk (decide (q11 n gs o (p+1) j)) (val gs n j,0) (((AD gs n o p).erase j).map fun a=>(val gs n a,tg a)):=by
    rw [wd,Cw]
    have Zx:j≠n+p:=by omega
    simp [tg',Zx]
   have IH':=AN.perm (hp2.map fun a=>(val gs n a,tg' a)) IH
   rw [lMC,Cv,Ae] at IH'
   have Gh:tg' (n+p)=(if tg j=3 then 2 else 0):=by simp [tg']
   rw [Gh] at IH'
   refine AN.perm (hp1.map fun a=>(val gs n a,tg a)).symm ?_
   refine AN.uNot (decide (q11 n gs o (p+1) j)) ht1 ht2 ht3
    (Ae ▸ hnz) (Ae ▸ hno) (fun e=>hnd j hjm (Ae ▸ e.symm)) ?_ IH'
   intro x hx
   obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
   exact Ae ▸ hnd a (List.mem_of_mem_erase ha)
  ·
   have hjk:j≠k:=by
    intro e;subst e
    apply hm.HX p Fc j hj
    funext x;rw [hvg x,BY]
    rcases hop with hop | hop<;>rw [hop]<;>simp [GateOp.eval]
   have hjm:=hin j (by simp [BY])
   have hkm:=hin k (by simp [BY])
   have hke:k∈(AD gs n o p).erase j:=(Gv.mem_erase_iff).2 ⟨fun e=>hjk e.symm,hkm⟩
   have hnr:((AD gs n o p).erase j).Nodup:=Gv.erase j
   have hnr2:(((AD gs n o p).erase j).erase k).Nodup:=hnr.erase k
   have hp1:(AD gs n o p).Perm (j::k::((AD gs n o p).erase j).erase k):=
    (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
   have hmr:∀a,a∈((AD gs n o p).erase j).erase k↔a≠k/\a≠j/\a∈AD gs n o p:=by
    intro a;rw [hnr.mem_erase_iff,Gv.mem_erase_iff]
   have hp2:(AD gs n o (p+1)).Perm
     ((n+p)::qk (decide (q11 n gs o (p+1) j)) j
      (qk (decide (q11 n gs o (p+1) k)) k
       (((AD gs n o p).erase j).erase k))):=by
    refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
    ·
     refine List.nodup_cons.2 ⟨?_,q36 _ _ _ (q36 _ _ _ hnr2 ?_) ?_⟩
     ·
      rw [wa,wa]
      rintro (⟨_,h⟩ | ⟨_,h⟩ | h)
      . exact CD j hjm h.symm
      . exact CD k hkm h.symm
      . exact CD _ ((hmr _).1 h).2.2 rfl
     . rw [hmr];simp
     ·
      rw [wa,hmr]
      rintro (⟨_,h⟩ | h)
      . exact hjk h
      . exact h.2.1 rfl
    ·
     intro a
     rw [Aa a,lMM,wa,wa,hmr a]
     simp only [decide_eq_true_eq,BY,lMM,List.not_mem_nil,or_false]
     constructor
     ·
      rintro (h | ⟨h1,h2⟩)
      . exact Or.inl h
      ·
       by_cases haj:a=j
       . exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj),haj⟩)
       ·
        by_cases hak:a=k
        . exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak),hak⟩))
        . exact Or.inr (Or.inr (Or.inr ⟨hak,haj,h1⟩))
     ·
      rintro (h | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,h2,h3⟩)
      . exact Or.inl h
      . exact Or.inr ⟨hjm,fun _=>h1⟩
      . exact Or.inr ⟨hkm,fun _=>h1⟩
      . exact Or.inr ⟨h3,fun h=>by rcases h with h | h<;>contradiction⟩
   rcases hop with hop | hop
   ·
    have Ae:val gs n (n+p)=AU (val gs n j) (val gs n k):=by
     funext x;rw [hvg x,hop,BY];simp [GateOp.eval]
    have BN:∀(u w_other : ℕ) (hu:u∈g.inputs) (JY:u<n+p)
      (hval_u:∀x,val gs n (n+p) x=(val gs n u x&&val gs n w_other x))
      (v:Fin n) (c:Bool) (B : ℕ),
      (∃x y,f (Function.update x v false)≠f (Function.update y v false))->
      (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c->
      (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
      (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
      (c=false->
       2<=B/\
       (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false/\
       (q11 n gs o (p+1) u->3<=B))/\
      (c=true->q11 n gs o (p+1) u->2<=B):=by
     intro u wo hu JY hvalu v c B Au Ap hbd
     have Cf:=q30 n gs v p g hg
     have hfl:=vb n gs v p (by omega)
     have Lb:=vb n gs v (p+1) (by omega)
     have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
      rw [Cf];exact vs n _ g hgn u hu c Ap
     have Ga:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
      rw [zj,zj]
     have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [GZ];simp
     have Ho:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
      rw [Ga,h0];omega
     have Ec:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
      rw [Cf];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact Ap
     refine ⟨Ho,?_,?_⟩
     ·
      intro hcf;subst hcf
      have GH:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false:=by
       rw [Cf];simp only [qa];rw [z2 _ _ _ _ hfl,hop,BY]
       rw [BY] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
       rcases hu with rfl | rfl
       ·
        simp only [lMC,List.map_nil,Ap,qg]
        cases (v3 n gs v p).1.getD k (Sum.inl false)<;>simp [ko]
       ·
        simp only [lMC,List.map_nil,Ap,qg]
        cases (v3 n gs v p).1.getD j (Sum.inl false)<;>simp [ko]
      have DZ:n+p∈AD gs n o (p+1):=(Aa (n+p)).2 (Or.inl rfl)
      have CU:=zr hm (by omega) DZ Au GH
      have GE:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) Bt
       (by omega) ⟨false,GH⟩ CU
      refine ⟨by omega,GH,?_⟩
      intro FK
      have Dc:u∈AD gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,FK⟩
      have EH:=zr hm (by omega) Dc Au Ec
      have Fp:=q22 hm Fc JY hvalu
      have Kg:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
       Bt (by omega) (by omega) ⟨false,Ec⟩ ⟨false,GH⟩ EH CU Fp
      omega
     ·
      intro hct FK;subst hct
      have Dc:u∈AD gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,FK⟩
      have EH:=zr hm (by omega) Dc Au Ec
      have GE:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) Bt
       (by omega) ⟨true,Ec⟩ EH
      omega
    have FM:∀x,val gs n (n+p) x=(val gs n j x&&val gs n k x):=fun x=>congrFun Ae x
    have GN:∀x,val gs n (n+p) x=(val gs n k x&&val gs n j x):=fun x=>by
     rw [FM x,Bool.and_comm]
    have Bv:tg j≠1:=by
     intro h1;have hw:=hok j hjm;rw [h1] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(BN j k (by simp [BY]) hj FM v false 1 Au Ap hbd).2.1 rfl
     omega
    have DK:tg k≠1:=by
     intro h1;have hw:=hok k hkm;rw [h1] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(BN k j (by simp [BY]) hk GN v false 1 Au Ap hbd).2.1 rfl
     omega
    have In:tg j=1\/tg j=2\/tg j=3->decide (q11 n gs o (p+1) j)=false:=by
     intro KI;simp only [decide_eq_false_iff_not];intro DY
     rcases KI with h1 | h2 | h3
     . exact Bv h1
     ·
      have hw:=hok j hjm;rw [h2] at hw
      obtain ⟨v,Au,Ap,hbd⟩:=hw
      have:=(BN j k (by simp [BY]) hj FM v true 1 Au Ap hbd).2.2 rfl DY;omega
     ·
      have hw:=hok j hjm;rw [h3] at hw
      obtain ⟨v,Au,Ap,hbd⟩:=hw
      have:=((BN j k (by simp [BY]) hj FM v false 2 Au Ap hbd).2.1 rfl).2.2 DY;omega
    have Ip:tg k=1\/tg k=2\/tg k=3->decide (q11 n gs o (p+1) k)=false:=by
     intro KI;simp only [decide_eq_false_iff_not];intro hklive
     rcases KI with h1 | h2 | h3
     . exact DK h1
     ·
      have hw:=hok k hkm;rw [h2] at hw
      obtain ⟨v,Au,Ap,hbd⟩:=hw
      have:=(BN k j (by simp [BY]) hk GN v true 1 Au Ap hbd).2.2 rfl hklive;omega
     ·
      have hw:=hok k hkm;rw [h3] at hw
      obtain ⟨v,Au,Ap,hbd⟩:=hw
      have:=((BN k j (by simp [BY]) hk GN v false 2 Au Ap hbd).2.1 rfl).2.2 hklive;omega
    set tg' : ℕ->ℕ:=fun a=>
     if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
     else if a=j\/a=k then 0
     else tg a
    have Gw:∀a∈AD gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
     intro a ha
     simp only [tg']
     by_cases Ev:a=n+p
     ·
      subst Ev;simp only [↓reduceIte]
      by_cases h3:tg j=3\/tg k=3
      ·
       simp only [h3,↓reduceIte]
       rcases h3 with hj3 | hk3
       ·
        have hw:=hok j hjm;rw [hj3] at hw
        obtain ⟨v,Au,Ap,hbd⟩:=hw
        have hh:=BN j k (by simp [BY]) hj FM v false 2 Au Ap hbd
        exact ⟨v,Au,(hh.2.1 rfl).2.1,by omega⟩
       ·
        have hw:=hok k hkm;rw [hk3] at hw
        obtain ⟨v,Au,Ap,hbd⟩:=hw
        have hh:=BN k j (by simp [BY]) hk GN v false 2 Au Ap hbd
        exact ⟨v,Au,(hh.2.1 rfl).2.1,by omega⟩
      . simp only [h3,↓reduceIte];trivial
     ·
      simp only [Ev,↓reduceIte]
      by_cases LM:a=j\/a=k
      . simp only [LM,↓reduceIte];trivial
      ·
       simp only [LM,↓reduceIte]
       have ha0:a∈AD gs n o p:=by
        rcases (Aa a).1 ha with rfl | ⟨h1,_⟩
        . exact absurd rfl Ev
        . exact h1
       exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
    have IH:=ih (p+1) (by omega) tg' Gw
    have Cw:(((AD gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg' a))=
      (((AD gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg a)):=by
     apply List.map_congr_left
     intro a ha
     have ⟨h1,h2,h3⟩:=(hmr a).1 ha
     have h4:a≠n+p:=CD a h3
     simp [tg',h1,h2,h4]
    have Cv:(qk (decide (q11 n gs o (p+1) j)) j
      (qk (decide (q11 n gs o (p+1) k)) k (((AD gs n o p).erase j).erase k))).map
       (fun a=>(val gs n a,tg' a))=
      qk (decide (q11 n gs o (p+1) j)) (val gs n j,0)
       (qk (decide (q11 n gs o (p+1) k)) (val gs n k,0)
        ((((AD gs n o p).erase j).erase k).map fun a=>(val gs n a,tg a))):=by
     rw [wd,wd,Cw]
     have Zx:j≠n+p:=by omega
     have Kh:k≠n+p:=by omega
     simp [tg',Zx,Kh]
    have IH':=AN.perm (hp2.map fun a=>(val gs n a,tg' a)) IH
    rw [lMC,Cv,Ae] at IH'
    have Gh:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=by simp [tg']
    rw [Gh] at IH'
    have hjle3:=q12 (hok j hjm)
    have hkle3:=q12 (hok k hkm)
    refine AN.perm (hp1.map fun a=>(val gs n a,tg a)).symm ?_
    refine AN.bAnd (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
     Bv DK (fun h=>In (by omega)) (fun h=>Ip (by omega))
     (Ae ▸ hnz) (Ae ▸ hno)
     (fun e=>hnd j hjm (Ae ▸ e.symm)) (fun e=>hnd k hkm (Ae ▸ e.symm)) ?_ IH'
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
    exact Ae ▸ hnd a ((hmr a).1 ha).2.2
   ·
    have Ae:val gs n (n+p)=AV (val gs n j) (val gs n k):=by
     funext x;rw [hvg x,hop,BY];simp [GateOp.eval]
    have CK:∀(u : ℕ) (hu:u∈g.inputs) (JY:u<n+p)
      (v:Fin n) (c:Bool) (B : ℕ),
      (∃x y,f (Function.update x v false)≠f (Function.update y v false))->
      (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c->
      (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
      (v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c/\
      (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
      (c=true->2<=B)/\
      (c=false->q11 n gs o (p+1) u->2<=B):=by
     intro u hu JY v c B Au Ap hbd
     have Cf:=q30 n gs v p g hg
     have hfl:=vb n gs v p (by omega)
     have Lb:=vb n gs v (p+1) (by omega)
     have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
      rw [Cf];exact vs n _ g hgn u hu c Ap
     have Ga:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
      rw [zj,zj]
     have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [GZ];simp
     have Ho:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
      rw [Ga,h0];omega
     have Ec:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
      rw [Cf];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact Ap
     refine ⟨Ec,Ho,?_,?_⟩
     ·
      intro hct;subst hct
      have Ic:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl true:=by
       rw [Cf];simp only [qa];rw [z2 _ _ _ _ hfl,hop,BY]
       rw [BY] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
       rcases hu with rfl | rfl
       ·
        simp only [lMC,List.map_nil,Ap,qg]
        cases (v3 n gs v p).1.getD k (Sum.inl false)<;>simp [ji]
       ·
        simp only [lMC,List.map_nil,Ap,qg]
        cases (v3 n gs v p).1.getD j (Sum.inl false)<;>simp [ji]
      have DZ:n+p∈AD gs n o (p+1):=(Aa (n+p)).2 (Or.inl rfl)
      have CU:=zr hm (by omega) DZ Au Ic
      have GE:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) Bt
       (by omega) ⟨true,Ic⟩ CU
      omega
     ·
      intro hcf FK;subst hcf
      have Dc:u∈AD gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,FK⟩
      have EH:=zr hm (by omega) Dc Au Ec
      have GE:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) Bt
       (by omega) ⟨false,Ec⟩ EH
      omega
    have Fd:tg j≠2:=by
     intro h2;have hw:=hok j hjm;rw [h2] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(CK j (by simp [BY]) hj v true 1 Au Ap hbd).2.2.1 rfl;omega
    have htb2:tg k≠2:=by
     intro h2;have hw:=hok k hkm;rw [h2] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(CK k (by simp [BY]) hk v true 1 Au Ap hbd).2.2.1 rfl;omega
    have Bv:tg j=1->decide (q11 n gs o (p+1) j)=false:=by
     intro h1;simp only [decide_eq_false_iff_not];intro DY
     have hw:=hok j hjm;rw [h1] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(CK j (by simp [BY]) hj v false 1 Au Ap hbd).2.2.2 rfl DY;omega
    have DK:tg k=1->decide (q11 n gs o (p+1) k)=false:=by
     intro h1;simp only [decide_eq_false_iff_not];intro hklive
     have hw:=hok k hkm;rw [h1] at hw
     obtain ⟨v,Au,Ap,hbd⟩:=hw
     have:=(CK k (by simp [BY]) hk v false 1 Au Ap hbd).2.2.2 rfl hklive;omega
    set tg' : ℕ->ℕ:=fun a=>
     if a=n+p then 0
     else if a=j then (if tg j=3 then 1 else 0)
     else if a=k then (if tg k=3 then 1 else 0)
     else tg a
    have Gw:∀a∈AD gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
     intro a ha
     simp only [tg']
     by_cases Ev:a=n+p
     . simp [Ev,yf]
     ·
      simp only [Ev,↓reduceIte]
      by_cases haj:a=j
      ·
       rw [haj];simp only [↓reduceIte]
       by_cases hj3:tg j=3
       ·
        simp only [hj3,↓reduceIte]
        have hw:=hok j hjm;rw [hj3] at hw
        obtain ⟨v,Au,Ap,hbd⟩:=hw
        have hh:=CK j (by simp [BY]) hj v false 2 Au Ap hbd
        exact ⟨v,Au,hh.1,by omega⟩
       . simp only [hj3,↓reduceIte];trivial
      ·
       simp only [haj,↓reduceIte]
       by_cases hak:a=k
       ·
        rw [hak];simp only [↓reduceIte]
        by_cases hk3:tg k=3
        ·
         simp only [hk3,↓reduceIte]
         have hw:=hok k hkm;rw [hk3] at hw
         obtain ⟨v,Au,Ap,hbd⟩:=hw
         have hh:=CK k (by simp [BY]) hk v false 2 Au Ap hbd
         exact ⟨v,Au,hh.1,by omega⟩
        . simp only [hk3,↓reduceIte];trivial
       ·
        simp only [hak,↓reduceIte]
        have ha0:a∈AD gs n o p:=by
         rcases (Aa a).1 ha with rfl | ⟨h1,_⟩
         . exact absurd rfl Ev
         . exact h1
        exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
    have IH:=ih (p+1) (by omega) tg' Gw
    have Cw:(((AD gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg' a))=
      (((AD gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg a)):=by
     apply List.map_congr_left
     intro a ha
     have ⟨h1,h2,h3⟩:=(hmr a).1 ha
     have h4:a≠n+p:=CD a h3
     simp [tg',h1,h2,h4]
    have Cv:(qk (decide (q11 n gs o (p+1) j)) j
      (qk (decide (q11 n gs o (p+1) k)) k (((AD gs n o p).erase j).erase k))).map
       (fun a=>(val gs n a,tg' a))=
      qk (decide (q11 n gs o (p+1) j)) (val gs n j,if tg j=3 then 1 else 0)
       (qk (decide (q11 n gs o (p+1) k)) (val gs n k,if tg k=3 then 1 else 0)
        ((((AD gs n o p).erase j).erase k).map fun a=>(val gs n a,tg a))):=by
     rw [wd,wd,Cw]
     have Zx:j≠n+p:=by omega
     have Kh:k≠n+p:=by omega
     have hkj:k≠j:=fun e=>hjk e.symm
     simp [tg',Zx,Kh,hkj]
    have IH':=AN.perm (hp2.map fun a=>(val gs n a,tg' a)) IH
    rw [lMC,Cv,Ae] at IH'
    have Gh:tg' (n+p)=0:=by simp [tg']
    rw [Gh] at IH'
    refine AN.perm (hp1.map fun a=>(val gs n a,tg a)).symm ?_
    refine AN.bOr (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
     Fd htb2 Bv DK
     (Ae ▸ hnz) (Ae ▸ hno)
     (fun e=>hnd j hjm (Ae ▸ e.symm)) (fun e=>hnd k hkm (Ae ▸ e.symm)) ?_ IH'
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
    exact Ae ▸ hnd a ((hmr a).1 ha).2.2
lemma q133 {n : ℕ} {gs:List Gate} {o : ℕ} {f:BFn n}
  (hev:∀x,val gs n o x=f x) (v:Fin n)
  (Ay:∃x:Fin n->Bool,f (Function.update x v (!x v))≠f x) :
  (v : ℕ)∈AD gs n o 0:=by
 rw [qw]
 refine ⟨by omega,?_⟩
 by_contra hnl
 have hnr : ¬ wn n gs o (v : ℕ):=by
  intro hr
  rcases q66 hr with heq | ⟨q,g,hg,hin,hrq⟩
  . exact hnl (Or.inl heq)
  . exact hnl (Or.inr ⟨q,nZL q,g,hg,hin,hrq⟩)
 obtain ⟨x,hx⟩:=Ay
 apply hx
 rw [←hev,←hev]
 have Eu:∀(p : ℕ),∀i<n+p,wn n gs o i->
   (q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).getD i false=
   (q3 (gs.take p) (List.ofFn x)).getD i false:=by
  intro p
  induction p with
  | zero=>
   intro i hi hr
   simp only [List.take_zero,q3,List.foldl_nil]
   have hlt:i<n:=by omega
   have hne:(⟨i,hlt⟩:Fin n)≠v:=fun e=>hnr (by simpa [←e] using hr)
   simp [hlt,fUN hne]
  | succ p ih=>
   intro i hi hr
   by_cases hp:p<gs.length
   ·
    have Io:gs.take (p+1)=gs.take p++[gs[p]]:=List.take_succ_eq_append_getElem hp
    rw [Io,zd,zd]
    have Jp:(q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).length=n+p:=by
     rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
    have IU:(q3 (gs.take p) (List.ofFn x)).length=n+p:=by
     rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
    by_cases hip:i=n+p
    ·
     subst hip
     show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
     rw [z2 _ _ _ _ Jp,z2 _ _ _ _ IU]
     congr 1
     apply List.map_congr_left
     intro a ha
     have hra:wn n gs o a:=q33 (List.getElem?_eq_getElem hp) hr ha
     by_cases KQ:a<n+p
     . exact ih a KQ hra
     . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
    ·
     show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact ih i (by omega) hr
   ·
    have Io:gs.take (p+1)=gs.take p:=by
     rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
    rw [Io]
    by_cases hlt:i<n+p
    . exact ih i hlt hr
    ·
     have hl1:(q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).length=n+gs.length:=by
      rw [qu,List.take_of_length_le (by omega)];simp
     have hl2:(q3 (gs.take p) (List.ofFn x)).length=n+gs.length:=by
      rw [qu,List.take_of_length_le (by omega)];simp
     rw [lGD _ _ (by omega),lGD _ _ (by omega)]
 have Ls:o<n+gs.length:=by
  by_contra hge
  have IF:∀y:Fin n->Bool,val gs n o y=false:=fun y=>
   lGD _ _ (by rw [qu];simp;omega)
  exact hx (by rw [←hev,←hev,IF,IF])
 have h:=Eu gs.length o Ls (q34 n gs o)
 rw [List.take_length] at h
 exact h
open Classical in
lemma q88 {n : ℕ} (f:BFn n) (cap : ℕ) (AJ:Fin n->ℕ)
  (hnc:∃y y':Fin n->Bool,f y≠f y')
  (Ay:∀v:Fin n,∃x:Fin n->Bool,f (Function.update x v (!x v))≠f x)
  (GK:∀v:Fin n,AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-2<=s'))
  (s : ℕ) (hs:s<=cap) (hc:HasCircuitSize n f s) :
  ∃s',s'<=cap/\
   AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s'
    (List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)):=by
 obtain ⟨gs,o,hm,AM⟩:=q56 n f s hnc hc
 have IW:AD gs n o 0=List.range n:=by
  have AY:=(List.filter_sublist (l:=List.range (n+0)) (p:=fun a=>decide (q11 n gs o 0 a)))
  simp only [nAZ] at AY
  refine List.Sublist.eq_of_length AY ?_
  have CS:(List.range n).Perm (AD gs n o 0):=by
   refine (List.perm_ext_iff_of_nodup List.nodup_range (vy gs n o 0)).2 ?_
   intro a
   rw [List.mem_range]
   constructor
   . intro ha;exact q133 hm.hev ⟨a,ha⟩ (Ay ⟨a,ha⟩)
   . intro ha;exact by simpa using ((qw gs n o 0 a).1 ha).1
  exact CS.length_eq.symm
 set tg : ℕ->ℕ:=fun a=>if h:a<n then AJ ⟨a,h⟩ else 0
 have hok0:∀a∈AD gs n o 0,yf n gs f 0 a (tg a):=by
  intro a ha
  rw [IW,List.mem_range] at ha
  have hta:tg a=AJ ⟨a,ha⟩:=by simp [tg,ha]
  rw [hta]
  rcases GK ⟨a,ha⟩ with h0 | ⟨h1,FA,hlb⟩ | ⟨h3,FA,hlb⟩
  . rw [h0];trivial
  ·
   rw [h1]
   have hbd:=(wz n f gs o ⟨a,ha⟩ (cap-1) hm.hcl hm.hev FA hlb).2
   refine ⟨⟨a,ha⟩,FA,?_,?_⟩
   . simp [v3,elim,wf,ha]
   ·
    simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
    have Ir:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
    rw [Ir];simp only [List.length_nil,zero_add];omega
  ·
   rw [h3]
   have hbd:=(wz n f gs o ⟨a,ha⟩ (cap-2) hm.hcl hm.hev FA hlb).2
   refine ⟨⟨a,ha⟩,FA,?_,?_⟩
   . simp [v3,elim,wf,ha]
   ·
    simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
    have Ir:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
    rw [Ir];simp only [List.length_nil,zero_add];omega
 have htr:=q123 n f gs o hm gs.length 0 (by omega) tg hok0
 refine ⟨gs.length,by omega,?_⟩
 have heq:(AD gs n o 0).map (fun a=>(val gs n a,tg a))=
   List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i):=by
  rw [IW]
  apply List.ext_getElem
  . simp
  ·
   intro i h1 h2
   have hi:i<n:=by simpa using h2
   simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
   exact Prod.ext (q172 gs n ⟨i,hi⟩) (by simp [tg,hi])
 rw [←heq]
 exact htr
def zm {α:Type} (x:Nat) (f:Nat->α) : α:=
 match x with
 | 0=>f 0
 | n+1=>f (Nat.succ n)
lemma v5 {α:Type} (x:Nat) (f:Nat->α):zm x f=f x:=by
 cases x<;>rfl
structure Cfg where
 k:Nat
 sh0:Nat
 sh1:Nat
 shTT:Nat
 all1v:Nat
 goalv:Nat
 lok:Nat
 m0all:Nat
 m0:Nat
 a29_0:Nat
 b5_0:Nat
 m1:Nat
 m12:Nat
 a29_1:Nat
 b5_1:Nat
def q76 (sw:Nat × Nat × Nat × Nat) (w:Nat):Nat:=
 let (d,m01,m10,mEq):=sw
 Nat.lor (Nat.lor (Nat.land w mEq) (Nat.shiftRight (Nat.land w m01) d))
  (Nat.shiftLeft (Nat.land w m10) d)
def ym:List (Nat × Nat × Nat × Nat)->Nat->Nat
 | [],w=>w
 | sw::rest,w=>ym rest (q76 sw w)
def q72 (sh:Nat):List (Nat × Nat)->List (Nat × Nat)
 | []=>[]
 | (w,tg)::rest=>zm (Nat.shiftRight w sh) fun v=>(v,tg)::q72 sh rest
def wx (g:List (Nat × Nat × Nat × Nat)):List (Nat × Nat)->List (Nat × Nat)
 | []=>[]
 | (w,tg)::rest=>zm (ym g w) fun v=>(v,tg)::wx g rest
def M128:Nat:=0x9e3779b97f4a7c15f39cc0605cedc835
def q211:Nat:=0x517cc1b727220a95b3650d1e9a87c3f1
def q210:Nat:=0xbf58476d1ce4e5b994d049bb133111eb
def q209:Nat:=0x2545f4914f6cdd1d6c62272e07bb0142
def q208 (salt w tg:Nat):Nat:=
 let s:=match tg with
  | 0=>salt
  | 1=>Nat.xor salt q211
  | 2=>Nat.xor salt q210
  | _=>Nat.xor salt q209
 zm (Nat.xor (Nat.xor w (Nat.shiftRight w 61)) s) fun x=>
 Nat.shiftRight (Nat.mul x (Nat.xor x M128)) 104
def q199 (salt:Nat):Nat->List (Nat × Nat)->Nat
 | acc,[]=>acc
 | acc,(w,tg)::rest=>zm (Nat.add acc (q208 salt w tg)) fun acc' =>q199 salt acc' rest
def q75 (salt:Nat) (ws:List (Nat × Nat)):Nat:=Nat.land (q199 salt 0 ws) 0xFFFFFF
def q205 (T i:Nat):Nat:=Nat.land (Nat.shiftRight T (Nat.mul 24 i)) 0xFFFFFF
def q192 (T i:Nat):Nat:=Nat.land (Nat.shiftRight T (Nat.mul 32 i)) 0xFFFFFFFF
def q167 (T h:Nat):Nat->Nat->Nat->Nat
 | 0,lo,_=>lo
 | fuel+1,lo,hi=>
  if Nat.ble (Nat.add lo 2) hi then
   zm (Nat.div (Nat.add lo hi) 2) fun mid=>
   if Nat.ble (q205 T mid) h then q167 T h fuel mid hi else q167 T h fuel lo mid
  else lo
def q85 (NN FL HT:Nat->Nat) (s h:Nat):Nat:=
 let n:=NN s
 if Nat.beq n 0 then 999999
 else
  let ht:=HT s
  zm (q167 ht h (FL s) 0 n) fun j=>
  if Nat.beq (q205 ht j) h then j else 999999
def Je (a b:Nat × Nat):Bool:=Nat.beq a.1 b.1&&Nat.beq a.2 b.2
def jy (x:Nat × Nat):List (Nat × Nat)->Option (List (Nat × Nat))
 | []=>none
 | a::rest=>
  if Je x a then some rest
  else match jy x rest with
   | none=>none
   | some r=>some (a::r)
def jk:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],[]=>true
 | a::as,bs=>match jy a bs with
  | none=>false
  | some bs' =>jk as bs'
 | _,_=>false
def twLt (a b:Nat × Nat):Bool:=
 if Nat.beq a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1
def q62 (x:Nat × Nat):List (Nat × Nat)->List (Nat × Nat)
 | []=>[x]
 | a::rest=>if twLt x a then x::a::rest else a::q62 x rest
def q125:List (Nat × Nat)->List (Nat × Nat)
 | []=>[]
 | a::rest=>q62 a (q125 rest)
def q158:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],_=>false
 | _,[]=>false
 | a::as,b::bs=>
  if Je a b then q158 as bs else twLt a b
def q69 (g:List (Nat × Nat × Nat × Nat)) (ws:List (Nat × Nat)):List (Nat × Nat):=
 let ws':=q125 (wx g ws)
 if q158 ws' ws then ws' else ws
def q35:List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->List (Nat × Nat)
 | [],ws=>ws
 | g::rest,ws=>q35 rest (q69 g ws)
def q186 (gens:List (List (Nat × Nat × Nat × Nat))) (ws:List (Nat × Nat)):List (Nat × Nat):=
 let s0:=q125 ws
 match gens with
 | []=>s0
 | [g]=>q69 g s0
 | _=>q35 gens (q35 gens s0)
def qi (m0 w0:Nat):Nat:=
 zm (Nat.land w0 m0) fun a=>
 zm (Nat.land (Nat.shiftRight w0 1) m0) fun b=>
 zm (Nat.land (Nat.shiftRight w0 2) m0) fun c=>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 3) m0)) fun nd=>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 4) m0)) fun ne=>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 5) m0)) fun nf=>
 Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
  (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat:=
 zm (Nat.shiftRight w sh1) fun w0=>
 zm (Nat.land w0 m1) fun a=>
 zm (Nat.land (Nat.shiftRight w0 1) m1) fun b=>
 zm (Nat.land (Nat.shiftRight w0 2) m1) fun c=>
 zm (Nat.land (Nat.shiftRight w0 3) m1) fun d=>
 zm (Nat.land (Nat.shiftRight w0 4) m1) fun e=>
 zm (Nat.land (Nat.shiftRight w0 5) m1) fun f=>
 zm (Nat.xor m1 d) fun nd=>
 zm (Nat.xor m1 e) fun ne=>
 zm (Nat.xor m1 f) fun nf=>
 zm (Nat.xor m1 a) fun na=>
 zm (Nat.xor m1 b) fun nb=>
 zm (Nat.xor m1 c) fun nc=>
 zm (Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
  (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))) fun v1=>
 zm (Nat.sub (Nat.add (Nat.add (Nat.land d nb) (Nat.land d nc)) (Nat.add (Nat.land na e) (Nat.land na f)))
  (Nat.land (Nat.land na d) (Nat.land (Nat.lor nb nc) (Nat.lor e f)))) fun v2=>
 zm (Nat.lor v1 v2) fun u=>
 zm (Nat.land u m12) fun hi=>
 Nat.lor hi (Nat.lor (Nat.lor (Nat.land v1 (Nat.shiftRight v1 1)) (Nat.land v2 (Nat.shiftRight v2 1)))
   (Nat.land (Nat.land u m1) (Nat.xor m1 (Nat.shiftRight hi 1))))
inductive PList where
 | nil:PList
 | cons (w tg alo ahi nahi cw uw a0 v0w v1w postC BF Ah Dd:Nat) (tail:PList):PList
def kt (c:Cfg):List (Nat × Nat)->Nat × Nat × Nat × Nat × PList
 | []=>(0,0,0,0,PList.nil)
 | (w,tg)::rest=>
  let (pC,pU,pV0,pV1,tl):=kt c rest
  let alo:=Nat.land w c.lok
  let ahi:=Nat.land (Nat.shiftRight w c.k) c.lok
  let nahi:=Nat.xor c.lok ahi
  let cw:=Nat.xor alo ahi
  let uw:=Nat.land cw ahi
  let a0:=Nat.land (Nat.shiftRight w c.sh0) c.m0all
  let v0w:=qi c.m0 a0
  let v1w:=yg c.sh1 c.m1 c.m12 w
  (Nat.lor cw pC,Nat.lor uw pU,Nat.add v0w pV0,Nat.add v1w pV1,
   PList.cons w tg alo ahi nahi cw uw a0 v0w v1w pC pU pV0 pV1 tl)
def q164:List (Nat × Nat)->Nat
 | []=>0
 | _::rest=>Nat.add 1 (q164 rest)
def yz (x:Nat):List (Nat × Nat)->Bool
 | []=>false
 | (a,_)::rest=>if Nat.beq x a then true else yz x rest
def qx:List (Nat × Nat)->List (Nat × Nat)->List (Nat × Nat)
 | [],ys=>ys
 | a::xs,ys=>qx xs (a::ys)
def AS:PList->List (Nat × Nat)
 | PList.nil=>[]
 | PList.cons w tg _ _ _ _ _ _ _ _ _ _ _ _ tl=>(w,tg)::AS tl
def qj (all1v:Nat) (ws:List (Nat × Nat)) (w:Nat):Bool:=
 !(Nat.beq w 0)&&!(Nat.beq w all1v)&&!(yz w ws)
def qb (c:Cfg) (v0Acc v0w:Nat):Bool:=
 Nat.beq (Nat.land (Nat.add (Nat.add v0Acc v0w) c.a29_0) c.b5_0) c.b5_0
def z3 (c:Cfg) (v1Tot:Nat):Bool:=
 Nat.beq (Nat.land (Nat.add v1Tot c.a29_1) c.b5_1) c.b5_1
def ke (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta alo nahi a0:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=>false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ BF Ah _ post=>
  let BU:=Nat.xor c.lok (Nat.lor pmU BF)
  let orHit:=
   !(Nat.beq ta 2)&&!(Nat.beq tb 2)&&
   Nat.beq (Nat.land BU (Nat.lor alo blo)) 0&&
   qb c (Nat.add pmV0 Ah) (qi c.m0 (Nat.lor a0 b0))&&
   (let w:=Nat.lor a b;qj c.all1v ws w&&AB ((w,0)::qx pre (qx mid (AS post))))
  if orHit then true
  else
   let andHit:=
    !(Nat.beq ta 1)&&!(Nat.beq tb 1)&&
    Nat.beq (Nat.land BU (Nat.lor nahi nbhi)) 0&&
    qb c (Nat.add pmV0 Ah) (qi c.m0 (Nat.land a0 b0))&&
    (let w:=Nat.land a b;let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0;
     qj c.all1v ws w&&AB ((w,wt)::qx pre (qx mid (AS post))))
   if andHit then true
   else ke c ws AB a ta alo nahi a0 pre
    (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def q98 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=>false
 | preU,Ak,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
  if ke c ws AB a ta alo nahi a0 pre preU Ak [] suf then true
  else q98 c ws AB (Nat.lor preU ua) (Nat.add Ak v0a) ((a,ta)::pre) suf
def vx (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta alo nahi a0 v0a:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=>false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ BF Ah _ post=>
  let BU:=Nat.xor c.lok (Nat.lor pmU BF)
  let orHit:=
   if Nat.beq ta 2||Nat.beq tb 2 then false
   else
    let okOrA:=Nat.beq (Nat.land BU alo) 0
    let okOrB:=Nat.beq (Nat.land BU blo) 0
    if okOrA then
     let w:=Nat.lor a b
     let rV0:=Nat.add pmV0 Ah
     let v0w:=qi c.m0 (Nat.lor a0 b0)
     if okOrB&&qj c.all1v ws w&&AB ((w,0)::qx pre (qx mid (AS post))) then true
     else if !(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
         AB ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (AS post))) then true
     else !(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
       AB ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (AS post)))
    else if okOrB&&!(Nat.beq tb 1) then
     let w:=Nat.lor a b
     let rV0:=Nat.add pmV0 Ah
     qb c (Nat.add rV0 v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w&&
     AB ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (AS post)))
    else false
  if orHit then true
  else
   let andHit:=
    if Nat.beq ta 1||Nat.beq tb 1 then false
    else
     let okAndA:=Nat.beq (Nat.land BU nahi) 0
     let okAndB:=Nat.beq (Nat.land BU nbhi) 0
     if okAndA then
      let w:=Nat.land a b
      let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
      let rV0:=Nat.add pmV0 Ah
      let v0w:=qi c.m0 (Nat.land a0 b0)
      if okAndB&&qj c.all1v ws w&&AB ((w,wt)::qx pre (qx mid (AS post))) then true
      else if Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
          AB ((w,wt)::(a,0)::qx pre (qx mid (AS post))) then true
      else Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
        AB ((w,wt)::(b,0)::qx pre (qx mid (AS post)))
     else if okAndB&&Nat.beq tb 0 then
      let w:=Nat.land a b
      let wt:=if Nat.beq ta 3 then 1 else 0
      let rV0:=Nat.add pmV0 Ah
      qb c (Nat.add rV0 v0b) (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws w&&
      AB ((w,wt)::(b,0)::qx pre (qx mid (AS post)))
     else false
   if andHit then true
   else vx c ws AB a ta alo nahi a0 v0a pre
    (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def js (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=>false
 | preU,Ak,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
  if vx c ws AB a ta alo nahi a0 v0a pre preU Ak [] suf then true
  else js c ws AB (Nat.lor preU ua) (Nat.add Ak v0a) ((a,ta)::pre) suf
def we (c:Cfg) (ws:List (Nat × Nat))
  (a ta alo nahi a0 v0a:Nat):Nat->Nat->PList->Bool
 | _,_,PList.nil=>false
 | pmU,pmV0,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ BF Ah _ post=>
  let BU:=Nat.xor c.lok (Nat.lor pmU BF)
  let orHit:=
   if Nat.beq ta 2||Nat.beq tb 2 then false
   else
    let okOrA:=Nat.beq (Nat.land BU alo) 0
    let okOrB:=Nat.beq (Nat.land BU blo) 0
    if okOrA then
     let w:=Nat.lor a b
     let rV0:=Nat.add pmV0 Ah
     let v0w:=qi c.m0 (Nat.lor a0 b0)
     (okOrB&&qj c.all1v ws w)||
     (!(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w)||
     (!(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
    else if okOrB&&!(Nat.beq tb 1) then
     qb c (Nat.add (Nat.add pmV0 Ah) v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws (Nat.lor a b)
    else false
  if orHit then true
  else
   let andHit:=
    if Nat.beq ta 1||Nat.beq tb 1 then false
    else
     let okAndA:=Nat.beq (Nat.land BU nahi) 0
     let okAndB:=Nat.beq (Nat.land BU nbhi) 0
     if okAndA then
      let w:=Nat.land a b
      let rV0:=Nat.add pmV0 Ah
      let v0w:=qi c.m0 (Nat.land a0 b0)
      (okAndB&&qj c.all1v ws w)||
      (Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w)||
      (Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
     else if okAndB&&Nat.beq tb 0 then
      qb c (Nat.add (Nat.add pmV0 Ah) v0b) (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws (Nat.land a b)
     else false
   if andHit then true
   else we c ws a ta alo nahi a0 v0a (Nat.lor pmU ub) (Nat.add pmV0 v0b) post
def q26 (c:Cfg) (ws:List (Nat × Nat)):Nat->Nat->PList->Bool
 | _,_,PList.nil=>false
 | preU,Ak,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
  if we c ws a ta alo nahi a0 v0a preU Ak suf then true
  else q26 c ws (Nat.lor preU ua) (Nat.add Ak v0a) suf
def w7 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=>false
 | preU,Ak,pre,PList.cons a ta alo _ _ cw ua a0 v0a _ _ BF Ah _ suf=>
  let hit:=
   !(Nat.beq ta 1)&&!(Nat.beq ta 2)&&
   (let uw:=Nat.land cw alo;
    Nat.beq (Nat.lor (Nat.lor preU BF) uw) c.lok&&
    qb c (Nat.add Ak Ah) (qi c.m0 (Nat.xor a0 c.m0all))&&
    (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
     qj c.all1v ws w&&AB ((w,wt)::qx pre (AS suf))))
  if hit then true
  else w7 c ws AB (Nat.lor preU ua) (Nat.add Ak v0a) ((a,ta)::pre) suf
def kd (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (AB:List (Nat × Nat)->Bool)
  (a ta alo ahi nahi a0 v0a:Nat) (pre:List (Nat × Nat)) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=>false
 | pmC,pmU,pmV0,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 v0b v1b postC BF Ah Dd post=>
  let rC:=Nat.lor pmC postC
  let rV1:=Nat.add pmV1 Dd
  let BU:=Nat.xor c.lok (Nat.lor pmU BF)
  let orHit:=
   if Nat.beq ta 2||Nat.beq tb 2 then false
   else
    let w:=Nat.lor a b
    let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
    if Aq then
     let okA:=Nat.beq (Nat.land BU alo) 0
     let okB:=Nat.beq (Nat.land BU blo) 0
     let rV0:=Nat.add pmV0 Ah
     let v0w:=qi c.m0 (Nat.lor a0 b0)
     if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)))&&
       qj c.all1v ws w&&AB ((w,0)::qx pre (qx mid (AS post))) then true
     else if !(Nat.beq ta 1)&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
          AB ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (AS post))) then true
     else !(Nat.beq tb 1)&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
        AB ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (AS post)))
    else
     Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))&&
     qj c.all1v ws w&&AB ((w,0)::qx pre (qx mid (AS post)))
  if orHit then true
  else
   let andHit:=
    if Nat.beq ta 1||Nat.beq tb 1 then false
    else
     let w:=Nat.land a b
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
     if Aq then
      let okA:=Nat.beq (Nat.land BU nahi) 0
      let okB:=Nat.beq (Nat.land BU nbhi) 0
      let rV0:=Nat.add pmV0 Ah
      let v0w:=qi c.m0 (Nat.land a0 b0)
      if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)))&&
        qj c.all1v ws w&&AB ((w,wt)::qx pre (qx mid (AS post))) then true
      else if Nat.beq ta 0&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
           AB ((w,wt)::(a,0)::qx pre (qx mid (AS post))) then true
      else Nat.beq tb 0&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
         AB ((w,wt)::(b,0)::qx pre (qx mid (AS post)))
     else
      Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))&&
      qj c.all1v ws w&&AB ((w,wt)::qx pre (qx mid (AS post)))
   if andHit then true
   else kd c ws Aq AB a ta alo ahi nahi a0 v0a pre
    (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV0 v0b) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q96 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=>false
 | preC,preU,Ak,BV,pre,PList.cons a ta alo ahi nahi ca ua a0 v0a v1a _ _ _ _ suf=>
  if kd c ws Aq AB a ta alo ahi nahi a0 v0a pre preC preU Ak BV [] suf then true
  else q96 c ws Aq AB (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add Ak v0a) (Nat.add BV v1a) ((a,ta)::pre) suf
def w6 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=>false
 | preC,preU,Ak,BV,pre,PList.cons a ta alo _ _ ca ua a0 v0a v1a postC BF Ah Dd suf=>
  let hit:=
   if Nat.beq ta 1||Nat.beq ta 2 then false
   else
    let w:=Nat.xor a c.all1v
    let wt:=if Nat.beq ta 3 then 2 else 0
    let uw:=Nat.land ca alo
    let rC:=Nat.lor preC postC
    let rU:=Nat.lor preU BF
    let rV0:=Nat.add Ak Ah
    let rV1:=Nat.add BV Dd
    (Nat.beq (Nat.lor rC ca) c.lok&&
     (Nat.beq (Nat.lor rU uw) c.lok||z3 c (Nat.add rV1 v1a))&&
     qj c.all1v ws w&&AB ((w,wt)::qx pre (AS suf)))||
    (Nat.beq ta 0&&Nat.beq (Nat.lor rU ca) c.lok&&
     qb c (Nat.add rV0 v0a) (qi c.m0 (Nat.xor a0 c.m0all))&&
     qj c.all1v ws w&&AB ((w,0)::(a,0)::qx pre (AS suf)))
  if hit then true
  else w6 c ws AB (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add Ak v0a) (Nat.add BV v1a) ((a,ta)::pre) suf
def kc (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (totV0:Nat) (AB:List (Nat × Nat)->Bool)
  (a ta alo ahi nahi ca a0 v1a:Nat) (pre:List (Nat × Nat)) :
  Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil=>false
 | pmC,pmU,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 _ v1b postC BF _ Dd post=>
  let rC:=Nat.lor pmC postC
  let rV1:=Nat.add pmV1 Dd
  let BU:=Nat.xor c.lok (Nat.lor pmU BF)
  let rest:=qx pre (qx mid (AS post))
  let orHit:=
   if Nat.beq ta 2||Nat.beq tb 2 then false
   else
    let w:=Nat.lor a b
    let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
    let v1w:=yg c.sh1 c.m1 c.m12 w
    let ta':=if Nat.beq ta 3 then 1 else 0
    let tb':=if Nat.beq tb 3 then 1 else 0
    if Aq then
     let okA:=Nat.beq (Nat.land BU alo) 0
     let okB:=Nat.beq (Nat.land BU blo) 0
     (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&AB ((w,0)::rest))||
     (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&AB ((w,0)::(a,ta')::rest))||
     (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&AB ((w,0)::(b,tb')::rest))||
     (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&qb c totV0 (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w&&AB ((w,0)::(a,ta')::(b,tb')::rest))
    else
     (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&AB ((w,0)::rest))||
     (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&AB ((w,0)::(a,ta')::rest))||
     (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&AB ((w,0)::(b,tb')::rest))
  if orHit then true
  else
   let andHit:=
    if Nat.beq ta 1||Nat.beq tb 1 then false
    else
     let w:=Nat.land a b
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
     let v1w:=yg c.sh1 c.m1 c.m12 w
     if Aq then
      let okA:=Nat.beq (Nat.land BU nahi) 0
      let okB:=Nat.beq (Nat.land BU nbhi) 0
      (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&AB ((w,wt)::rest))||
      (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&AB ((w,wt)::(a,0)::rest))||
      (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&AB ((w,wt)::(b,0)::rest))||
      (Nat.beq ta 0&&Nat.beq tb 0&&qb c totV0 (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws w&&AB ((w,0)::ws))
     else
      (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&AB ((w,wt)::rest))||
      (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&AB ((w,wt)::(a,0)::rest))||
      (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&AB ((w,wt)::(b,0)::rest))
   if andHit then true
   else kc c ws Aq totV0 AB a ta alo ahi nahi ca a0 v1a pre
    (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q94 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (totV0:Nat) (AB:List (Nat × Nat)->Bool) :
  Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil=>false
 | preC,preU,BV,pre,PList.cons a ta alo ahi nahi ca ua a0 _ v1a _ _ _ _ suf=>
  if kc c ws Aq totV0 AB a ta alo ahi nahi ca a0 v1a pre preC preU BV [] suf then true
  else q94 c ws Aq totV0 AB (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add BV v1a) ((a,ta)::pre) suf
def w5 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=>false
 | preC,pre,PList.cons a ta _ _ _ ca _ _ _ _ postC _ _ _ suf=>
  let hit:=
   !(Nat.beq ta 1)&&!(Nat.beq ta 2)&&
   (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
    qj c.all1v ws w&&
    ((Nat.beq (Nat.lor (Nat.lor preC postC) ca) c.lok&&AB ((w,wt)::qx pre (AS suf)))||
     (Nat.beq ta 0&&AB ((w,0)::ws))))
  if hit then true
  else w5 c ws AB (Nat.lor preC ca) ((a,ta)::pre) suf
def k9 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta alo ahi ca:Nat) (pre:List (Nat × Nat)):Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=>false
 | pmC,mid,PList.cons b tb blo bhi _ cb _ _ _ _ postC _ _ _ post=>
  let rC:=Nat.lor pmC postC
  let rest:=qx pre (qx mid (AS post))
  let orHit:=
   !(Nat.beq ta 2)&&!(Nat.beq tb 2)&&
   (let w:=Nat.lor a b
    let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
    let ta':=if Nat.beq ta 3 then 1 else 0
    let tb':=if Nat.beq tb 3 then 1 else 0
    qj c.all1v ws w&&
    ((Nat.beq (Nat.lor rC cw) c.lok&&AB ((w,0)::rest))||
     (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&AB ((w,0)::(a,ta')::rest))||
     (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&AB ((w,0)::(b,tb')::rest))||
     (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&AB ((w,0)::(a,ta')::(b,tb')::rest))))
  if orHit then true
  else
   let andHit:=
     !(Nat.beq ta 1)&&!(Nat.beq tb 1)&&
     (let w:=Nat.land a b
      let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
      let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
      qj c.all1v ws w&&
      ((Nat.beq (Nat.lor rC cw) c.lok&&AB ((w,wt)::rest))||
       (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&AB ((w,wt)::(a,0)::rest))||
       (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&AB ((w,wt)::(b,0)::rest))||
       (Nat.beq ta 0&&Nat.beq tb 0&&AB ((w,0)::ws))))
   if andHit then true
   else k9 c ws AB a ta alo ahi ca pre (Nat.lor pmC cb) ((b,tb)::mid) post
def q92 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool) :
  Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=>false
 | preC,pre,PList.cons a ta alo ahi _ ca _ _ _ _ _ _ _ _ suf=>
  if k9 c ws AB a ta alo ahi ca pre preC [] suf then true
  else q92 c ws AB (Nat.lor preC ca) ((a,ta)::pre) suf
def j6 (c:Cfg) (ws:List (Nat × Nat)):Bool:=
 match ws with
 | [(a,_)]=>Nat.beq (Nat.xor a c.all1v) c.goalv
 | [(a,_),(b,_)]=>Nat.beq (Nat.lor a b) c.goalv||Nat.beq (Nat.land a b) c.goalv
 | _=>false
def Ch (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool):Bool:=
 if Nat.beq s 0 then j6 c ws
 else
  let len:=q164 ws
  let slack:=Nat.sub (Nat.add s 2) len
  let (_,totU,totV0,totV1,pl):=kt c ws
  let Aq:=Nat.beq totU c.lok
  match slack with
  | 0=>Aq&&q98 c ws AB 0 0 [] pl
  | 1=>
   let GA:=z3 c totV1
   if GA then w7 c ws AB 0 0 [] pl||q96 c ws Aq AB 0 0 0 0 [] pl
   else Aq&&js c ws AB 0 0 [] pl
  | 2=>w6 c ws AB 0 0 0 0 [] pl||q94 c ws Aq totV0 AB 0 0 0 [] pl
  | _=>w5 c ws AB 0 [] pl||q92 c ws AB 0 [] pl
def BO (c:Cfg) (s:Nat) (ws:List (Nat × Nat)):Bool:=
 if Nat.beq s 0 then j6 c ws
 else
  let len:=q164 ws
  let slack:=Nat.sub (Nat.add s 2) len
  let (_,totU,totV0,totV1,pl):=kt c ws
  let Aq:=Nat.beq totU c.lok
  match slack with
  | 0=>Aq&&q98 c ws (fun _=>true) 0 0 [] pl
  | 1=>
   let GA:=z3 c totV1
   if GA then w7 c ws (fun _=>true) 0 0 [] pl||q96 c ws Aq (fun _=>true) 0 0 0 0 [] pl
   else Aq&&q26 c ws 0 0 pl
  | 2=>w6 c ws (fun _=>true) 0 0 0 0 [] pl||q94 c ws Aq totV0 (fun _=>true) 0 0 0 [] pl
  | _=>w5 c ws (fun _=>true) 0 [] pl||q92 c ws (fun _=>true) 0 [] pl
def q42 (pid:Nat):Nat->Nat->Nat × Nat
 | 0,j=>(0,j)
 | fuel+1,j=>
  let t:=Nat.div (Nat.mul (Nat.add j 1) j) 2
  if Nat.ble t pid then q42 pid fuel (Nat.add j 1)
  else (Nat.sub pid (Nat.div (Nat.mul j (Nat.sub j 1)) 2),j)
def jw:Nat->List (Nat × Nat)->Nat × Nat
 | _,[]=>(0,0)
 | 0,a::_=>a
 | k+1,_::rest=>jw k rest
def q38:Nat->List (Nat × Nat)->List (Nat × Nat)
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::q38 k rest
def q203 (all1v code:Nat) (ws:List (Nat × Nat)):List (Nat × Nat):=
 if Nat.ble code 32 then
  zm (Nat.sub code 1) fun c=>
  zm (Nat.shiftRight c 1) fun i=>
  let save:=Nat.beq (Nat.land c 1) 1
  let (a,ta):=jw i ws
  let wt:=if Nat.beq ta 3 then 2 else 0
  zm (Nat.xor a all1v) fun w=>
  let r:=q38 i ws
  if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
  zm (Nat.sub code 33) fun rem=>
  let kb:=Nat.beq (Nat.land rem 1) 1
  let ka:=Nat.beq (Nat.land (Nat.shiftRight rem 1) 1) 1
  let conj:=Nat.beq (Nat.land (Nat.shiftRight rem 2) 1) 1
  let (i,j):=q42 (Nat.shiftRight rem 3) 16 1
  let (a,ta):=jw i ws
  let (b,tb):=jw j ws
  let r:=q38 i (q38 j ws)
  if conj then
   let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
   zm (Nat.land a b) fun w=>
   let r1:=if kb then (b,0)::r else r
   let r2:=if ka then (a,0)::r1 else r1
   (w,wt)::r2
  else
   zm (Nat.lor a b) fun w=>
   let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
   let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
   (w,0)::r2
def q120 (all1v:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (Nat × Nat)
 | 0,_,_=>xs
 | d+1,s,j=>
  zm (q192 (PT s) j) fun e=>
  zm (Nat.land e 1023) fun code=>
  if Nat.beq code 0 then xs
  else zm (Nat.land (Nat.shiftRight e 10) 8191) fun pidx=>
   q203 all1v code (q120 all1v xs PT d (Nat.add s 1) pidx)
def Rgen (all1v cap:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat) (s j:Nat):List (Nat × Nat):=
 q120 all1v xs PT (Nat.sub cap s) s j
def Cp (shTT salt:Nat) (g0:List (Nat × Nat × Nat × Nat))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool:=
 let ztt:=q72 shTT zs
 zm (q75 salt ztt) fun h0=>
 zm (q85 NN FL HT s h0) fun j0=>
 if !(Nat.beq j0 999999)&&jk ztt (Rtt s j0) then true
 else
  let ztt1:=wx g0 ztt
  zm (q75 salt ztt1) fun h1=>
  zm (q85 NN FL HT s h1) fun j1=>
  !(Nat.beq j1 999999)&&jk ztt1 (Rtt s j1)
def vm (salt:Nat) (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat):List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->Bool
 | [],ztt=>
  zm (q75 salt ztt) fun h=>
  zm (q85 NN FL HT s h) fun j=>
  !(Nat.beq j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt=>
  zm (q75 salt ztt) fun h=>
  zm (q85 NN FL HT s h) fun j=>
  if !(Nat.beq j 999999)&&jk ztt (Rtt s j) then true
  else vm salt Rtt NN FL HT s rest (wx g ztt)
def Bz (shTT salt:Nat) (path:List (List (Nat × Nat × Nat × Nat)))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool:=
 vm salt Rtt NN FL HT s path (q72 shTT zs)
def CO (shTT salt:Nat) (gens:List (List (Nat × Nat × Nat × Nat)))
  (aut:Nat->List (Nat × Nat × Nat × Nat))
  (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT PT:Nat->Nat)
  (s:Nat) (zs:List (Nat × Nat)):Bool:=
 let zsc:=q186 gens (q72 shTT zs)
 zm (q75 salt zsc) fun h=>
 zm (q85 NN FL HT s h) fun j=>
 if Nat.beq j 999999 then false
 else
  zm (Nat.shiftRight (q192 (PT s) j) 23) fun aidx=>
  jk zsc (wx (aut aidx) (Rtt s j))
def bar (cfg:Cfg) (BH:Nat->List (Nat × Nat)->Bool) (R:Nat->Nat->List (Nat × Nat)):Nat->Nat->Bool
 | 0,i=>match R 0 i with
  | [(w,_)]=> !(Nat.beq w cfg.goalv)
  | _=>true
 | s+1,i=>
  let ws:=R (Nat.add s 1) i
  !(Ch cfg s ws fun zs=>
   !(BH s zs)&&(Nat.beq s 0||BO cfg (Nat.sub s 1) zs))
def span (f:Nat->Bool):Nat->Nat->Bool
 | 0,_=>true
 | n+1,i=>f i&&span f n (Nat.add i 1)
def q1 (n r:Nat):Fin n->Bool:=fun i=>r.testBit i.val
def q146 {n:Nat} (x:Fin n->Bool):Nat:=
 (List.finRange n).foldr (fun i acc=>if x i then acc|||(1<<<i.val) else acc) 0
lemma qp {m:Nat} (hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero=>contradiction
 | succ k=>simp [Nat.testBit_succ]
lemma z7 {x m:Nat} (h:x.testBit m=true) :
  (x/2^m)%2=1:=by
 rw [Nat.testBit_eq_decide_div_mod_eq] at h
 exact of_decide_eq_true h
lemma z5 {x m:Nat} (h:x.testBit m=false) :
  (x/2^m)%2=0:=by
 rw [Nat.testBit_eq_decide_div_mod_eq] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat} (h:x.testBit m=true) : 2^m<=x:=by
 have h1:=z7 h
 have h2 : 1<=x/2^m:=by generalize x/2^m=q at h1⊢;omega
 have h3:=Nat.mul_le_mul_right (2^m) h2
 have h4:=Nat.div_mul_le_self x (2^m)
 omega
lemma vz {y m:Nat} (h:y.testBit m=false) :
  y%2^(m+1)<2^m:=by
 have h0:(y/2^m)%2=0:=z5 h
 have h1:y%2^(m+1)/2^m=(y/2^m)%2:=by
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
 have h2:y%2^(m+1)/2^m=0:=by rw [h1,h0]
 exact (Nat.div_eq_zero_iff.1 h2).resolve_left (Nat.ne_of_gt (n2P m))
lemma vk {y m:Nat} (h:y.testBit m=false) (k:Nat) :
  (y+2^m).testBit k=if k=m then true else y.testBit k:=by
 by_cases hkm:k=m
 ·
  subst hkm
  have h0:=z5 h
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_right _ (n2P k)]
  simp;omega
 ·
  simp only [hkm,↓reduceIte]
  by_cases hlt:k<m
  ·
   have hdv : 2^m=2^k*2^(m-k):=by
    rw [←Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hlt)]
   have hge : 1<=m-k:=by omega
   have hev : 2^(m-k)%2=0:=by
    obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le' hge
    rw [hq,Nat.pow_succ];omega
   rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,hdv,
     Nat.mul_comm (2^k),Nat.add_mul_div_right _ _ (n2P k)]
   have:(y/2^k+2^(m-k))%2=(y/2^k)%2:=by omega
   rw [this]
  ·
   have hge:m+1<=k:=by omega
   have Kt:y%2^(m+1)+2^m<2^(m+1):=by
    have hltm:=vz h
    have hpw : 2^(m+1)=2^m*2:=Nat.pow_succ 2 m
    omega
   have LY:(y+2^m)/2^(m+1)=y/2^(m+1):=by
    have hd:y=2^(m+1)*(y/2^(m+1))+y%2^(m+1):=
     (Nat.div_add_mod y (2^(m+1))).symm
    conv_lhs=>rw [hd,nAA]
    rw [Nat.mul_add_div (n2P (m+1)),Nat.div_eq_of_lt Kt,nAZ]
   have MA : 2^k=2^(m+1)*2^(k-(m+1)):=by
    rw [←Nat.pow_add,Nat.add_sub_cancel' hge]
   rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,MA,
     ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,LY]
lemma qs {y m:Nat} (h:y.testBit m=false) :
  y+2^m=y^^^2^m:=by
 apply nEQ;intro k
 rw [vk h,nTX,Nat.testBit_two_pow]
 by_cases hkm:k=m
 . subst hkm;simp [h]
 . simp [hkm,Ne.symm hkm]
lemma jl {n:Nat} (x:Fin n->Bool) (k:Nat) :
  (q146 x).testBit k=if h:k<n then x ⟨k,h⟩ else false:=by
 have Gq:∀(l:List (Fin n)),l.Nodup->
   (l.foldr (fun i acc=>if x i then acc|||(1<<<i.val) else acc) 0).testBit k=
   if h:k<n then (if ⟨k,h⟩∈l then x ⟨k,h⟩ else false) else false:=by
  intro l hnd
  induction l with
  | nil=>simp
  | cons a t ih=>
   obtain ⟨hat,hndt⟩:=List.nodup_cons.1 hnd
   simp only [lFC]
   have iht:=ih hndt
   by_cases hxa:x a=true
   ·
    simp only [hxa,↓reduceIte,nTO,Nat.testBit_shiftLeft,iht]
    by_cases hk:k<n
    ·
     simp only [hk,↓reduceDIte,lMM]
     by_cases heq:(⟨k,hk⟩:Fin n)=a
     . subst heq;simp [hxa]
     ·
      have hne:k≠a.val:=fun e=>heq (Fin.ext e)
      have h0:(decide (a.val<=k)&&(1:Nat).testBit (k-a.val))=false:=by
       cases hle:decide (a.val<=k)
       . simp
       ·
        have Ki:a.val<=k:=of_decide_eq_true hle
        simp [qp (by omega:k-a.val≠0)]
      simp [heq,h0]
    ·
     have hne:a.val<k:=by omega
     simp [hk,qp (by omega:k-a.val≠0)]
   ·
    simp only [hxa,bFT,↓reduceIte,iht]
    by_cases hk:k<n
    ·
     simp only [hk,↓reduceDIte,lMM]
     by_cases heq:(⟨k,hk⟩:Fin n)=a
     . rw [heq];simp [hat,hxa]
     . simp [heq]
    . simp [hk]
 have h:=Gq (List.finRange n) (List.nodup_finRange n)
 simpa [q146,List.mem_finRange] using h
lemma q178 {n:Nat} (x:Fin n->Bool):q146 x<2^n:=by
 apply Nat.lt_pow_two_of_testBit
 intro k hk
 rw [jl]
 simp [show ¬ k<n by omega]
lemma q57 {n:Nat} (x:Fin n->Bool):q1 n (q146 x)=x:=by
 funext i
 simp [q1,jl,i.isLt]
def BI {n:Nat} (rows:List Nat) (f:BFn n):Nat:=
 rows.foldr (fun r acc=>acc*2+if f (q1 n r) then 1 else 0) 0
def BB (n:Nat) (f:BFn n):Nat:=BI (List.range (2^n)) f
lemma z8 {n:Nat} (rows:List Nat) (f:BFn n) (i:Nat) :
  (BI rows f).testBit i=match rows[i]? with | some r=>f (q1 n r) | none=>false:=by
 induction rows generalizing i with
 | nil=>simp [BI]
 | cons r rest ih=>
  have LU:BI (r::rest) f=BI rest f*2+if f (q1 n r) then 1 else 0:=rfl
  rw [LU]
  cases i with
  | zero=>
   cases h:f (q1 n r)<;>simp [h,Nat.testBit_zero]
  | succ k=>
   rw [Nat.testBit_succ]
   have hd:(BI rest f*2+if f (q1 n r) then 1 else 0)/2=BI rest f:=by
    cases h:f (q1 n r)<;>simp only [h,↓reduceIte,bFT]<;>omega
   rw [hd]
   exact ih k
lemma q39 {n:Nat} (rows:List Nat):BI (n:=n) rows (fun _=>false)=0:=by
 apply nEQ;intro i
 rw [z8];cases rows[i]?<;>simp
lemma q177 {n:Nat} (rows:List Nat):BI (n:=n) rows (fun _=>true)=2^rows.length-1:=by
 apply nEQ;intro i
 rw [z8,nTB]
 by_cases hi:i<rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q160 {n:Nat} (rows:List Nat) (f:BFn n) :
  BI rows (BE f)=Nat.xor (BI rows f) (2^rows.length-1):=by
 apply nEQ;intro i
 rw [nXO,nTX,z8,z8,nTB]
 by_cases hi:i<rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi,BE]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q143 {n:Nat} (rows:List Nat) (f g:BFn n) :
  BI rows (AU f g)=Nat.land (BI rows f) (BI rows g):=by
 apply nEQ;intro i
 rw [nLA,nTA,z8,z8,z8]
 cases rows[i]?<;>simp [AU]
lemma q144 {n:Nat} (rows:List Nat) (f g:BFn n) :
  BI rows (AV f g)=Nat.lor (BI rows f) (BI rows g):=by
 apply nEQ;intro i
 rw [nLO,nTO,z8,z8,z8]
 cases rows[i]?<;>simp [AV]
lemma vr {n:Nat} (f:BFn n) (r:Nat) :
  (BB n f).testBit r=if r<2^n then f (q1 n r) else false:=by
 unfold BB;rw [z8]
 by_cases hr:r<2^n
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma yc {n:Nat}:Function.Injective (BB n):=by
 intro f g h
 funext x
 have h1:=congrArg (fun m=>m.testBit (q146 x)) h
 rw [vr,vr] at h1
 simp only [q178 x,↓reduceIte,q57] at h1
 exact h1
lemma q116 {n:Nat} (pre:List Nat) (f:BFn n) :
  Nat.shiftRight (BI (pre++List.range (2^n)) f) pre.length=BB n f:=by
 apply nEQ;intro i
 change ((BI (pre++List.range (2^n)) f)>>>pre.length).testBit i=(BB n f).testBit i
 rw [Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow,z8,vr]
 rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
 by_cases hi:i<2^n
 . rw [List.getElem?_eq_getElem (by simp [hi])];simp [hi]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hi]
lemma q89 {n:Nat} (pre:List Nat) :
  Function.Injective (BI (n:=n) (pre++List.range (2^n))):=by
 intro f g h
 apply yc
 rw [←q116 pre f,←q116 pre g,h]
def yh {n:Nat} (i j:Fin n) (x:Fin n->Bool):Fin n->Bool:=
 fun k=>x (if k=i then j else if k=j then i else k)
lemma q104 {n:Nat} (i j:Fin n) (x:Fin n->Bool) :
  yh i j (yh i j x)=x:=by
 funext k;unfold yh
 by_cases h1:k=i
 . rw [h1];by_cases h2:j=i<;>simp [h2]
 ·
  by_cases h2:k=j
  . rw [h2];simp [Ne.symm h1]
  . simp [h1,h2]
def yu (i j r:Nat):Nat:=
 let bi:=r.testBit i
 let bj:=r.testBit j
 if bi==bj then r else Nat.xor r (Nat.lor (1<<<i) (1<<<j))
lemma q162 {n i j r:Nat} (hi:i<n) (hj:j<n) (hr:r<2^n) :
  yu i j r<2^n:=by
 unfold yu;dsimp only
 split
 . exact hr
 ·
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [nXO,nTX,nLO,nTO,
   Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  have hr0:r.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hk))
  simp [hr0,qp (by omega:k-i≠0),qp (by omega:k-j≠0)]
lemma z9 {n i j r:Nat} (hi:i<n) (hj:j<n) :
  q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,hj⟩ (q1 n r):=by
 funext k
 simp only [q1,yh,yu]
 by_cases heq:r.testBit i=r.testBit j
 ·
  simp only [heq,beq_self_eq_true,↓reduceIte]
  by_cases hki:k=⟨i,hi⟩
  . rw [hki];simp [heq]
  ·
   by_cases hkj:k=⟨j,hj⟩
   . rw [hkj];split<;>simp [heq]
   . simp [hki,hkj]
 ·
  have hbeq:(r.testBit i==r.testBit j)=false:=beq_false_of_ne heq
  simp only [hbeq,bFT,↓reduceIte,nXO,nTX,nLO,
   nTO,Nat.testBit_shiftLeft]
  by_cases hki:k=⟨i,hi⟩
  ·
   subst hki
   simp only [↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
   cases h1:r.testBit i<;>cases h2:r.testBit j<;>simp_all
  ·
   by_cases hkj:k=⟨j,hj⟩
   ·
    subst hkj
    simp only [hki,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
    cases h1:r.testBit i<;>cases h2:r.testBit j<;>simp_all
   ·
    have h1:k.val≠i:=fun e=>hki (Fin.ext e)
    have h2:k.val≠j:=fun e=>hkj (Fin.ext e)
    have hb:∀m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val-m))=false:=by
     intro m hne
     cases hle:decide (m<=k.val)
     . simp
     ·
      have Ki:m<=k.val:=of_decide_eq_true hle
      simp [qp (by omega:k.val-m≠0)]
    simp [hki,hkj,hb i h1,hb j h2]
def w9 (n i j:Nat):Nat × Nat × Nat × Nat:=
 let d:=2^j-2^i
 let N:=2^n
 let m01:=(List.range N).foldr (fun x acc=>acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let m10:=(List.range N).foldr (fun x acc=>acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let mEq:=(List.range N).foldr (fun x acc=>acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,m01,m10,mEq)
lemma jx (N:Nat) (P:Nat->Bool) (r:Nat) :
  ((List.range N).foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r=
  if r<N then P r else false:=by
 have Gq:∀(l:List Nat) (r:Nat),
   (l.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r=
   match l[r]? with | some x=>P x | none=>false:=by
  intro l
  induction l with
  | nil=>intro r;simp
  | cons a t ih=>
   intro r;simp only [lFC]
   cases r with
   | zero=>cases h:P a<;>simp [h,Nat.testBit_zero]
   | succ k=>
    rw [Nat.testBit_succ]
    have hd:((t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0)/2
      =t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0:=by
     cases P a<;>simp only [↓reduceIte,bFT]<;>omega
    rw [hd];exact ih k
 rw [Gq]
 by_cases hr:r<N
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma j3 {n i j:Nat} (hij:i<j) (hjn:j<n) (g:BFn n) :
  q76 (w9 n i j) (BB n g)=
   BB n (fun x=>g (yh ⟨i,by omega⟩ ⟨j,hjn⟩ x)):=by
 have hi:i<n:=by omega
 have MA : 2^i<2^j:=Nat.pow_lt_pow_right (by omega) hij
 have Gf:∀x m,x.testBit m=true->x-2^m+2^m=x/\(x-2^m).testBit m=false:=by
  intro x m hm
  have hle : 2^m<=x:=zg hm
  refine ⟨Nat.sub_add_cancel hle,?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hd:(x-2^m)/2^m=x/2^m-1:=by
   have h1:x=(x-2^m)+2^m:=(Nat.sub_add_cancel hle).symm
   have h2:((x-2^m)+2^m)/2^m=(x-2^m)/2^m+1:=
    Nat.add_div_right (x-2^m) (n2P m)
   rw [←h1] at h2;rw [h2];simp
  have hm1:=z7 hm
  rw [hd];simp;generalize x/2^m=q at hm1⊢;omega
 have JU:∀(a b:Nat),a<b->b<n->∀x<2^n,
   (x.testBit a=false->x.testBit b=true->x-(2^b-2^a)=yu a b x)/\
   (x.testBit a=true->x.testBit b=false->x+(2^b-2^a)=yu a b x):=by
  intro a b hab hbn x _
  have hpa : 2^a<2^b:=Nat.pow_lt_pow_right (by omega) hab
  have hsh:∀(m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k-m))=decide (m=k):=by
   intro m k
   by_cases hmk:m=k
   . subst hmk;simp
   ·
    cases hle:decide (m<=k)
    . simp [hmk]
    ·
     have Ki:m<=k:=of_decide_eq_true hle
     simp [hmk,qp (by omega:k-m≠0)]
  constructor
  ·
   intro ha0 hb1
   have ⟨DF,FE⟩:=Gf x b hb1
   have JS:(x-2^b).testBit a=false:=by
    have h2:=qs FE
    rw [DF] at h2
    have htb:=congrArg (fun z=>z.testBit a) h2
    rw [nTX,Nat.testBit_two_pow,ha0] at htb
    have hba:b≠a:=by omega
    simp [hba] at htb;exact htb
   have h2:x-(2^b-2^a)=(x-2^b)+2^a:=by
    conv_lhs=>rw [←DF]
    rw [Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt hpa)]
   rw [h2]
   apply nEQ;intro k
   have h1:x=(x-2^b)^^^2^b:=by rw [←qs FE,DF]
   have h3:(x-2^b)+2^a=(x-2^b)^^^2^a:=qs JS
   unfold yu;dsimp only
   simp only [ha0,hb1]
   change ((x-2^b)+2^a).testBit k=(Nat.xor x (Nat.lor (1<<<a) (1<<<b))).testBit k
   rw [h3]
   conv_rhs=>rw [h1]
   rw [nXO,nLO,nTX,nTX,nTX,
     nTO,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow,
     Nat.testBit_two_pow,hsh a k,hsh b k]
   by_cases hka:a=k<;>by_cases hkb:b=k<;>try omega
   . subst hka;simp [show b≠a by omega]
   . subst hkb;simp [show a≠b by omega]
   . simp [hka,hkb]
  ·
   intro ha1 hb0
   have ⟨DF,FE⟩:=Gf x a ha1
   have JT:(x-2^a).testBit b=false:=by
    have h2:=qs FE
    rw [DF] at h2
    have htb:=congrArg (fun z=>z.testBit b) h2
    rw [nTX,Nat.testBit_two_pow,hb0] at htb
    have hab':a≠b:=by omega
    simp [hab'] at htb;exact htb
   have h2:x+(2^b-2^a)=(x-2^a)+2^b:=by
    conv_lhs=>rw [←DF]
    rw [nAA,Nat.add_sub_cancel' (le_of_lt hpa)]
   rw [h2]
   apply nEQ;intro k
   have h1:x=(x-2^a)^^^2^a:=by rw [←qs FE,DF]
   have h3:(x-2^a)+2^b=(x-2^a)^^^2^b:=qs JT
   unfold yu;dsimp only
   simp only [ha1,hb0]
   change ((x-2^a)+2^b).testBit k=(Nat.xor x (Nat.lor (1<<<a) (1<<<b))).testBit k
   rw [h3]
   conv_rhs=>rw [h1]
   rw [nXO,nLO,nTX,nTX,nTX,
     nTO,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow,
     Nat.testBit_two_pow,hsh a k,hsh b k]
   by_cases hka:a=k<;>by_cases hkb:b=k<;>try omega
   . subst hka;simp [show b≠a by omega]
   . subst hkb;simp [show a≠b by omega]
   . simp [hka,hkb]
 have HY:(2^(j-i)-1)%2=1:=by
  have hge : 1<=j-i:=by omega
  have hev : 2^(j-i)%2=0:=by
   obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' hge
   rw [hm,Nat.pow_succ];omega
  have Ge : 2<=2^(j-i):=by
   have:=Nat.pow_le_pow_right (by omega : 0<2) hge;simpa using this
  omega
 have EX:∀r,(r+(2^j-2^i)).testBit i=!(r.testBit i):=by
  intro r
  have hdv : 2^j-2^i=2^i*(2^(j-i)-1):=by
   rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
  have h1:(r+(2^j-2^i))/2^i=r/2^i+(2^(j-i)-1):=by
   rw [hdv,Nat.mul_comm,Nat.add_mul_div_right _ _ (n2P i)]
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,h1]
  generalize r/2^i=q;generalize 2^(j-i)-1=c at HY⊢
  cases hq:decide (q%2=1)
  ·
   have:q%2=0:=by have:=of_decide_eq_false hq;omega
   simp;omega
  ·
   have:q%2=1:=of_decide_eq_true hq
   simp;omega
 have DX:∀r,2^j-2^i<=r->(r-(2^j-2^i)).testBit i=!(r.testBit i):=by
  intro r hle
  have hdv : 2^j-2^i=2^i*(2^(j-i)-1):=by
   rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
  have h1:(r-(2^j-2^i))/2^i=r/2^i-(2^(j-i)-1):=by
   have h2:r=(r-(2^j-2^i))+(2^j-2^i):=(Nat.sub_add_cancel hle).symm
   have h3:((r-(2^j-2^i))+2^i*(2^(j-i)-1))/2^i
     =(r-(2^j-2^i))/2^i+(2^(j-i)-1):=by
    rw [Nat.mul_comm (2^i),Nat.add_mul_div_right _ _ (n2P i)]
   rw [←hdv,←h2] at h3;rw [h3,Nat.add_sub_cancel]
  have El : 2^(j-i)-1<=r/2^i:=by
   rw [hdv] at hle
   exact (Nat.le_div_iff_mul_le (n2P i)).2 (by rw [Nat.mul_comm];exact hle)
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,h1]
  generalize r/2^i=q at El⊢;generalize 2^(j-i)-1=c at HY El⊢
  cases hq:decide (q%2=1)
  ·
   have:q%2=0:=by have:=of_decide_eq_false hq;omega
   simp;omega
  ·
   have:q%2=1:=of_decide_eq_true hq
   simp;omega
 have JR:∀(x d k:Nat),(Nat.shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k-d)):=by
  intro x d k
  change (x<<<d).testBit k=_
  rw [Nat.testBit_shiftLeft]
 apply nEQ
 intro r
 unfold q76 w9
 simp only [nLO,nLA,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,
  nTO,nTA,Nat.testBit_div_two_pow,JR,
  jx,vr]
 by_cases hr:r<2^n
 ·
  simp only [hr,↓reduceIte]
  have hsw:=JU i j hij hjn r hr
  cases hri:r.testBit i<;>cases hrj:r.testBit j
  ·
   have KG:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
    rw [←z9 hi hjn];unfold yu;simp [hri,hrj]
   rw [KG]
   have IZ:(r+(2^j-2^i)).testBit i=true:=by rw [EX,hri];rfl
   have FF : 2^j-2^i<=r->(r-(2^j-2^i)).testBit i=true:=by
    intro hle;rw [DX r hle,hri];rfl
   have HC : 2^j-2^i<=r->(r-(2^j-2^i)).testBit j=true:=by
    intro hle
    have h1:(r-(2^j-2^i))+2^j=r+2^i:=by omega
    have El : 1<=r/2^j:=by
     have Ia:r/2^j≠0:=by
       intro hz
       have hlt:r<2^j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (n2P j))
       have IX:r-(2^j-2^i)<2^i:=by omega
       have hbi:(r-(2^j-2^i)).testBit i=false:=Nat.testBit_lt_two_pow IX
       have:=FF hle;rw [hbi] at this;cases this
     generalize r/2^j=q at Ia⊢;omega
    have Ii:(r-(2^j-2^i))/2^j=r/2^j-1:=by
     have h2:(r+2^i)/2^j=r/2^j:=by
       have Kt:r%2^j+2^i<2^j:=by
        have hm0:(r%2^j).testBit i=false:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
        have hlt1:r%2^j<2^j:=Nat.mod_lt r (n2P j)
        apply Nat.lt_pow_two_of_testBit;intro k hk
        rw [vk hm0]
        have hne:k≠i:=by omega
        simp only [hne,↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hk))
       have FZ:r=2^j*(r/2^j)+r%2^j:=(Nat.div_add_mod r (2^j)).symm
       conv_lhs=>rw [FZ,nAA]
       rw [Nat.mul_add_div (n2P j),Nat.div_eq_of_lt Kt,nAZ]
     have h3:((r-(2^j-2^i))+2^j)/2^j=(r-(2^j-2^i))/2^j+1:=
       Nat.add_div_right _ (n2P j)
     rw [h1,h2] at h3;omega
    have hrj0:=z5 hrj
    rw [Nat.testBit_eq_decide_div_mod_eq,Ii];simp
    generalize r/2^j=q at El hrj0⊢;omega
   have FI:((if r+(2^j-2^i)<2^n then g (q1 n (r+(2^j-2^i))) else false)&&
     (if r+(2^j-2^i)<2^n then !((r+(2^j-2^i)).testBit i)&&(r+(2^j-2^i)).testBit j else false))=false:=by
    split<;>simp [IZ]
   have FJ:(decide (2^j-2^i<=r)&&
     ((if r-(2^j-2^i)<2^n then g (q1 n (r-(2^j-2^i))) else false)&&
      (if r-(2^j-2^i)<2^n then (r-(2^j-2^i)).testBit i&&!((r-(2^j-2^i)).testBit j) else false)))=false:=by
    by_cases hle : 2^j-2^i<=r
    . simp [hle,show r-(2^j-2^i)<2^n by omega,HC hle]
    . simp [hle]
   rw [FI,FJ];simp
  ·
   have Lk : 2^j<=r:=zg hrj
   have hle : 2^j-2^i<=r:=le_trans (Nat.sub_le _ _) Lk
   have Da:r-(2^j-2^i)=yu i j r:=hsw.1 hri hrj
   have HD:r-(2^j-2^i)<2^n:=by omega
   have Il:(r-(2^j-2^i)).testBit i=true:=by
    rw [Da];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
    simpa [q1,yh,hrj] using this
   have Im:(r-(2^j-2^i)).testBit j=false:=by
    rw [Da];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
    simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
   have Km:(r+(2^j-2^i)).testBit i=true:=by rw [EX,hri];rfl
   have FI:((if r+(2^j-2^i)<2^n then g (q1 n (r+(2^j-2^i))) else false)&&
     (if r+(2^j-2^i)<2^n then !((r+(2^j-2^i)).testBit i)&&(r+(2^j-2^i)).testBit j else false))=false:=by
    split<;>simp [Km]
   rw [FI]
   simp [hle,HD,Il,Im]
   rw [Da,z9 hi hjn]
  ·
   have Da:r+(2^j-2^i)=yu i j r:=hsw.2 hri hrj
   have HD:r+(2^j-2^i)<2^n:=by rw [Da];exact q162 hi hjn hr
   have Il:(r+(2^j-2^i)).testBit i=false:=by
    rw [Da];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
    simpa [q1,yh,hrj] using this
   have Im:(r+(2^j-2^i)).testBit j=true:=by
    rw [Da];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
    simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
   have FF : 2^j-2^i<=r->(r-(2^j-2^i)).testBit i=false:=by
    intro hle;rw [DX r hle,hri];rfl
   have FJ:(decide (2^j-2^i<=r)&&
     ((if r-(2^j-2^i)<2^n then g (q1 n (r-(2^j-2^i))) else false)&&
      (if r-(2^j-2^i)<2^n then (r-(2^j-2^i)).testBit i&&!((r-(2^j-2^i)).testBit j) else false)))=false:=by
    by_cases hle : 2^j-2^i<=r
    . simp [hle,show r-(2^j-2^i)<2^n by omega,FF hle]
    . simp [hle]
   rw [FJ]
   simp [HD,Il,Im]
   rw [Da,z9 hi hjn]
  ·
   have KH:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
    rw [←z9 hi hjn];unfold yu;simp [hri,hrj]
   rw [KH]
   have Kn:(r+(2^j-2^i)).testBit j=false:=by
    have hle_i : 2^i<=r:=zg hri
    have Ij:(r-2^i)/2^j=r/2^j:=by
     have hm1:(r%2^j).testBit i=true:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
     have hmod_i : 2^i<=r%2^j:=zg hm1
     have FZ:r=2^j*(r/2^j)+r%2^j:=(Nat.div_add_mod r (2^j)).symm
     have AY:r-2^i=2^j*(r/2^j)+(r%2^j-2^i):=by omega
     have hlt:r%2^j-2^i<2^j:=lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt r (n2P j))
     rw [AY,Nat.mul_add_div (n2P j),Nat.div_eq_of_lt hlt,nAZ]
    have h1:r+(2^j-2^i)=(r-2^i)+2^j:=by omega
    rw [Nat.testBit_eq_decide_div_mod_eq,h1,Nat.add_div_right _ (n2P j),Ij]
    have hr1:=z7 hrj
    simp;omega
   have FF : 2^j-2^i<=r->(r-(2^j-2^i)).testBit i=false:=by
    intro hle;rw [DX r hle,hri];rfl
   have FI:((if r+(2^j-2^i)<2^n then g (q1 n (r+(2^j-2^i))) else false)&&
     (if r+(2^j-2^i)<2^n then !((r+(2^j-2^i)).testBit i)&&(r+(2^j-2^i)).testBit j else false))=false:=by
    split<;>simp [Kn]
   have FJ:(decide (2^j-2^i<=r)&&
     ((if r-(2^j-2^i)<2^n then g (q1 n (r-(2^j-2^i))) else false)&&
      (if r-(2^j-2^i)<2^n then (r-(2^j-2^i)).testBit i&&!((r-(2^j-2^i)).testBit j) else false)))=false:=by
    by_cases hle : 2^j-2^i<=r
    . simp [hle,show r-(2^j-2^i)<2^n by omega,FF hle]
    . simp [hle]
   rw [FI,FJ];simp
 ·
  have hge1 : ¬ (r+(2^j-2^i)<2^n):=by omega
  simp only [hr,hge1,↓reduceIte,Bool.and_false,Bool.false_or]
  by_cases hle : 2^j-2^i<=r
  ·
   by_cases IX:r-(2^j-2^i)<2^n
   ·
    have HC:(r-(2^j-2^i)).testBit j=true:=by
     have hge_q : 2^(n-j)-1<=(r-(2^j-2^i))/2^j:=by
       have h1 : 2^j*(2^(n-j)-1)=2^n-2^j:=by
        rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
       have h2 : 2^n-2^j<=r-(2^j-2^i):=
        le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega : 2^n<=r) _)
       exact (Nat.le_div_iff_mul_le (n2P j)).2 (by rw [Nat.mul_comm,h1];exact h2)
     have hlt_q:(r-(2^j-2^i))/2^j<2^(n-j):=by
       have h1 : 2^n=2^j*2^(n-j):=by
        rw [←Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
       exact (Nat.div_lt_iff_lt_mul (n2P j)).2 (by rw [Nat.mul_comm,←h1];exact IX)
     have LZ:(r-(2^j-2^i))/2^j=2^(n-j)-1:=by omega
     rw [Nat.testBit_eq_decide_div_mod_eq,LZ]
     have Jk : 1<=n-j:=by omega
     have hev : 2^(n-j)%2=0:=by
       obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' Jk
       rw [hm,Nat.pow_succ];omega
     have Ge : 2<=2^(n-j):=by
       have:=Nat.pow_le_pow_right (by omega : 0<2) Jk;simpa using this
     simp;omega
    simp [hle,IX,HC]
   . simp [hle,IX]
  . simp [hle]
def q163 (n:Nat) (ps:List (Nat × Nat)):List (Nat × Nat × Nat × Nat):=
 ps.map fun p=>w9 n p.1 p.2
def kq (n:Nat) (ps:List (Nat × Nat)):Bool:=
 ps.all fun p=>decide (p.1<p.2)&&decide (p.2<n)
def zc {n:Nat}:List (Nat × Nat)->(Fin n->Bool)->(Fin n->Bool)
 | [],x=>x
 | (i,j)::rest,x=>
  if h:i<n/\j<n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
  else zc rest x
lemma wv {n:Nat} (ps:List (Nat × Nat)) (x:Fin n->Bool) :
  zc ps.reverse (zc ps x)=x:=by
 have LT:∀(a b:List (Nat × Nat)) (y:Fin n->Bool),
   zc (a++b) y=zc a (zc b y):=by
  intro a;induction a with
  | nil=>intro b y;rfl
  | cons p t ih=>
   intro b y;rcases p with ⟨i,j⟩
   simp only [lCA,zc];split<;>rw [ih]
 induction ps generalizing x with
 | nil=>rfl
 | cons p t ih=>
  rcases p with ⟨i,j⟩
  simp only [lRC,LT,zc]
  split
  ·
   rename_i h
   rw [q104,ih]
  . exact ih x
lemma jm {n:Nat} (ps:List (Nat × Nat)) (hv:kq n ps=true) (g:BFn n) :
  ym (q163 n ps) (BB n g)=BB n (fun x=>g (zc ps x)):=by
 induction ps generalizing g with
 | nil=>rfl
 | cons p rest ih=>
  rcases p with ⟨i,j⟩
  simp only [kq,List.all_cons,bAT,decide_eq_true_eq] at hv
  obtain ⟨⟨hij,hjn⟩,Ig⟩:=hv
  change ym (w9 n i j::q163 n rest) (BB n g)=_
  simp only [ym]
  rw [j3 hij hjn g,ih Ig]
  congr 1;funext x
  have hlt:i<n/\j<n:=by omega
  simp only [zc]
  split
  . rfl
  . contradiction
def vh {n:Nat} (f:BFn n) (sws:List (Nat × Nat × Nat × Nat)):Prop:=
 ∃π:(Fin n->Bool)->(Fin n->Bool),
  Function.Bijective π/\(∀x,f (π x)=f x)/\
  ∀g:BFn n,ym sws (BB n g)=BB n (fun x=>g (π x))
lemma kw {n:Nat} (f:BFn n) (ps:List (Nat × Nat))
  (hv:kq n ps=true)
  (Cs:ym (q163 n ps) (BB n f)=BB n f) :
  vh f (q163 n ps):=by
 refine ⟨zc ps,?_,?_,fun g=>jm ps hv g⟩
 ·
  constructor
  ·
   intro x y h
   have:=congrArg (zc ps.reverse) h
   simpa [wv] using this
  ·
   intro y
   refine ⟨zc ps.reverse y,?_⟩
   have:=wv ps.reverse y
   simpa using this
 ·
  intro x
  rw [jm ps hv f] at Cs
  exact congrFun (yc Cs) x
lemma q138 {n:Nat} (f:BFn n):vh f []:=
 ⟨id,Function.bijective_id,fun _=>rfl,fun _=>rfl⟩
lemma wp {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (π:(Fin n->Bool)->(Fin n->Bool)) (Ew:Function.Bijective π) (Cs:∀x,f (π x)=f x)
  (h:AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s ws) :
  AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s
   (ws.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 let φ:BFn n->BFn n:=fun g x=>g (π x)
 have hφ:Function.Injective φ:=by
  intro g1 g2 heq;funext y
  obtain ⟨x,rfl⟩:=Ew.2 y
  exact congrFun heq x
 exact @AN.map (BFn n) (BFn n) φ hφ
  BE AU AV (fun _=>false) (fun _=>true) f
  BE AU AV (fun _=>false) (fun _=>true) f
  rfl rfl (funext Cs) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) s ws h
def z6 (x i:Nat):Nat:=(x/64^i)%64
lemma q185 (i:Nat) : 64^i=2^(6*i):=by
 rw [show (64:Nat)=2^6 by decide,←Nat.pow_mul]
lemma qo (x i k:Nat) :
  (z6 x i).testBit k=if k<6 then x.testBit (6*i+k) else false:=by
 unfold z6
 rw [q185,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases hk:k<6
 . simp [hk,nAC]
 . simp [hk]
lemma wg {x y:Nat} (h:∀i,z6 x i=z6 y i):x=y:=by
 apply nEQ;intro k
 have h1:=congrArg (fun z=>z.testBit (k%6)) (h (k/6))
 have hm:k%6<6:=Nat.mod_lt k (by decide)
 rw [qo,qo] at h1
 simp only [hm,↓reduceIte,Nat.div_add_mod] at h1
 exact h1
lemma z1 (x i:Nat):z6 (x/64) i=z6 x (i+1):=by
 unfold z6
 rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (64^i) 64]
lemma q24:∀{x y:Nat},(∀i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h
 induction hn:x+y using Nat.strong_induction_on generalizing x y with
 | _ n ih=>
  have h0:y%64<=x%64:=by simpa [z6] using h 0
  by_cases hq:x/64+y/64<x+y
  ·
   have FZ:y/64<=x/64:=
    ih (x/64+y/64) (by omega) (fun i=>by rw [z1,z1];exact h (i+1)) rfl
   omega
  . omega
lemma q25 {x y:Nat} (h:∀j,z6 x j+z6 y j<64) (i:Nat) :
  z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero=>
  have h0:x%64+y%64<64:=by simpa [z6] using h 0
  simp only [z6,Nat.pow_zero,Nat.div_one]
  omega
 | succ i ih=>
  have h0:x%64+y%64<64:=by simpa [z6] using h 0
  have FZ:(x+y)/64=x/64+y/64:=by omega
  rw [←z1,FZ,←z1,←z1]
  exact ih (fun j=>by rw [z1,z1];exact h (j+1))
lemma q188 {x y:Nat} (h:∀j,z6 y j<=z6 x j) (i:Nat) :
  z6 (x-y) i=z6 x i-z6 y i:=by
 induction i generalizing x y with
 | zero=>
  have h0:y%64<=x%64:=by simpa [z6] using h 0
  have hle:y<=x:=q24 h
  simp only [z6,Nat.pow_zero,Nat.div_one]
  omega
 | succ i ih=>
  have h0:y%64<=x%64:=by simpa [z6] using h 0
  have hle:y<=x:=q24 h
  have FZ:(x-y)/64=x/64-y/64:=by omega
  rw [←z1,FZ,←z1,←z1]
  exact ih (fun j=>by rw [z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (Nat.land x y) i=Nat.land (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo,qo]
 by_cases hk:k<6<;>simp [hk,nTA]
lemma wb (x y i:Nat):z6 (Nat.lor x y) i=Nat.lor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLO,nLO,nTO,qo,qo,qo]
 by_cases hk:k<6<;>simp [hk,nTO]
lemma q110 (x y i:Nat):z6 (Nat.xor x y) i=Nat.xor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nXO,nXO,nTX,qo,qo,qo]
 by_cases hk:k<6<;>simp [hk,nTX]
def qe (m val:Nat):Nat:=
 match m with
 | 0=>0
 | m'+1=>val+64*qe m' val
lemma v0 (m val i:Nat) (hv:val<64) :
  z6 (qe m val) i=if i<m then val else 0:=by
 induction m generalizing i with
 | zero=>simp [qe,z6]
 | succ m ih=>
  cases i with
  | zero=>simp only [qe,z6,Nat.pow_zero,Nat.div_one,Nat.zero_lt_succ,↓reduceIte];omega
  | succ k=>
   rw [←z1]
   have hd:qe (m+1) val/64=qe m val:=by simp only [qe];omega
   rw [hd,ih k]
   by_cases h:k<m<;>simp [h,show k+1<m+1↔k<m by omega]
def v6 (a b c d e f:Bool):Nat:=
 let nd:=!d;let ne:=!e;let nf:=!f
 (if nd&&b then 1 else 0)+(if nd&&c then 1 else 0)+
 (if a&&ne then 1 else 0)+(if a&&nf then 1 else 0)-
 (if (a&&nd)&&((b||c)&&(ne||nf)) then 1 else 0)
def zq (a b c d e f:Bool):Nat:=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma q122:v6 true true true false false false=3:=by decide
lemma yr:∀a b c d e f:Bool,v6 a b c d e f<=3:=by decide
lemma q52:∀a b c d e f:Bool,zq a b c d e f<=3:=by decide
lemma k7:∀a b c d e f:Bool,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀a b c d e f:Bool,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
 v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2)<=
  v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
 v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2)<=
  v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
  zq (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2)<=
   zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=w4 a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=kl (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_or]
 omega
lemma je (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
  zq (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2)<=
   zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=kl a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=w4 (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_and]
 omega
lemma wc (w s m i:Nat) :
  z6 (Nat.land (Nat.shiftRight w s) (qe m 1)) i=
   if i<m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hi:i<m
 ·
  simp only [hi,↓reduceIte]
  apply nEQ;intro k
  rw [nLA,nTA,qo]
  cases k with
  | zero=>
   simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,Hg]
   change (w>>>s).testBit (6*i)=_
   rw [nTS,nAC s (6*i)]
   cases h:w.testBit (6*i+s)<;>simp [h]
  | succ k' =>
   rw [qp (by omega),Bool.and_false]
   cases w.testBit (6*i+s)<;>simp [qp (by omega:k'+1≠0)]
 . simp [hi,nLA]
lemma yy (m w0 i:Nat) :
  z6 (qi (qe m 1) w0) i=
   if i<m then
    v6 (w0.testBit (6*i)) (w0.testBit (6*i+1)) (w0.testBit (6*i+2))
      (w0.testBit (6*i+3)) (w0.testBit (6*i+4)) (w0.testBit (6*i+5))
   else 0:=by
 unfold qi
 simp only [v5]
 have Hp:∀s j,z6 (Nat.land (Nat.shiftRight w0 s) (qe m 1)) j=
   if j<m then (if w0.testBit (6*j+s) then 1 else 0) else 0:=fun s j=>wc w0 s m j
 have Hz:∀j,z6 (Nat.land w0 (qe m 1)) j=
   if j<m then (if w0.testBit (6*j) then 1 else 0) else 0:=fun j=>by
  have:=Hp 0 j;simpa using this
 have HF:∀s j,z6 (Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 s) (qe m 1))) j=
   if j<m then (if !(w0.testBit (6*j+s)) then 1 else 0) else 0:=by
  intro s j
  rw [q110,v0 m 1 j (by decide),Hp s j]
  by_cases hj:j<m
  . simp only [hj,↓reduceIte];cases w0.testBit (6*j+s)<;>decide
  . simp [hj]
 set a:=Nat.land w0 (qe m 1)
 set b:=Nat.land (Nat.shiftRight w0 1) (qe m 1)
 set c:=Nat.land (Nat.shiftRight w0 2) (qe m 1)
 set nd:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 3) (qe m 1))
 set ne:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 4) (qe m 1))
 set nf:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 5) (qe m 1))
 have Dz:∀bx by_:Bool,
   Nat.land (if bx then 1 else 0) (if by_ then 1 else 0)=if bx&&by_ then 1 else 0:=by
  intro bx by_;cases bx<;>cases by_<;>decide
 have KL:∀bx by_:Bool,
   Nat.lor (if bx then 1 else 0) (if by_ then 1 else 0)=if bx||by_ then 1 else 0:=by
  intro bx by_;cases bx<;>cases by_<;>decide
 have hL:∀j,z6 (Nat.land nd b) j=if j<m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+1) then 1 else 0) else 0:=by
  intro j;rw [v9,HF 3 j,Hp 1 j];by_cases hj:j<m
  . simp only [hj,↓reduceIte];exact Dz _ _
  . simp [hj]
 have hL2:∀j,z6 (Nat.land nd c) j=if j<m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+2) then 1 else 0) else 0:=by
  intro j;rw [v9,HF 3 j,Hp 2 j];by_cases hj:j<m
  . simp only [hj,↓reduceIte];exact Dz _ _
  . simp [hj]
 have hL3:∀j,z6 (Nat.land a ne) j=if j<m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+4)) then 1 else 0) else 0:=by
  intro j;rw [v9,Hz j,HF 4 j];by_cases hj:j<m
  . simp only [hj,↓reduceIte];exact Dz _ _
  . simp [hj]
 have hL4:∀j,z6 (Nat.land a nf) j=if j<m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+5)) then 1 else 0) else 0:=by
  intro j;rw [v9,Hz j,HF 5 j];by_cases hj:j<m
  . simp only [hj,↓reduceIte];exact Dz _ _
  . simp [hj]
 have LK:∀j,z6 (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf))) j=
   if j<m then (if (w0.testBit (6*j)&&!(w0.testBit (6*j+3)))&&
    ((w0.testBit (6*j+1)||w0.testBit (6*j+2))&&
     (!(w0.testBit (6*j+4))||!(w0.testBit (6*j+5)))) then 1 else 0) else 0:=by
  intro j
  rw [v9 (Nat.land a nd),v9 a nd,v9 (Nat.lor b c),wb b c,wb ne nf,
    Hz j,HF 3 j,Hp 1 j,Hp 2 j,HF 4 j,HF 5 j]
  by_cases hj:j<m
  . simp only [hj,↓reduceIte,Dz,KL]
  . simp [hj]
 have Jg:∀j,z6 (Nat.add (Nat.land nd b) (Nat.land nd c)) j=
   z6 (Nat.land nd b) j+z6 (Nat.land nd c) j:=fun j=>
  q25 (fun l=>by rw [hL l,hL2 l];by_cases hl:l<m<;>simp [hl]<;>split<;>split<;>omega) j
 have Jh:∀j,z6 (Nat.add (Nat.land a ne) (Nat.land a nf)) j=
   z6 (Nat.land a ne) j+z6 (Nat.land a nf) j:=fun j=>
  q25 (fun l=>by rw [hL3 l,hL4 l];by_cases hl:l<m<;>simp [hl]<;>split<;>split<;>omega) j
 have HO:∀j,z6 (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf))) j=
   z6 (Nat.land nd b) j+z6 (Nat.land nd c) j+(z6 (Nat.land a ne) j+z6 (Nat.land a nf) j):=by
  intro j
  have hlt:∀l,z6 (Nat.add (Nat.land nd b) (Nat.land nd c)) l+z6 (Nat.add (Nat.land a ne) (Nat.land a nf)) l<64:=by
   intro l;rw [Jg l,Jh l,hL l,hL2 l,hL3 l,hL4 l]
   by_cases hl:l<m<;>simp [hl]<;>split<;>split<;>split<;>split<;>omega
  change z6 (_+_) j=_
  rw [q25 hlt j,Jg j,Jh j]
 have KK:∀j,z6 (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf))) j<=
   z6 (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf))) j:=by
  intro j;rw [HO j,LK j,hL j,hL2 j,hL3 j,hL4 j]
  by_cases hj:j<m
  ·
   simp only [hj,↓reduceIte]
   cases w0.testBit (6*j)<;>cases w0.testBit (6*j+1)<;>cases w0.testBit (6*j+2)<;>
    cases w0.testBit (6*j+3)<;>cases w0.testBit (6*j+4)<;>cases w0.testBit (6*j+5)<;>decide
  . simp [hj]
 change z6 (_-_) i=_
 rw [q188 KK i,HO i,LK i,hL i,hL2 i,hL3 i,hL4 i]
 by_cases hi:i<m
 ·
  simp only [hi,↓reduceIte,v6]
  omega
 . simp [hi]
lemma q51:∀v1 v2:Nat,v1<=3->v2<=3->
  let u:=Nat.lor v1 v2
  let hi:=Nat.land u 2
  Nat.lor hi (Nat.lor (Nat.lor (Nat.land v1 (Nat.shiftRight v1 1)) (Nat.land v2 (Nat.shiftRight v2 1)))
   (Nat.land (Nat.land u 1) (Nat.xor 1 (Nat.shiftRight hi 1))))=max v1 v2:=by
 intro v1 v2 h1 h2
 interval_cases v1<;>interval_cases v2<;>decide
lemma ya {v:Nat} (hv:∀j,z6 v j<=3) (i:Nat) :
  z6 (Nat.land v (Nat.shiftRight v 1)) i=Nat.land (z6 v i) (Nat.shiftRight (z6 v i) 1):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo]
 by_cases hk:k<6
 ·
  simp only [hk,↓reduceIte,nTA]
  change (v.testBit (6*i+k)&&(v>>>1).testBit (6*i+k))=
   (v.testBit (6*i+k)&&((z6 v i)>>>1).testBit k)
  rw [nTS,nTS,qo]
  by_cases hk5:k<5
  ·
   have hk1 : 1+k<6:=by omega
   simp only [hk1,↓reduceIte]
   have : 1+(6*i+k)=6*i+(1+k):=by omega
   rw [this]
  ·
   have Lj:k=5:=by omega
   subst Lj
   have hvi:z6 v i<4:=by have:=hv i;omega
   have Kx:(z6 v i).testBit 5=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hvi (by decide))
   rw [qo] at Kx
   simp only [show 5<6 by decide,↓reduceIte] at Kx
   simp [Kx]
 . simp [hk]
lemma jv {hi:Nat} (hhi:∀j,z6 hi j=0\/z6 hi j=2) (i:Nat) :
  z6 (Nat.land (Nat.shiftRight hi 1) (qe m 1)) i=
   if i<m then Nat.shiftRight (z6 hi i) 1 else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hm:i<m
 ·
  simp only [hm,↓reduceIte]
  apply nEQ;intro k
  rw [nLA,nTA,qo]
  cases k with
  | zero=>
   simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,Hg]
   change (hi>>>1).testBit (6*i)=((z6 hi i)>>>1).testBit 0
   rw [nTS,nTS,qo]
   simp [nAC]
  | succ k' =>
   rw [qp (by omega),Bool.and_false]
   rcases hhi i with h0 | h2
   . rw [h0];simp
   . rw [h2];change false=((2>>>1:Nat).testBit (k'+1));simp [qp (by omega:k'+1≠0)]
 . simp [hm,nLA]
lemma kh (sh1 m w i:Nat) :
  z6 (yg sh1 (qe m 1) (qe m 2) w) i=
   if i<m then
    zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2))
      (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5))
   else 0:=by
 unfold yg
 simp only [v5]
 set w0:=Nat.shiftRight w sh1
 have hw0:∀k,w0.testBit k=w.testBit (sh1+k):=fun k=>by
  change (w>>>sh1).testBit k=_;rw [nTS,nAC]
 set a:=Nat.land w0 (qe m 1)
 set b:=Nat.land (Nat.shiftRight w0 1) (qe m 1)
 set c:=Nat.land (Nat.shiftRight w0 2) (qe m 1)
 set d:=Nat.land (Nat.shiftRight w0 3) (qe m 1)
 set e:=Nat.land (Nat.shiftRight w0 4) (qe m 1)
 set f:=Nat.land (Nat.shiftRight w0 5) (qe m 1)
 set nd:=Nat.xor (qe m 1) d
 set ne:=Nat.xor (qe m 1) e
 set nf:=Nat.xor (qe m 1) f
 set na:=Nat.xor (qe m 1) a
 set nb:=Nat.xor (qe m 1) b
 set nc:=Nat.xor (qe m 1) c
 set v1:=Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
       (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))
 set v2:=Nat.sub (Nat.add (Nat.add (Nat.land d nb) (Nat.land d nc)) (Nat.add (Nat.land na e) (Nat.land na f)))
       (Nat.land (Nat.land na d) (Nat.land (Nat.lor nb nc) (Nat.lor e f)))
 have Ky:v1=qi (qe m 1) w0:=by
  unfold qi;simp only [v5];rfl
 have hv1:∀j,z6 v1 j=if j<m then
   v6 (w0.testBit (6*j)) (w0.testBit (6*j+1)) (w0.testBit (6*j+2))
     (w0.testBit (6*j+3)) (w0.testBit (6*j+4)) (w0.testBit (6*j+5)) else 0:=by
  intro j;rw [Ky,yy]
 have Kz:v2=qi (qe m 1) (Nat.xor w0 (2^(6*m)-1)):=by
  have Cr:∀s,s<6->Nat.land (Nat.shiftRight (Nat.xor w0 (2^(6*m)-1)) s) (qe m 1)=
    Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 s) (qe m 1)):=by
   intro s hs
   apply wg;intro j
   rw [wc,q110,v0 m 1 j (by decide),wc]
   by_cases hj:j<m
   ·
    have hlt : 6*j+s<6*m:=by omega
    simp only [hj,↓reduceIte,nXO,nTX,nTB,hlt,decide_true]
    cases w0.testBit (6*j+s)<;>decide
   . simp [hj]
  have Hq:Nat.land (Nat.xor w0 (2^(6*m)-1)) (qe m 1)=
    Nat.xor (qe m 1) (Nat.land w0 (qe m 1)):=by
   have:=Cr 0 (by decide);simpa using this
  have FN:∀x,Nat.xor (qe m 1) (Nat.xor (qe m 1) x)=x:=by
   intro x;apply nEQ;intro k
   rw [nXO,nXO,nTX,nTX]
   cases (qe m 1).testBit k<;>cases x.testBit k<;>decide
  unfold qi;simp only [v5]
  rw [Hq,Cr 1 (by decide),Cr 2 (by decide),
    Cr 3 (by decide),Cr 4 (by decide),Cr 5 (by decide),
    FN,FN,FN]
 have hv2:∀j,z6 v2 j=if j<m then
   v6 (!(w0.testBit (6*j))) (!(w0.testBit (6*j+1))) (!(w0.testBit (6*j+2)))
     (!(w0.testBit (6*j+3))) (!(w0.testBit (6*j+4))) (!(w0.testBit (6*j+5))) else 0:=by
  intro j;rw [Kz,yy]
  by_cases hj:j<m
  ·
   simp only [hj,↓reduceIte,nXO,nTX,nTB]
   simp only [show 6*j<6*m by omega,show 6*j+1<6*m by omega,
    show 6*j+2<6*m by omega,show 6*j+3<6*m by omega,
    show 6*j+4<6*m by omega,show 6*j+5<6*m by omega,
    decide_true,bBT]
  . simp [hj]
 have Zz:∀j,z6 v1 j<=3:=fun j=>by
  rw [hv1 j];split;exact yr _ _ _ _ _ _;omega
 have GM:∀j,z6 v2 j<=3:=fun j=>by
  rw [hv2 j];split;exact yr _ _ _ _ _ _;omega
 set u:=Nat.lor v1 v2
 set hi:=Nat.land u (qe m 2)
 have Gb:∀j,z6 hi j=if j<m then Nat.land (Nat.lor (z6 v1 j) (z6 v2 j)) 2 else 0:=by
  intro j;rw [v9,wb,v0 m 2 j (by decide)]
  by_cases hj:j<m<;>simp [hj,nLA]
 have Lh:∀j,z6 hi j=0\/z6 hi j=2:=by
  intro j;rw [Gb j]
  split
  ·
   have h1:=Zz j;have h2:=GM j
   generalize z6 v1 j=x at h1;generalize z6 v2 j=y at h2
   interval_cases x<;>interval_cases y<;>decide
  . left;rfl
 have HS:z6 (Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.shiftRight hi 1))) i=
   if i<m then Nat.land (Nat.land (Nat.lor (z6 v1 i) (z6 v2 i)) 1) (Nat.xor 1 (Nat.shiftRight (z6 hi i) 1)) else 0:=by
  have hrew:Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.shiftRight hi 1))=
    Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.land (Nat.shiftRight hi 1) (qe m 1))):=by
   apply nEQ;intro k
   simp only [nLA,nXO,nTA,nTX]
   cases (qe m 1).testBit k<;>simp
  rw [hrew,v9,v9,wb,q110,v0 m 1 i (by decide),
    jv (m:=m) Lh i]
  by_cases hm:i<m<;>simp [hm,nLA]
 rw [wb,wb,wb,ya Zz i,
   ya GM i,HS,Gb i]
 by_cases hm:i<m
 ·
  simp only [hm,↓reduceIte]
  have Jr:=q51 (z6 v1 i) (z6 v2 i) (Zz i) (GM i)
  simp only at Jr
  rw [Jr,hv1 i,hv2 i]
  simp only [hm,↓reduceIte,hw0,zq]
  have ha1:sh1+(6*i+1)=sh1+6*i+1:=by omega
  have ha2:sh1+(6*i+2)=sh1+6*i+2:=by omega
  have ha3:sh1+(6*i+3)=sh1+6*i+3:=by omega
  have ha4:sh1+(6*i+4)=sh1+6*i+4:=by omega
  have ha5:sh1+(6*i+5)=sh1+6*i+5:=by omega
  rw [ha1,ha2,ha3,ha4,ha5]
 . simp only [hm,↓reduceIte,hv1 i,hv2 i];decide
lemma q47 {α:Type} (f : α->Nat) (m:Nat)
  (hf:∀x i,z6 (f x) i<=(if i<m then 3 else 0))
  (xs:List α) (AM:xs.length<=11) (i:Nat) :
  z6 (xs.foldr (fun x acc=>Nat.add (f x) acc) 0) i=(xs.map fun x=>z6 (f x) i).sum/\
  (xs.map fun x=>z6 (f x) i).sum<=if i<m then 3*xs.length else 0:=by
 induction xs generalizing i with
 | nil=>simp [z6]
 | cons a t ih=>
  simp only [lLC] at AM
  have ih_all:∀j,z6 (t.foldr (fun x acc=>Nat.add (f x) acc) 0) j=
    (t.map fun x=>z6 (f x) j).sum/\
    (t.map fun x=>z6 (f x) j).sum<=if j<m then 3*t.length else 0:=
   fun j=>ih (by omega) j
  have hlt:∀j,z6 (f a) j+z6 (t.foldr (fun x acc=>Nat.add (f x) acc) 0) j<64:=by
   intro j
   have h1:=hf a j
   have ⟨h2,h3⟩:=ih_all j
   rw [h2]
   by_cases hj:j<m<;>simp only [hj,↓reduceIte] at h1 h3<;>omega
  simp only [lFC,lMC,List.sum_cons,lLC]
  have hadd:=q25 hlt i
  have hfa:=hf a i
  have ⟨h2,h3⟩:=ih_all i
  refine ⟨?_,?_⟩
  . change z6 (_+_) i=_;rw [hadd,h2]
  . by_cases hi:i<m<;>simp only [hi,↓reduceIte] at hfa h3⊢<;>omega
lemma ky (S m:Nat)
  (hS_bound:∀i,z6 S i<=if i<m then 33 else 0)
  (hS_ge3:∀i<m,3<=z6 S i) :
  Nat.beq (Nat.land (Nat.add S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw [Nat.beq_eq]
 apply wg;intro i
 have hlt:∀j,z6 S j+z6 (qe m 29) j<64:=by
  intro j;rw [v0 m 29 j (by decide)]
  have hb:=hS_bound j
  by_cases hj:j<m<;>simp only [hj,↓reduceIte] at hb⊢<;>omega
 rw [v9]
 change Nat.land (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i
 rw [q25 hlt i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i<m
 ·
  simp only [hi,↓reduceIte]
  have hb:=hS_bound i;simp only [hi,↓reduceIte] at hb
  have hge:=hS_ge3 i hi
  have h1 : 32<=z6 S i+29:=by omega
  have h2:z6 S i+29<64:=by omega
  generalize z6 S i+29=v at h1 h2
  interval_cases v<;>decide
 . simp [hi,nLA]
def j5 (rp:Nat):Nat->Nat->List Nat
 | 0,_=>[]
 | m+1,idx=>Nat.land (Nat.shiftRight rp (Nat.mul 7 idx)) 127::j5 rp m (Nat.add idx 1)
lemma q32 (rp m idx:Nat):(j5 rp m idx).length=m:=by
 induction m generalizing idx with
 | zero=>rfl
 | succ m ih=>simp [j5,ih]
def q106 (rp shTT:Nat):List Nat:=j5 rp shTT 0
def AZ (n rp shTT:Nat):List Nat:=q106 rp shTT++List.range (2^n)
lemma jj (rp shTT:Nat):(q106 rp shTT).length=shTT:=
 q32 rp shTT 0
lemma zl (n rp shTT:Nat):(AZ n rp shTT).length=shTT+2^n:=by
 simp [AZ,jj]
structure Al (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Prop where
 sh0_eq:c.sh0=2*c.k
 sh0_le:c.sh0<=c.sh1
 sh1_le:c.sh1<=c.shTT
 p0_dvd:(c.sh1-c.sh0)%6=0
 p1_dvd:(c.shTT-c.sh1)%6=0
 all1v_eq:c.all1v=2^(c.shTT+2^n)-1
 goalv_eq:c.goalv=BI (AZ n rp c.shTT) f
 lok_eq:c.lok=2^c.k-1
 m0all_eq:c.m0all=2^(6*((c.sh1-c.sh0)/6))-1
 m0_eq:c.m0=qe ((c.sh1-c.sh0)/6) 1
 a29_0_eq:c.a29_0=qe ((c.sh1-c.sh0)/6) 29
 b5_0_eq:c.b5_0=qe ((c.sh1-c.sh0)/6) 32
 m1_eq:c.m1=qe ((c.shTT-c.sh1)/6) 1
 m12_eq:c.m12=qe ((c.shTT-c.sh1)/6) 2
 a29_1_eq:c.a29_1=qe ((c.shTT-c.sh1)/6) 29
 b5_1_eq:c.b5_1=qe ((c.shTT-c.sh1)/6) 32
 cov_ok:∀i<c.k,
  f (q1 n ((AZ n rp c.shTT).getD i 0))=false/\
  f (q1 n ((AZ n rp c.shTT).getD (c.k+i) 0))=true
 p0_ok:∀i<(c.sh1-c.sh0)/6,
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i+1) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i+2) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i+3) 0))=false/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i+4) 0))=false/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh0+6*i+5) 0))=false
 p1_ok:∀i<(c.shTT-c.sh1)/6,
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i+1) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i+2) 0))=true/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i+3) 0))=false/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i+4) 0))=false/\
  f (q1 n ((AZ n rp c.shTT).getD (c.sh1+6*i+5) 0))=false
def w3 (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Bool:=
 let np0:=(c.sh1-c.sh0)/6
 let np1:=(c.shTT-c.sh1)/6
 Nat.beq c.sh0 (2*c.k)&&
 Nat.ble c.sh0 c.sh1&&
 Nat.ble c.sh1 c.shTT&&
 Nat.beq ((c.sh1-c.sh0)%6) 0&&
 Nat.beq ((c.shTT-c.sh1)%6) 0&&
 Nat.beq c.all1v (2^(c.shTT+2^n)-1)&&
 Nat.beq c.goalv (BI (AZ n rp c.shTT) f)&&
 Nat.beq c.lok (2^c.k-1)&&
 Nat.beq c.m0all (2^(6*np0)-1)&&
 Nat.beq c.m0 (qe np0 1)&&
 Nat.beq c.a29_0 (qe np0 29)&&
 Nat.beq c.b5_0 (qe np0 32)&&
 Nat.beq c.m1 (qe np1 1)&&
 Nat.beq c.m12 (qe np1 2)&&
 Nat.beq c.a29_1 (qe np1 29)&&
 Nat.beq c.b5_1 (qe np1 32)&&
 Nat.beq (Nat.land c.goalv c.lok) 0&&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.k) c.lok) c.lok&&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.sh0) c.m0all) (qe np0 7)&&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.sh1) (2^(6*np1)-1)) (qe np1 7)
lemma qm {n:Nat} (rows:List Nat) (f:BFn n) {idx:Nat} (h:idx<rows.length) :
  (BI rows f).testBit idx=f (q1 n (rows.getD idx 0)):=by
 rw [z8,List.getElem?_eq_getElem h,List.getD_eq_getElem _ _ h]
lemma jn (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg)
  (h:w3 n f rp c=true):Al n f rp c:=by
 unfold w3 at h
 simp only [bAT,Nat.beq_eq,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh0,h01⟩,h1t⟩,hp0d⟩,hp1d⟩,LN⟩,Jn⟩,Kl⟩,IY⟩,
  hm0⟩,KM⟩,LO⟩,hm1⟩,hm12⟩,KN⟩,LP⟩,LV⟩,LW⟩,hp0m⟩,hp1m⟩
 have AM:(AZ n rp c.shTT).length=c.shTT+2^n:=zl n rp c.shTT
 have EP:∀idx<c.shTT,c.goalv.testBit idx=f (q1 n ((AZ n rp c.shTT).getD idx 0)):=by
  intro idx Ke
  rw [Jn,qm _ _ (by rw [AM];exact Nat.lt_add_right (2^n) Ke)]
 have IQ:∀(sh m:Nat),sh+6*m<=c.shTT->
   Nat.land (Nat.shiftRight c.goalv sh) (2^(6*m)-1)=qe m 7->
   ∀i<m,
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i) 0))=true/\
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+1) 0))=true/\
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+2) 0))=true/\
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+3) 0))=false/\
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+4) 0))=false/\
    f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+5) 0))=false:=by
  intro sh m EQ heq i hi
  have htb:∀off<6,f (q1 n ((AZ n rp c.shTT).getD (sh+6*i+off) 0))=(7:Nat).testBit off:=by
   intro off Lt
   have h1:=congrArg (fun z=>z6 z i) heq
   rw [v0 m 7 i (by decide)] at h1
   simp only [hi,↓reduceIte] at h1
   have h2:=congrArg (fun z=>z.testBit off) h1
   rw [qo] at h2
   simp only [Lt,↓reduceIte,nLA,nTA,nTB,
    show 6*i+off<6*m by omega,decide_true,Hg] at h2
   change (c.goalv>>>sh).testBit (6*i+off)=_ at h2
   rw [nTS,←nAA] at h2
   rw [←EP (sh+6*i+off) (by omega)]
   exact h2
  exact ⟨by simpa using htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
     htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)⟩
 refine ⟨hsh0,h01,h1t,hp0d,hp1d,LN,Jn,Kl,IY,hm0,KM,LO,hm1,hm12,KN,LP,?_,?_,?_⟩
 ·
  intro i hi
  constructor
  ·
   have h1:=congrArg (fun z=>z.testBit i) LV
   rw [nLA,nTA,Kl,nTB,nZT] at h1
   simp only [hi,decide_true,Hg] at h1
   rw [←EP i (by omega)];exact h1
  ·
   have h1:=congrArg (fun z=>z.testBit i) LW
   rw [nLA,nTA,Kl,nTB] at h1
   simp only [hi,decide_true,Hg] at h1
   change (c.goalv>>>c.k).testBit i=true at h1
   rw [nTS] at h1
   rw [←EP (c.k+i) (by omega)];exact h1
 ·
  apply IQ c.sh0 ((c.sh1-c.sh0)/6) (by omega)
  rw [←IY];exact hp0m
 . apply IQ c.sh1 ((c.shTT-c.sh1)/6) (by omega) hp1m
def AP {α:Type} (ws:List (α × Nat)):Prop:=∀p∈ws,p.2<=3
lemma AP.perm {α:Type} {xs ys:List (α × Nat)} (hp:xs.Perm ys)
  (h:AP xs):AP ys:=
 fun p hm=>h p (hp.symm.subset hm)
lemma AN.inv_zero {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {ws:List (α × Nat)} (h:AN inv meet join zero one goal 0 ws) :
  ∃tg,ws=[(goal,tg)]:=by
 generalize hs:(0:Nat)=s at h
 induction h with
 | done tg=>exact ⟨tg,rfl⟩
 | perm hp _ ih=>
  obtain ⟨tg,rfl⟩:=ih hs
  exact ⟨tg,List.perm_singleton.1 hp.symm⟩
 | uNot _ _ _ _ _ _ _ _ _=>cases hs
 | bOr _ _ _ _ _ _ _ _ _ _ _ _=>cases hs
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _=>cases hs
lemma AN.inv_succ {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
  {s:Nat} {ws:List (α × Nat)} (h:AN inv meet join zero one goal (s+1) ws) :
  (∃a ta r save,ws.Perm ((a,ta)::r)/\
   ta≠1/\ta≠2/\(ta=3->save=false)/\
   inv a≠zero/\inv a≠one/\inv a≠a/\(∀x∈r,x.1≠inv a)/\
   AN inv meet join zero one goal s ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r))\/
  (∃a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\
   ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false)/\
   join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀x∈r,x.1≠join a b)/\
   AN inv meet join zero one goal s
    ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)))\/
  (∃a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\
   ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false)/\
   meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀x∈r,x.1≠meet a b)/\
   AN inv meet join zero one goal s
    ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize hs:s+1=s' at h
 induction h with
 | done _=>cases hs
 | perm hp _ ih=>
  rcases ih hs with ⟨a,ta,r,save,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩
  . exact Or.inl ⟨a,ta,r,save,hp.symm.trans hp',rest⟩
  . exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
  . exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
 | @uNot s0 a ta r save h1 h2 h3 h4 h5 h6 h7 AY _=>
  cases hs
  exact Or.inl ⟨a,ta,r,save,lPR _,h1,h2,h3,h4,h5,h6,h7,AY⟩
 | @bOr s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 AY _=>
  cases hs
  exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,AY⟩)
 | @bAnd s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 AY _=>
  cases hs
  exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,AY⟩)
lemma q68 {α:Type} {ws:List α} {a : α} {r:List α} (hp:ws.Perm (a::r)) :
  ∃pre suf,ws=pre++a::suf/\r.Perm (pre++suf):=by
 have Bd:a∈ws:=hp.symm.subset (by simp)
 obtain ⟨pre,suf,hws⟩:=List.append_of_mem Bd
 refine ⟨pre,suf,hws,?_⟩
 rw [hws] at hp
 exact (List.perm_cons a).1 (hp.symm.trans lPM)
lemma q67 {α:Type} {ws:List α} {a b : α} {r:List α} (hp:ws.Perm (a::b::r)) :
  (∃pre mid suf,ws=pre++a::mid++b::suf/\r.Perm (pre++mid++suf))\/
  (∃pre mid suf,ws=pre++b::mid++a::suf/\r.Perm (pre++mid++suf)):=by
 obtain ⟨p1,s1,hws,hbr⟩:=q68 hp
 have Bd:b∈p1++s1:=hbr.subset (by simp)
 rcases List.mem_append.1 Bd with hbp | hbs
 ·
  obtain ⟨pre,mid,hp1⟩:=List.append_of_mem hbp
  right
  refine ⟨pre,mid,s1,by rw [hws,hp1,lAA,lCA],?_⟩
  rw [hp1,lAA] at hbr
  have IZ:(pre++b::(mid++s1)).Perm (b::(pre++(mid++s1))):=lPM
  have h1:=(List.perm_cons b).1 (hbr.trans IZ)
  simpa [lAA] using h1
 ·
  obtain ⟨mid,suf,hs1⟩:=List.append_of_mem hbs
  left
  refine ⟨p1,mid,suf,by simp [hws,hs1,lAA],?_⟩
  rw [hs1] at hbr
  have IZ:((p1++mid)++b::suf).Perm (b::((p1++mid)++suf)):=lPM
  rw [←lAA] at hbr
  exact (List.perm_cons b).1 (hbr.trans IZ)
lemma z4 {α:Type} (k:Bool) (a : α) (r:List α) (x : α) :
  x∈qk k a r↔(k=true/\x=a)\/x∈r:=by
 cases k<;>simp [qk]
lemma yd {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s ws)
  (u v:Fin n->Bool) (hu:f u=false) (hv:f v=true) :
  ∃p∈ws,p.1 u≠p.1 v:=by
 induction h with
 | done tg=>exact ⟨(f,tg),by simp,by simp [hu,hv]⟩
 | perm hp _ ih=>
  obtain ⟨p,hm,hne⟩:=ih
  exact ⟨p,hp.subset hm,hne⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih=>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  . exact ⟨(a,ta),by simp,fun e=>hne (by dsimp only at e;simp [BE,e])⟩
  ·
   rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hne⟩
   . exact ⟨p,by simp [hm3],hne⟩
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  ·
   by_cases ha:a u=a v
   . exact ⟨(b,tb),by simp,fun hb=>hne (by dsimp only at hb;simp [AV,ha,hb])⟩
   . exact ⟨(a,ta),by simp,ha⟩
  ·
   rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hne⟩
   ·
    rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
    . exact ⟨(b,tb),by simp,hne⟩
    . exact ⟨p,by simp [hm4],hne⟩
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
  obtain ⟨p,hm,hne⟩:=ih
  rcases List.mem_cons.1 hm with rfl | hm2
  ·
   by_cases ha:a u=a v
   . exact ⟨(b,tb),by simp,fun hb=>hne (by dsimp only at hb;simp [AU,ha,hb])⟩
   . exact ⟨(a,ta),by simp,ha⟩
  ·
   rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hne⟩
   ·
    rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
    . exact ⟨(b,tb),by simp,hne⟩
    . exact ⟨p,by simp [hm4],hne⟩
lemma zk {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
  {ka kb:Bool} {u v:Fin n->Bool}
  (h:∃p∈(AV a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
  ∃p∈(a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 ·
  simp only [AV,Bool.or_eq_false_iff,bOT] at hu hv
  rcases hv with hva | hvb
  . exact ⟨(a,ta),by simp,hu.1,hva⟩
  . exact ⟨(b,tb),by simp,hu.2,hvb⟩
 ·
  rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
  . exact ⟨(a,ta),by simp,hu,hv⟩
  ·
   rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
   . exact ⟨(b,tb),by simp,hu,hv⟩
   . exact ⟨p,by simp [hm4],hu,hv⟩
lemma za {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
  {ka kb:Bool} {u v:Fin n->Bool}
  (h:∃p∈(AU a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
  ∃p∈(a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 ·
  simp only [AU,Bool.and_eq_false_iff,bAT] at hu hv
  rcases hu with hua | hub
  . exact ⟨(a,ta),by simp,hua,hv.1⟩
  . exact ⟨(b,tb),by simp,hub,hv.2⟩
 ·
  rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
  . exact ⟨(a,ta),by simp,hu,hv⟩
  ·
   rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
   . exact ⟨(b,tb),by simp,hu,hv⟩
   . exact ⟨p,by simp [hm4],hu,hv⟩
lemma qf {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s ws)
  (AM:ws.length=s+1) :
  ∀u v:Fin n->Bool,f u=false->f v=true->∃p∈ws,p.1 u=false/\p.1 v=true:=by
 induction h with
 | done tg=>intro u v hu hv;exact ⟨(f,tg),by simp,hu,hv⟩
 | perm hp _ ih=>
  intro u v hu hv
  obtain ⟨p,hm,h1,h2⟩:=ih (by rw [hp.length_eq];exact AM) u v hu hv
  exact ⟨p,hp.subset hm,h1,h2⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ AY _=>
  have hle:=AY.len_le
  cases save<;>simp [qk] at AM hle<;>omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb<;>simp [qk] at AM hle<;>try omega
  intro u v hu hv
  exact zk (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb<;>simp [qk] at AM hle<;>try omega
  intro u v hu hv
  exact za (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
lemma kk {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s ws)
  (AM:ws.length=s+1)
  (r0 r1 r2 r3 r4 r5:Fin n->Bool)
  (h0:f r0=true) (h1:f r1=true) (h2:f r2=true)
  (h3:f r3=false) (h4:f r4=false) (h5:f r5=false) :
  3<=(ws.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
 induction h with
 | done tg=>simp [h0,h1,h2,h3,h4,h5,q122]
 | perm hp _ ih=>
  rw [←(hp.map _).sum_eq]
  exact ih (by rw [hp.length_eq];exact AM)
 | @uNot s a ta r save _ _ _ _ _ _ _ AY _=>
  have hle:=AY.len_le
  cases save<;>simp [qk] at AM hle<;>omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb<;>simp [qk] at AM hle<;>try omega
  have hih:=ih (by simp [qk];omega)
  simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,AV] at hih⊢
  have Ih:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
   (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
  omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb<;>simp [qk] at AM hle<;>try omega
  have hih:=ih (by simp [qk];omega)
  simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,AU] at hih⊢
  have Ih:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
   (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
  omega
lemma qh {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
  (h:AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f s ws)
  (AM:ws.length=s) :
  (∀u v:Fin n->Bool,f u=false->f v=true->∃p∈ws,p.1 u=false/\p.1 v=true)\/
  (∀r0 r1 r2 r3 r4 r5:Fin n->Bool,
   f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
   3<=(ws.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=by
 induction h with
 | done tg=>simp at AM
 | perm hp _ ih=>
  rcases ih (by rw [hp.length_eq];exact AM) with Am | FG
  ·
   left;intro u v hu hv
   obtain ⟨p,hm,h1,h2⟩:=Am u v hu hv
   exact ⟨p,hp.subset hm,h1,h2⟩
  ·
   right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
   rw [←(hp.map _).sum_eq]
   exact FG r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
 | @uNot s a ta r save _ _ _ _ _ _ _ AY _=>
  have hle:=AY.len_le
  cases save
  ·
   right
   intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
   have hv:=kk AY (by simp [qk] at AM⊢;omega) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
   have IS:∀l:List (BFn n × Nat),
     (l.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum<=
     (l.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
    intro l;induction l with
    | nil=>simp
    | cons x t iht=>
     simp only [lMC,List.sum_cons]
     have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5)
     omega
   have hs:=le_trans hv (IS _)
   simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,BE,jp] at hs⊢
   exact hs
  . simp [qk] at AM hle;omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb
  ·
   rcases ih (by simp [qk] at AM⊢;omega) with Am | FG
   ·
    left;intro u v hu hv
    exact zk (ka:=false) (kb:=false) (Am u v hu hv)
   ·
    right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    have h1:=FG r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,AV] at h1⊢
    have Ih:=q14 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
    omega
  ·
   left;intro u v hu hv
   exact zk (ka:=false) (kb:=true) (qf AY (by simp [qk] at AM⊢;omega) u v hu hv)
  ·
   left;intro u v hu hv
   exact zk (ka:=true) (kb:=false) (qf AY (by simp [qk] at AM⊢;omega) u v hu hv)
  . simp [qk] at AM hle;omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ AY ih=>
  have hle:=AY.len_le
  cases ka<;>cases kb
  ·
   rcases ih (by simp [qk] at AM⊢;omega) with Am | FG
   ·
    left;intro u v hu hv
    exact za (ka:=false) (kb:=false) (Am u v hu hv)
   ·
    right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    have h1:=FG r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
    simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,AU] at h1⊢
    have Ih:=je (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
    omega
  ·
   left;intro u v hu hv
   exact za (ka:=false) (kb:=true) (qf AY (by simp [qk] at AM⊢;omega) u v hu hv)
  ·
   left;intro u v hu hv
   exact za (ka:=true) (kb:=false) (qf AY (by simp [qk] at AM⊢;omega) u v hu hv)
  . simp [qk] at AM hle;omega
abbrev aR (n rp:Nat) (c:Cfg):=AZ n rp c.shTT
abbrev TR {n:Nat} (f:BFn n):=AN (BE (n:=n)) AU AV (fun _=>false) (fun _=>true) f
lemma qz {a b:Nat} (h:a=b):Nat.beq a b=true:=Eq.mpr Nat.beq_eq h
lemma q0 (a:Nat):Nat.beq a a=true:=Eq.mpr Nat.beq_eq rfl
lemma q2 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by
 cases hb:Nat.beq a b
 . rfl
 . exact absurd (Eq.mp Nat.beq_eq hb) h
lemma y3 {a b:Nat} (h:Nat.beq a b=false):a≠b:=
 fun e=>by subst e;rw [q0] at h;cases h
lemma zh {a b:Nat}:(Nat.beq a b=false)↔a≠b:=
 ⟨y3,q2⟩
lemma q4 {b e:Bool} (h:e=true):(if b=true then true else e)=true:=by
 cases b<;>simp [h]
lemma q5 {b e:Bool} (h:b=true):(if b=true then true else e)=true:=by
 rw [h];rfl
lemma v8 (a b:Nat):Nat.add a b=a+b:=rfl
def AQ {n:Nat} (rows:List Nat) (ws:List (BFn n × Nat)):List (Nat × Nat):=
 ws.map fun p=>(BI rows p.1,p.2)
abbrev eW {n:Nat} (rp:Nat) (c:Cfg) (ws:List (BFn n × Nat)):=AQ (aR n rp c) ws
abbrev eL {n:Nat} (rp:Nat) (c:Cfg) (g:BFn n):=BI (aR n rp c) g
lemma q41 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (AV a b)=Nat.lor (eL rp c a) (eL rp c b):=q144 _ a b
lemma q40 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (AU a b)=Nat.land (eL rp c a) (eL rp c b):=q143 _ a b
def Ac (n:Nat) (ws:List (BFn n × Nat)):List (Nat × Nat):=
 ws.map fun p=>(BB n p.1,p.2)
lemma qy {n:Nat} (rows:List Nat) (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
 AQ rows (p::ws)=(BI rows p.1,p.2)::AQ rows ws:=rfl
lemma kj {n:Nat} (rows:List Nat) (xs ys:List (BFn n × Nat)) :
 AQ rows (xs++ys)=AQ rows xs++AQ rows ys:=lMA
lemma q49 {n:Nat} (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
 Ac n (p::ws)=(BB n p.1,p.2)::Ac n ws:=rfl
lemma q18 (xs ys:List (Nat × Nat)):qx xs ys=xs.reverse++ys:=by
 induction xs generalizing ys with
 | nil=>rfl
 | cons a t ih=>simp [qx,ih,lAA]
lemma q187 (ws:List (Nat × Nat)):q164 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ t ih=>simp [q164,ih,v8];omega
lemma wh (x:Nat) (ws:List (Nat × Nat)) :
  yz x ws=false↔ ∀p∈ws,p.1≠x:=by
 induction ws with
 | nil=>simp [yz]
 | cons a t ih=>
  rcases a with ⟨w,tg⟩
  simp only [yz,lMM,forall_eq_or_imp]
  by_cases h:x=w
  . subst h;simp [q0]
  . simp [q2 h,ih,Ne.symm h]
lemma jo {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (ws:List (BFn n × Nat)) (g:BFn n)
  (h0:g≠fun _=>false) (h1:g≠fun _=>true) (Bd:∀p∈ws,p.1≠g) :
  qj c.all1v (eW rp c ws) (eL rp c g)=true:=by
 have Cu:=q89 (n:=n) (q106 rp c.shTT)
 have AM:(aR n rp c).length=c.shTT+2^n:=zl n rp c.shTT
 have Ia:eL rp c g≠0:=fun e=>by
  rw [←q39 (n:=n) (aR n rp c)] at e;exact h0 (Cu e)
 have Kp:eL rp c g≠c.all1v:=fun e=>by
  rw [hc.all1v_eq,←AM,←q177 (n:=n) (aR n rp c)] at e;exact h1 (Cu e)
 have hnc:yz (eL rp c g) (eW rp c ws)=false:=by
  rw [wh]
  intro p hp;rcases List.mem_map.1 hp with ⟨q,hq,rfl⟩
  exact fun e=>Bd q hq (Cu e)
 unfold qj
 simp [q2 Ia,q2 Kp,hnc]
lemma qc {n:Nat} (rows:List Nat) (a b:BFn n) :
 BI rows (AV a b)=Nat.lor (BI rows a) (BI rows b):=q144 rows a b
lemma q9 {n:Nat} (rows:List Nat) (a b:BFn n) :
 BI rows (AU a b)=Nat.land (BI rows a) (BI rows b):=q143 rows a b
lemma q145 {n:Nat} (rows:List Nat) (a:BFn n) :
 BI rows (BE a)=Nat.xor (BI rows a) (2^rows.length-1):=q160 rows a
lemma qv {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:BFn n) :
  eL rp c (BE a)=Nat.xor (eL rp c a) c.all1v:=by
 unfold eL;rw [q160,zl,←hc.all1v_eq]
def wi (c:Cfg) (w:Nat):Nat:=Nat.land w c.lok
def q63 (c:Cfg) (w:Nat):Nat:=Nat.land (Nat.shiftRight w c.k) c.lok
def k1 (c:Cfg) (w:Nat):Nat:=Nat.xor c.lok (q63 c w)
def wC (c:Cfg) (w:Nat):Nat:=Nat.xor (wi c w) (q63 c w)
def wU (c:Cfg) (w:Nat):Nat:=Nat.land (wC c w) (q63 c w)
def wA0 (c:Cfg) (w:Nat):Nat:=Nat.land (Nat.shiftRight w c.sh0) c.m0all
def wV0 (c:Cfg) (w:Nat):Nat:=qi c.m0 (wA0 c w)
def wV1 (c:Cfg) (w:Nat):Nat:=yg c.sh1 c.m1 c.m12 w
def yx (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.lor (wC c p.1) acc) 0
def v4 (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.lor (wU c p.1) acc) 0
def zf (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0
def va (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0
lemma qq (a b d:Nat):Nat.lor (Nat.lor a b) d=Nat.lor a (Nat.lor b d):=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_assoc]
lemma q7 (a b:Nat):Nat.lor a b=Nat.lor b a:=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_comm]
lemma q108 (a b:Nat):Nat.land a b=Nat.land b a:=by
 apply nEQ;intro i;simp [nLA,nTA,Bool.and_comm]
lemma q46 (a:Nat):Nat.lor 0 a=a:=by
 apply nEQ;intro i;simp [nLO,nTO]
lemma qt (a b:Nat):Nat.add a b=Nat.add b a:=nAC a b
lemma y9 (a b d:Nat):Nat.add (Nat.add a b) d=Nat.add a (Nat.add b d):=nAA a b d
lemma yp (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):yx c (p::ws)=Nat.lor (wC c p.1) (yx c ws):=rfl
lemma vo (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):v4 c (p::ws)=Nat.lor (wU c p.1) (v4 c ws):=rfl
lemma k0 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):zf c (p::ws)=Nat.add (wV0 c p.1) (zf c ws):=rfl
lemma w1 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):va c (p::ws)=Nat.add (wV1 c p.1) (va c ws):=rfl
lemma vc (c:Cfg) (xs ys:List (Nat × Nat)):yx c (xs++ys)=Nat.lor (yx c xs) (yx c ys):=by
 induction xs with | nil=>simp [yx,q46] | cons a t ih=>simp only [lCA,yx,lFC] at ih⊢;rw [ih,qq]
lemma zu (c:Cfg) (xs ys:List (Nat × Nat)):v4 c (xs++ys)=Nat.lor (v4 c xs) (v4 c ys):=by
 induction xs with | nil=>simp [v4,q46] | cons a t ih=>simp only [lCA,v4,lFC] at ih⊢;rw [ih,qq]
lemma zy (c:Cfg) (xs ys:List (Nat × Nat)):zf c (xs++ys)=Nat.add (zf c xs) (zf c ys):=by
 induction xs with | nil=>simp [zf,v8] | cons a t ih=>simp only [lCA,zf,lFC,v8] at ih⊢;omega
lemma y6 (c:Cfg) (xs ys:List (Nat × Nat)):va c (xs++ys)=Nat.add (va c xs) (va c ys):=by
 induction xs with | nil=>simp [va,v8] | cons a t ih=>simp only [lCA,va,lFC,v8] at ih⊢;omega
lemma yo (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):yx c xs=yx c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [yx,lFC] at ih⊢;rw [ih]
 | swap x y l=>simp only [yx,lFC];rw [←qq,q7 (wC c y.1),qq]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma y0 (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):v4 c xs=v4 c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [v4,lFC] at ih⊢;rw [ih]
 | swap x y l=>simp only [v4,lFC];rw [←qq,q7 (wU c y.1),qq]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma vu (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):zf c xs=zf c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [zf,lFC] at ih⊢;rw [ih]
 | swap _ _ _=>simp only [zf,lFC,v8];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma kz (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):va c xs=va c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [va,lFC] at ih⊢;rw [ih]
 | swap _ _ _=>simp only [va,lFC,v8];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma q149 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
  (yx c ws).testBit i=ws.any (fun p=>(wC c p.1).testBit i):=by
 induction ws with
 | nil=>simp [yx]
 | cons _ _ ih=>simp only [yx,lFC,nLO,nTO,List.any_cons] at ih⊢;rw [ih]
lemma q148 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
  (v4 c ws).testBit i=ws.any (fun p=>(wU c p.1).testBit i):=by
 induction ws with
 | nil=>simp [v4]
 | cons _ _ ih=>simp only [v4,lFC,nLO,nTO,List.any_cons] at ih⊢;rw [ih]
lemma zw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (w i:Nat) :
  (wi c w).testBit i=if i<c.k then w.testBit i else false:=by
 unfold wi;rw [nLA,nTA,hc.lok_eq,nTB]
 by_cases hi:i<c.k<;>simp [hi]
lemma vl {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (w i:Nat) :
  (q63 c w).testBit i=if i<c.k then w.testBit (c.k+i) else false:=by
 unfold q63;rw [nLA,nTA,hc.lok_eq,nTB]
 change ((w>>>c.k).testBit i&&decide (i<c.k))=_
 rw [nTS];by_cases hi:i<c.k<;>simp [hi]
lemma q13 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (w i:Nat) :
  (k1 c w).testBit i=if i<c.k then !(w.testBit (c.k+i)) else false:=by
 unfold k1;rw [nXO,nTX,hc.lok_eq,nTB,vl hc]
 by_cases hi:i<c.k<;>simp [hi]
lemma vp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (w i:Nat) :
  (wC c w).testBit i=if i<c.k then (w.testBit i ^^w.testBit (c.k+i)) else false:=by
 unfold wC;rw [nXO,nTX,zw hc,vl hc]
 by_cases hi:i<c.k<;>simp [hi]
lemma vd {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (w i:Nat) :
  (wU c w).testBit i=if i<c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw [nLA,nTA,vp hc,vl hc]
 by_cases hi:i<c.k
 . simp only [hi,↓reduceIte];cases w.testBit i<;>cases w.testBit (c.k+i)<;>decide
 . simp [hi]
lemma q197 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:Nat) :
  wC c (Nat.xor a c.all1v)=wC c a:=by
 have h2n:=n2P n
 have IP : 2*c.k<=c.shTT+2^n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vp hc,vp hc]
 by_cases hi:i<c.k
 ·
  simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
   show i<c.shTT+2^n by omega,show c.k+i<c.shTT+2^n by omega,decide_true,bBT]
  cases a.testBit i<;>cases a.testBit (c.k+i)<;>decide
 . simp [hi]
lemma q168 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:Nat) :
  wU c (Nat.xor a c.all1v)=Nat.land (wC c a) (wi c a):=by
 have h2n:=n2P n
 have IP : 2*c.k<=c.shTT+2^n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vd hc,nLA,nTA,vp hc,zw hc]
 by_cases hi:i<c.k
 ·
  simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
   show i<c.shTT+2^n by omega,show c.k+i<c.shTT+2^n by omega,decide_true,bBT]
  cases a.testBit i<;>cases a.testBit (c.k+i)<;>decide
 . simp [hi]
lemma q78 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:Nat) :
  Nat.lor (wU c (Nat.xor a c.all1v)) (wU c a)=wC c a:=by
 rw [q168 hc];apply nEQ;intro i
 rw [nLO,nLA,nTO,nTA,vp hc,zw hc,vd hc]
 by_cases hi:i<c.k
 . simp only [hi,↓reduceIte];cases a.testBit i<;>cases a.testBit (c.k+i)<;>decide
 . simp [hi]
lemma q169 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a b:Nat) :
  wC c (Nat.lor a b)=Nat.xor (Nat.lor (wi c a) (wi c b)) (Nat.lor (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLO,nLO,nLO,
   nTX,nTO,nTO,nTO,nTO,
   zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i<c.k<;>simp [hi]
lemma q121 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a b:Nat) :
  wC c (Nat.land a b)=Nat.xor (Nat.land (wi c a) (wi c b)) (Nat.land (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLA,nLA,nLA,
   nTX,nTA,nTA,nTA,nTA,
   zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i<c.k<;>simp [hi]
lemma q170 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:Nat) :
  wA0 c (Nat.xor a c.all1v)=Nat.xor (wA0 c a) c.m0all:=by
 have h2n:=n2P n
 have EQ:c.sh0+6*((c.sh1-c.sh0)/6)<=c.shTT+2^n:=by
  have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nXO,nTA,nTX,hc.m0all_eq,nTB]
 change (((a^^^c.all1v)>>>c.sh0).testBit i&&decide (i<6*((c.sh1-c.sh0)/6)))=
  (((a>>>c.sh0).testBit i&&decide (i<6*((c.sh1-c.sh0)/6))) ^^decide (i<6*((c.sh1-c.sh0)/6)))
 rw [nTS,nTS,nTX,hc.all1v_eq,nTB]
 by_cases hi:i<6*((c.sh1-c.sh0)/6)
 . simp [hi,show c.sh0+i<c.shTT+2^n by omega]
 . simp [hi]
lemma q198 (c:Cfg) (a b:Nat):wA0 c (Nat.lor a b)=Nat.lor (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nLO,nTA,nTO]
 change (((a|||b)>>>c.sh0).testBit i&&c.m0all.testBit i)=
  (((a>>>c.sh0).testBit i&&c.m0all.testBit i)||((b>>>c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTO]
 cases a.testBit (c.sh0+i)<;>cases b.testBit (c.sh0+i)<;>cases c.m0all.testBit i<;>decide
lemma q171 (c:Cfg) (a b:Nat):wA0 c (Nat.land a b)=Nat.land (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nTA]
 change (((a&&&b)>>>c.sh0).testBit i&&c.m0all.testBit i)=
  (((a>>>c.sh0).testBit i&&c.m0all.testBit i)&&((b>>>c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTA]
 cases a.testBit (c.sh0+i)<;>cases b.testBit (c.sh0+i)<;>cases c.m0all.testBit i<;>decide
lemma q200 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (a:Nat) :
  wV1 c (Nat.xor a c.all1v)=wV1 c a:=by
 have h2n:=n2P n
 have EQ:c.sh1+6*((c.shTT-c.sh1)/6)<=c.shTT+2^n:=by
  have:=hc.sh1_le;have:=hc.p1_dvd;omega
 apply wg;intro i;unfold wV1
 rw [hc.m1_eq,hc.m12_eq,kh,kh]
 by_cases hi:i<(c.shTT-c.sh1)/6
 ·
  simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
   show c.sh1+6*i<c.shTT+2^n by omega,show c.sh1+6*i+1<c.shTT+2^n by omega,
   show c.sh1+6*i+2<c.shTT+2^n by omega,show c.sh1+6*i+3<c.shTT+2^n by omega,
   show c.sh1+6*i+4<c.shTT+2^n by omega,show c.sh1+6*i+5<c.shTT+2^n by omega,
   decide_true,bBT,jp]
 . simp [hi]
lemma y4 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (rU a b:Nat) (Dp:Nat.lor rU (wU c (Nat.lor a b))=c.lok) :
  Nat.land (Nat.xor c.lok rU) (wi c a)=0/\Nat.land (Nat.xor c.lok rU) (wi c b)=0:=by
 constructor<;>(
  apply nEQ;intro i;
  have h1:=congrArg (fun z=>z.testBit i) Dp;
  rw [nLA,nXO,nTA,nTX,nZT,
    hc.lok_eq,nTB,zw hc];
  rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
  by_cases hi:i<c.k
  ·
   simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1⊢
   revert h1;cases rU.testBit i<;>cases a.testBit i<;>cases b.testBit i<;>
    cases a.testBit (c.k+i)<;>cases b.testBit (c.k+i)<;>decide
  . simp [hi])
lemma q10 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (rU a b:Nat) (Dp:Nat.lor rU (Nat.lor (wU c a) (wU c (Nat.lor a b)))=c.lok) :
  Nat.land (Nat.xor c.lok rU) (wi c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) Dp
 rw [nLA,nXO,nTA,nTX,nZT,
   hc.lok_eq,nTB,zw hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
   hc.lok_eq,nTB] at h1
 by_cases hi:i<c.k
 ·
  simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1⊢
  revert h1;cases rU.testBit i<;>cases a.testBit i<;>cases b.testBit i<;>
   cases a.testBit (c.k+i)<;>cases b.testBit (c.k+i)<;>decide
 . simp [hi]
lemma vw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (rU a b:Nat) (Dp:Nat.lor rU (wU c (Nat.land a b))=c.lok) :
  Nat.land (Nat.xor c.lok rU) (k1 c a)=0/\Nat.land (Nat.xor c.lok rU) (k1 c b)=0:=by
 constructor<;>(
  apply nEQ;intro i;
  have h1:=congrArg (fun z=>z.testBit i) Dp;
  rw [nLA,nXO,nTA,nTX,nZT,
    hc.lok_eq,nTB,q13 hc];
  rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
  by_cases hi:i<c.k
  ·
   simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1⊢
   revert h1;cases rU.testBit i<;>cases a.testBit i<;>cases b.testBit i<;>
    cases a.testBit (c.k+i)<;>cases b.testBit (c.k+i)<;>decide
  . simp [hi])
lemma jb {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (rU a b:Nat) (Dp:Nat.lor rU (Nat.lor (wU c a) (wU c (Nat.land a b)))=c.lok) :
  Nat.land (Nat.xor c.lok rU) (k1 c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) Dp
 rw [nLA,nXO,nTA,nTX,nZT,
   hc.lok_eq,nTB,q13 hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
   hc.lok_eq,nTB] at h1
 by_cases hi:i<c.k
 ·
  simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1⊢
  revert h1;cases rU.testBit i<;>cases a.testBit i<;>cases b.testBit i<;>
   cases a.testBit (c.k+i)<;>cases b.testBit (c.k+i)<;>decide
 . simp [hi]
lemma wk {m x y:Nat} (hx:Nat.land m x=0) (hy:Nat.land m y=0) :
  Nat.land m (Nat.lor x y)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) hx
 have h2:=congrArg (fun z=>z.testBit i) hy
 simp only [nLA,nLO,nTA,nTO,nZT] at h1 h2⊢
 revert h1 h2;cases m.testBit i<;>cases x.testBit i<;>cases y.testBit i<;>decide
lemma zz {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {ws:List (BFn n × Nat)}
  (Am:∀u v:Fin n->Bool,f u=false->f v=true->∃p∈ws,p.1 u≠p.1 v) :
  yx c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have AM:=zl n rp c.shTT
 have IP : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q149,hc.lok_eq,nTB]
 by_cases hi:i<c.k
 ·
  simp only [hi,decide_true,lAN]
  obtain ⟨hu,hv⟩:=hc.cov_ok i hi
  obtain ⟨p,hp,hne⟩:=Am _ _ hu hv
  refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
  rw [vp hc,if_pos hi,qm _ _ (by rw [AM];omega),
    qm _ _ (by rw [AM];omega)]
  cases h1:p.1 (q1 n ((aR n rp c).getD i 0))<;>
   cases h2:p.1 (q1 n ((aR n rp c).getD (c.k+i) 0))<;>simp_all
 ·
  simp only [hi,decide_false]
  rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
  rw [vp hc,if_neg hi] at htb;cases htb
lemma q6 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {ws:List (BFn n × Nat)}
  (Am:∀u v:Fin n->Bool,f u=false->f v=true->∃p∈ws,p.1 u=false/\p.1 v=true) :
  v4 c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have AM:=zl n rp c.shTT
 have IP : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q148,hc.lok_eq,nTB]
 by_cases hi:i<c.k
 ·
  simp only [hi,decide_true,lAN]
  obtain ⟨hu,hv⟩:=hc.cov_ok i hi
  obtain ⟨p,hp,hpu,hpv⟩:=Am _ _ hu hv
  refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
  rw [vd hc,if_pos hi,qm _ _ (by rw [AM];omega),
   qm _ _ (by rw [AM];omega),hpu,hpv];rfl
 ·
  simp only [hi,decide_false]
  rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
  rw [vd hc,if_neg hi] at htb;cases htb
lemma q112 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (g:BFn n) (i:Nat) :
  z6 (wV0 c (eL rp c g)) i=
   if i<(c.sh1-c.sh0)/6 then
    let rows:=aR n rp c
    v6 (g (q1 n (rows.getD (c.sh0+6*i) 0)))
     (g (q1 n (rows.getD (c.sh0+6*i+1) 0)))
     (g (q1 n (rows.getD (c.sh0+6*i+2) 0)))
     (g (q1 n (rows.getD (c.sh0+6*i+3) 0)))
     (g (q1 n (rows.getD (c.sh0+6*i+4) 0)))
     (g (q1 n (rows.getD (c.sh0+6*i+5) 0)))
   else 0:=by
 have h2n:=n2P n
 have AM:=zl n rp c.shTT
 have EQ:c.sh0+6*((c.sh1-c.sh0)/6)<=c.shTT:=by
  have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 unfold wV0;rw [hc.m0_eq,yy]
 by_cases hi:i<(c.sh1-c.sh0)/6
 ·
  simp only [hi,↓reduceIte]
  have htb:∀off<6,(wA0 c (eL rp c g)).testBit (6*i+off)=
    g (q1 n ((aR n rp c).getD (c.sh0+6*i+off) 0)):=by
   intro off Lt;unfold wA0
   rw [nLA,nTA,hc.m0all_eq,nTB]
   simp only [show 6*i+off<6*((c.sh1-c.sh0)/6) by omega,decide_true,Hg]
   change ((eL rp c g)>>>c.sh0).testBit (6*i+off)=_
   rw [nTS,←nAA,qm _ _ (by rw [AM];omega)]
  rw [show 6*i=6*i+0 by omega,htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
    htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)]
  simp only [nAZ]
 . simp [hi]
lemma q111 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c) (g:BFn n) (i:Nat) :
  z6 (wV1 c (eL rp c g)) i=
   if i<(c.shTT-c.sh1)/6 then
    let rows:=aR n rp c
    zq (g (q1 n (rows.getD (c.sh1+6*i) 0)))
     (g (q1 n (rows.getD (c.sh1+6*i+1) 0)))
     (g (q1 n (rows.getD (c.sh1+6*i+2) 0)))
     (g (q1 n (rows.getD (c.sh1+6*i+3) 0)))
     (g (q1 n (rows.getD (c.sh1+6*i+4) 0)))
     (g (q1 n (rows.getD (c.sh1+6*i+5) 0)))
   else 0:=by
 have h2n:=n2P n
 have AM:=zl n rp c.shTT
 have EQ:c.sh1+6*((c.shTT-c.sh1)/6)<=c.shTT:=by
  have:=hc.sh1_le;have:=hc.p1_dvd;omega
 unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh]
 by_cases hi:i<(c.shTT-c.sh1)/6
 ·
  simp only [hi,↓reduceIte]
  rw [qm _ _ (by rw [AM];omega),qm _ _ (by rw [AM];omega),
    qm _ _ (by rw [AM];omega),qm _ _ (by rw [AM];omega),
    qm _ _ (by rw [AM];omega),qm _ _ (by rw [AM];omega)]
 . simp [hi]
lemma zi {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} {g:BFn n} {tg:Nat} {r:List (BFn n × Nat)}
  (hs:s<=10)
  (htr:TR f s ((g,tg)::r))
  (AM:((g,tg)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (wV0 c (eL rp c g))=true:=by
 set rows:=aR n rp c
 set m:=(c.sh1-c.sh0)/6
 have hsum:Nat.add (zf c (AQ rows r)) (wV0 c (BI rows g))=zf c (AQ rows ((g,tg)::r)):=by
  simp only [AQ,lMC,zf,lFC,v8];omega
 unfold qb;rw [hsum,hc.a29_0_eq,hc.b5_0_eq]
 have IE:∀(p:Nat × Nat) (i:Nat),z6 (wV0 c p.1) i<=if i<m then 3 else 0:=by
  intro p i;unfold wV0;rw [hc.m0_eq,yy];split;exact yr _ _ _ _ _ _;omega
 have hls:=fun i=>q47 (fun p:Nat × Nat=>wV0 c p.1) m IE (AQ rows ((g,tg)::r)) (by rw [AQ,lLM,AM];omega) i
 apply ky _ m
 ·
  intro i;have ⟨h1,h2⟩:=hls i
  change z6 ((AQ rows ((g,tg)::r)).foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0) i<=_
  have IR:(AQ rows ((g,tg)::r)).length=s+1:=by rw [AQ,lLM,AM]
  rw [h1];rw [IR] at h2
  by_cases hi:i<m<;>simp only [hi,↓reduceIte] at h2⊢<;>omega
 ·
  intro i hi;have ⟨h1,_⟩:=hls i
  change 3<=z6 ((AQ rows ((g,tg)::r)).foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0) i
  rw [h1]
  have Gu:((AQ rows ((g,tg)::r)).map fun p=>z6 (wV0 c p.1) i)=
    ((g,tg)::r).map fun p=>
     v6 (p.1 (q1 n (rows.getD (c.sh0+6*i) 0)))
      (p.1 (q1 n (rows.getD (c.sh0+6*i+1) 0)))
      (p.1 (q1 n (rows.getD (c.sh0+6*i+2) 0)))
      (p.1 (q1 n (rows.getD (c.sh0+6*i+3) 0)))
      (p.1 (q1 n (rows.getD (c.sh0+6*i+4) 0)))
      (p.1 (q1 n (rows.getD (c.sh0+6*i+5) 0))):=by
   simp only [AQ,Fe];apply List.map_congr_left
   intro p _;dsimp only [Function.comp];rw [q112 hc p.1 i,if_pos hi]
  rw [Gu]
  obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p0_ok i hi
  exact kk htr AM _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
lemma vt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {ws:List (BFn n × Nat)} (AM:ws.length<=11)
  (FG:∀r0 r1 r2 r3 r4 r5:Fin n->Bool,
   f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
   3<=(ws.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
  z3 c (va c (eW rp c ws))=true:=by
 set rows:=aR n rp c
 set m:=(c.shTT-c.sh1)/6
 unfold z3;rw [hc.a29_1_eq,hc.b5_1_eq]
 have IE:∀(p:Nat × Nat) (i:Nat),z6 (wV1 c p.1) i<=if i<m then 3 else 0:=by
  intro p i;unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh];split;exact q52 _ _ _ _ _ _;omega
 have hls:=fun i=>q47 (fun p:Nat × Nat=>wV1 c p.1) m IE (AQ rows ws) (by rw [AQ,lLM];omega) i
 apply ky _ m
 ·
  intro i;have ⟨h1,h2⟩:=hls i
  change z6 ((AQ rows ws).foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0) i<=_
  have IR:(AQ rows ws).length=ws.length:=lLM _
  rw [h1];rw [IR] at h2
  by_cases hi:i<m<;>simp only [hi,↓reduceIte] at h2⊢<;>omega
 ·
  intro i hi;have ⟨h1,_⟩:=hls i
  change 3<=z6 ((AQ rows ws).foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0) i
  rw [h1]
  have Gu:((AQ rows ws).map fun p=>z6 (wV1 c p.1) i)=
    ws.map fun p=>
     zq (p.1 (q1 n (rows.getD (c.sh1+6*i) 0)))
      (p.1 (q1 n (rows.getD (c.sh1+6*i+1) 0)))
      (p.1 (q1 n (rows.getD (c.sh1+6*i+2) 0)))
      (p.1 (q1 n (rows.getD (c.sh1+6*i+3) 0)))
      (p.1 (q1 n (rows.getD (c.sh1+6*i+4) 0)))
      (p.1 (q1 n (rows.getD (c.sh1+6*i+5) 0))):=by
   simp only [AQ,Fe];apply List.map_congr_left
   intro p _;dsimp only [Function.comp];rw [q111 hc p.1 i,if_pos hi]
  rw [Gu]
  obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p1_ok i hi
  exact FG _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
abbrev PN (c:Cfg) (w tg:Nat) (l2:List (Nat × Nat)) (pl2:PList):PList:=
 PList.cons w tg (wi c w) (q63 c w) (k1 c w) (wC c w) (wU c w) (wA0 c w) (wV0 c w) (wV1 c w)
  (yx c l2) (v4 c l2) (zf c l2) (va c l2) pl2
inductive AE (c:Cfg):PList->List (Nat × Nat)->Prop where
 | nil:AE c PList.nil []
 | cons (w tg:Nat) (tl:PList) (rest:List (Nat × Nat)) :
  AE c tl rest->
  AE c
   (PN c w tg rest tl)
   ((w,tg)::rest)
lemma q82 (c:Cfg) (ws:List (Nat × Nat)) :
  ∃pl,kt c ws=(yx c ws,v4 c ws,zf c ws,va c ws,pl)/\AE c pl ws:=by
 induction ws with
 | nil=>exact ⟨PList.nil,rfl,AE.nil⟩
 | cons p rest ih=>
  rcases p with ⟨w,tg⟩;obtain ⟨tl,htl,hsp⟩:=ih
  refine ⟨_,?_,AE.cons w tg tl rest hsp⟩;simp only [kt,htl];rfl
lemma AE.AS {c:Cfg} {pl:PList} {ws:List (Nat × Nat)} (h:AE c pl ws) :
  AS pl=ws:=by
 induction h with | nil=>rfl | cons _ _ _ _ _ ih=>exact congrArg _ ih
lemma q84 (c:Cfg) (ws:List (Nat × Nat)) (a ta alo nahi a0 v0a:Nat)
  (pre mid:List (Nat × Nat)) (pmU pmV0:Nat) (pl:PList) :
  we c ws a ta alo nahi a0 v0a pmU pmV0 pl=
   vx c ws (fun _=>true) a ta alo nahi a0 v0a pre pmU pmV0 mid pl:=by
 induction pl generalizing pmU pmV0 mid with
 | nil=>rfl
 | cons b tb blo bhi nbhi cb ub b0 v0b v1b postC BF Ah Dd post ih=>
  simp only [we,vx]
  have hor :
   (if (ta.beq 2||tb.beq 2)=true then false
    else
      let okOrA:=((c.lok.xor (pmU.lor BF)).land alo).beq 0
      let okOrB:=((c.lok.xor (pmU.lor BF)).land blo).beq 0
      if okOrA=true then
        let w:=a.lor b;let rV0:=pmV0.add Ah;let v0w:=qi c.m0 (a0.lor b0)
        okOrB&&qj c.all1v ws w||!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w||
         !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
      else if (okOrB&&!tb.beq 1)=true then
        qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)
      else false)=
   (if (ta.beq 2||tb.beq 2)=true then false
    else
      let okOrA:=((c.lok.xor (pmU.lor BF)).land alo).beq 0
      let okOrB:=((c.lok.xor (pmU.lor BF)).land blo).beq 0
      if okOrA=true then
        let w:=a.lor b;let rV0:=pmV0.add Ah;let v0w:=qi c.m0 (a0.lor b0)
        if (okOrB&&qj c.all1v ws w&&true)=true then true
        else if (!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
        else !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
      else if (okOrB&&!tb.beq 1)=true then
        qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)&&true
      else false):=by
   split
   . rfl
   . dsimp only;split
     . cases ((c.lok.xor (pmU.lor BF)).land blo).beq 0<;>cases qj c.all1v ws (a.lor b)<;>
       cases ta.beq 1<;>cases tb.beq 1<;>
       cases qb c ((pmV0.add Ah).add v0a) (qi c.m0 (a0.lor b0))<;>
       cases qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.lor b0))<;>rfl
     . split<;>simp
  have Dm :
   (if (ta.beq 1||tb.beq 1)=true then false
    else
      let okAndA:=((c.lok.xor (pmU.lor BF)).land nahi).beq 0
      let okAndB:=((c.lok.xor (pmU.lor BF)).land nbhi).beq 0
      if okAndA=true then
        let w:=a.land b;let rV0:=pmV0.add Ah;let v0w:=qi c.m0 (a0.land b0)
        okAndB&&qj c.all1v ws w||ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w||
         tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
      else if (okAndB&&tb.beq 0)=true then
        qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)
      else false)=
   (if (ta.beq 1||tb.beq 1)=true then false
    else
      let okAndA:=((c.lok.xor (pmU.lor BF)).land nahi).beq 0
      let okAndB:=((c.lok.xor (pmU.lor BF)).land nbhi).beq 0
      if okAndA=true then
        let w:=a.land b;let rV0:=pmV0.add Ah;let v0w:=qi c.m0 (a0.land b0)
        if (okAndB&&qj c.all1v ws w&&true)=true then true
        else if (ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
        else tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
      else if (okAndB&&tb.beq 0)=true then
        qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)&&true
      else false):=by
   split
   . rfl
   . dsimp only;split
     . cases ((c.lok.xor (pmU.lor BF)).land nbhi).beq 0<;>cases qj c.all1v ws (a.land b)<;>
       cases ta.beq 0<;>cases tb.beq 0<;>
       cases qb c ((pmV0.add Ah).add v0a) (qi c.m0 (a0.land b0))<;>
       cases qb c ((pmV0.add Ah).add v0b) (qi c.m0 (a0.land b0))<;>rfl
     . split<;>simp
  rw [hor,Dm,ih ((b,tb)::mid) (Nat.lor pmU ub) (Nat.add pmV0 v0b)]
lemma q140 (c:Cfg) (ws:List (Nat × Nat)) (preU Ak:Nat) (pre:List (Nat × Nat)) (pl:PList) :
  q26 c ws preU Ak pl=js c ws (fun _=>true) preU Ak pre pl:=by
 induction pl generalizing preU Ak pre with
 | nil=>rfl
 | cons a ta alo ahi nahi ca ua a0 v0a v1a postC BF Ah Dd suf ih=>
  simp only [q26,js,q84 c ws a ta alo nahi a0 v0a pre [] preU Ak suf]
  split;rfl;exact ih _ _ _
lemma wu (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) :
  BO c s ws=Ch c s ws (fun _=>true):=by
 unfold BO Ch
 split
 . rfl
 ·
  cases kt c ws with
  | mk totC r1=>cases r1 with
  | mk totU r2=>cases r2 with
  | mk totV0 r3=>cases r3 with
  | mk totV1 pl=>
   dsimp only
   cases Nat.sub (Nat.add s 2) (q164 ws) with
   | zero=>rfl
   | succ d=>
    cases d with
    | zero=>
     cases z3 c totV1
     . simp only [bFT,↓reduceIte];rw [q140 c ws 0 0 []]
     . rfl
    | succ d2=>cases d2<;>rfl
lemma y8 {α:Type} (x : α) (a b:List α):(x::a++b).Perm (a++x::b):=
 List.perm_middle.symm
lemma v7 {α:Type} (p:List α) (x : α) (a b:List α) :
  (p++x::a++b).Perm (p++a++x::b):=by
 simpa [lAA] using (lPM (a:=x) (l₁:=a) (l₂:=b)).symm.append_left p
lemma q130 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preU Ak:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::l2))
  (hU:preU=v4 c pre) (hV0:Ak=zf c pre)
  (Aa:∀pl2,AE c pl2 l2->
   w7 c ws AB (v4 c (pre++l1)) (zf c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w7 c ws AB preU Ak pre pl=true:=by
 induction l1 generalizing pre preU Ak pl with
 | nil=>
  cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold w7;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,y0 c hp,vu c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q128 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preC preU Ak BV:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:Ak=zf c pre) (hV1:BV=va c pre)
  (Aa:∀pl2,AE c pl2 l2->
   w6 c ws AB (yx c (pre++l1)) (v4 c (pre++l1)) (zf c (pre++l1)) (va c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w6 c ws AB preC preU Ak BV pre pl=true:=by
 induction l1 generalizing pre preC preU Ak BV pl with
 | nil=>
  cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV0,hV1];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold w6;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q126 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 l2 pre:List (Nat × Nat)) (a ta preC:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::l2)) (hC:preC=yx c pre)
  (Aa:∀pl2,AE c pl2 l2->
   w5 c ws AB (yx c (pre++l1)) (l1.reverse++pre)
    (PN c a ta l2 pl2)=true) :
  w5 c ws AB preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold w5;dsimp only;apply q4
   apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
   intro pl2 hpl2
   have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
   rw [lCA,yo c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q132 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
  (hsp:AE c pl (m1++(b,tb)::m2))
  (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
  (Aa:∀pl2,AE c pl2 m2->
   ke c ws AB a ta (wi c a) (k1 c a) (wA0 c a) pre
    (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  ke c ws AB a ta (wi c a) (k1 c a) (wA0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold ke;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ tl htl
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q97 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU Ak:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hU:preU=v4 c pre) (hV0:Ak=zf c pre)
  (Aa:∀pl2,AE c pl2 l2->
   ke c ws AB a ta (wi c a) (k1 c a) (wA0 c a) (l1.reverse++pre)
    (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q98 c ws AB preU Ak pre pl=true:=by
 induction l1 generalizing pre preU Ak pl with
 | nil=>
  cases hsp with
  | cons _ _ tl _ htl=>
   unfold q98;apply q5
   apply q132 c ws AB a ta pre mid l2 [] b tb preU Ak tl htl (by simp [hU]) (by simp [hV0])
   intro pl2 hpl2;simpa using Aa pl2 hpl2
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold q98;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q105 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
  (hsp:AE c pl (m1++(b,tb)::m2))
  (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
  (Aa:∀pl2,AE c pl2 m2->
   vx c ws AB a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre
    (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  vx c ws AB a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold vx;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ tl htl
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q65 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU Ak:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hU:preU=v4 c pre) (hV0:Ak=zf c pre)
  (Aa:∀pl2,AE c pl2 l2->
   vx c ws AB a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
    (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  js c ws AB preU Ak pre pl=true:=by
 induction l1 generalizing pre preU Ak pl with
 | nil=>
  cases hsp with
  | cons _ _ tl _ htl=>
   unfold js;apply q5
   apply q105 c ws AB a ta pre mid l2 [] b tb preU Ak tl htl (by simp [hU]) (by simp [hV0])
   intro pl2 hpl2;simpa using Aa pl2 hpl2
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold js;apply q4
   apply ih ((w,tg)::pre) _ _ tl htl
    (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [y0 c hp,vu c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q131 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (AB:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV0 pmV1:Nat) (pl:PList)
  (hsp:AE c pl (m1++(b,tb)::m2))
  (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid))
  (hV0:pmV0=zf c (pre++mid)) (hV1:pmV1=va c (pre++mid))
  (Aa:∀pl2,AE c pl2 m2->
   kd c ws Aq AB a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre
    (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  kd c ws Aq AB a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmC pmU pmV0 pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV0 pmV1 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV0,hV1];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold kd;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ _ _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
    (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q95 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (AB:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU Ak BV:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:Ak=zf c pre) (hV1:BV=va c pre)
  (Aa:∀pl2,AE c pl2 l2->
   kd c ws Aq AB a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q96 c ws Aq AB preC preU Ak BV pre pl=true:=by
 induction l1 generalizing pre preC preU Ak BV pl with
 | nil=>
  cases hsp with
  | cons _ _ tl _ htl=>
   unfold q96;apply q5
   apply q131 c ws Aq AB a ta pre mid l2 [] b tb preC preU Ak BV tl htl
    (by simp [hC]) (by simp [hU]) (by simp [hV0]) (by simp [hV1])
   intro pl2 hpl2;simpa using Aa pl2 hpl2
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold q96;apply q4
   apply ih ((w,tg)::pre) _ _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp,y0 c hp,vu c hp,kz c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q129 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (totV0:Nat) (AB:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV1:Nat) (pl:PList)
  (hsp:AE c pl (m1++(b,tb)::m2))
  (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid)) (hV1:pmV1=va c (pre++mid))
  (Aa:∀pl2,AE c pl2 m2->
   kc c ws Aq totV0 AB a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre
    (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  kc c ws Aq totV0 AB a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre pmC pmU pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV1 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV1];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold kc;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ _ _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
    (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
    (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp,y0 c hp,kz c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q93 (c:Cfg) (ws:List (Nat × Nat)) (Aq:Bool) (totV0:Nat) (AB:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU BV:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::mid++(b,tb)::l2))
  (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV1:BV=va c pre)
  (Aa:∀pl2,AE c pl2 l2->
   kc c ws Aq totV0 AB a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q94 c ws Aq totV0 AB preC preU BV pre pl=true:=by
 induction l1 generalizing pre preC preU BV pl with
 | nil=>
  cases hsp with
  | cons _ _ tl _ htl=>
   unfold q94;apply q5
   apply q129 c ws Aq totV0 AB a ta pre mid l2 [] b tb preC preU BV tl htl
    (by simp [hC]) (by simp [hU]) (by simp [hV1])
   intro pl2 hpl2;simpa using Aa pl2 hpl2
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold q94;apply q4
   apply ih ((w,tg)::pre) _ _ _ tl htl
    (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
    (by rw [hV1];exact qt _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp,y0 c hp,kz c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q127 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC:Nat) (pl:PList)
  (hsp:AE c pl (m1++(b,tb)::m2)) (hC:pmC=yx c (pre++mid))
  (Aa:∀pl2,AE c pl2 m2->
   k9 c ws AB a ta (wi c a) (q63 c a) (wC c a) pre
    (yx c (pre++mid++m1)) (m1.reverse++mid)
    (PN c b tb m2 pl2)=true) :
  k9 c ws AB a ta (wi c a) (q63 c a) (wC c a) pre pmC mid pl=true:=by
 induction m1 generalizing mid pmC pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC];simpa using Aa tl htl
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold k9;dsimp only;apply q4;apply q4
   apply ih ((w,tg)::mid) _ tl htl
    (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
   intro pl2 hpl2
   have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
    simpa [lAA] using v7 pre (w,tg) mid t
   rw [yo c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q91 (c:Cfg) (ws:List (Nat × Nat)) (AB:List (Nat × Nat)->Bool)
  (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC:Nat) (pl:PList)
  (hsp:AE c pl (l1++(a,ta)::mid++(b,tb)::l2)) (hC:preC=yx c pre)
  (Aa:∀pl2,AE c pl2 l2->
   k9 c ws AB a ta (wi c a) (q63 c a) (wC c a) (l1.reverse++pre)
    (yx c (pre++l1++mid)) mid.reverse
    (PN c b tb l2 pl2)=true) :
  q92 c ws AB preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil=>
  cases hsp with
  | cons _ _ tl _ htl=>
   unfold q92;apply q5
   apply q127 c ws AB a ta pre mid l2 [] b tb preC tl htl (by simp [hC])
   intro pl2 hpl2;simpa using Aa pl2 hpl2
 | cons x t ih=>
  cases hsp with
  | cons w tg tl _ htl=>
   unfold q92;apply q4
   apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
   intro pl2 hpl2
   have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
    simpa [lAA] using y8 (w,tg) pre (t++mid)
   rw [yo c hp]
   simpa [lRC,lAA] using Aa pl2 hpl2
lemma q81 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {ws:List (BFn n × Nat)}
  (htr:TR f 1 ws) :
  j6 c (eW rp c ws)=true:=by
 set rows:=aR n rp c
 have Fq:=zl n rp c.shTT
 rcases htr.inv_succ with
  ⟨a,ta,r,save,CS,_,_,_,_,_,_,_,AY⟩ |
  ⟨a,ta,b,tb,r,ka,kb,CS,_,_,_,_,_,_,_,_,_,AY⟩ |
  ⟨a,ta,b,tb,r,ka,kb,CS,_,_,_,_,_,_,_,_,_,AY⟩
 ·
  obtain ⟨tg,heq⟩:=AY.inv_zero
  cases save<;>simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
  ·
   obtain ⟨⟨Bp,_⟩,rfl⟩:=heq
   rw [List.perm_singleton.1 CS];simp only [AQ,lMC,List.map_nil,j6,Nat.beq_eq]
   rw [←qv hc,Bp,hc.goalv_eq]
  . cases heq.2
 ·
  obtain ⟨tg,heq⟩:=AY.inv_zero
  cases ka<;>cases kb<;>simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
  ·
   obtain ⟨⟨hj,_⟩,rfl⟩:=heq
   rcases List.perm_pair.1 CS with rfl | rfl<;>
    simp only [AQ,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
   . left;rw [←qc,hj,hc.goalv_eq]
   . left;rw [q7,←qc,hj,hc.goalv_eq]
  all_goals cases heq.2
 ·
  obtain ⟨tg,heq⟩:=AY.inv_zero
  cases ka<;>cases kb<;>simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
  ·
   obtain ⟨⟨hm,_⟩,rfl⟩:=heq
   rcases List.perm_pair.1 CS with rfl | rfl<;>
    simp only [AQ,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
   . right;rw [←q9,hm,hc.goalv_eq]
   . right;rw [q108,←q9,hm,hc.goalv_eq]
  all_goals cases heq.2
lemma jc {α:Type} {a w : α} {ta:Nat} {r:List (α × Nat)} {save:Bool}
  (h:AP ((a,ta)::r)):AP ((w,if ta=3 then 2 else 0)::qk save (a,0) r):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split<;>omega
 ·
  rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
  . dsimp only;omega
  . exact h p (List.mem_cons_of_mem _ hp3)
lemma k5 {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
  (h:AP ((a,ta)::(b,tb)::r)) :
  AP ((w,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;omega
 ·
  rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
  . dsimp only;split<;>omega
  ·
   rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
   . dsimp only;split<;>omega
   . exact h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp4))
lemma yw {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
  (h:AP ((a,ta)::(b,tb)::r)) :
  AP ((w,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split<;>omega
 ·
  rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
  . dsimp only;omega
  ·
   rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
   . dsimp only;omega
   . exact h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp4))
lemma kv {n:Nat} (a b:BFn n):AV a b=AV b a:=by funext x;simp [AV,Bool.or_comm]
lemma ku {n:Nat} (a b:BFn n):AU a b=AU b a:=by funext x;simp [AU,Bool.and_comm]
lemma q137 {α:Type} (ka kb:Bool) (a b : α) (r:List α) :
  (qk ka a (qk kb b r)).Perm (qk kb b (qk ka a r)):=by
 cases ka<;>cases kb<;>simp only [qk,bFT,↓reduceIte]
 . exact lPR _
 . exact lPR _
 . exact lPR _
 . exact List.Perm.swap _ _ _
lemma ql {α:Type} (l1 mid l2:List α) (a b : α) :
  (l1++a::mid++b::l2).Perm (a::b::(l1++mid++l2)):=by
 have h1:(l1++a::(mid++b::l2)).Perm (a::(l1++mid++b::l2)):=by
  simpa [lAA] using (lPM (a:=a) (l₁:=l1) (l₂:=mid++b::l2))
 have h2:(l1++mid++b::l2).Perm (b::(l1++mid++l2)):=
  lPM (a:=b) (l₁:=l1++mid) (l₂:=l2)
 simpa [lAA] using h1.trans (lPC a h2)
lemma q135 (a b d:Nat):Nat.lor (Nat.lor d b) a=Nat.lor a (Nat.lor b d):=by
 rw [q7 _ a,q7 d b]
lemma jq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((AV a b,t)::r)) :
  Nat.lor (yx c (eW rp c r))
   (Nat.xor (Nat.lor (wi c (eL rp c a)) (wi c (eL rp c b)))
    (Nat.lor (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,qc,q169 hc] at h0
 rw [q7];exact h0
lemma wq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((AU a b,t)::r)) :
  Nat.lor (yx c (eW rp c r))
   (Nat.xor (Nat.land (wi c (eL rp c a)) (wi c (eL rp c b)))
    (Nat.land (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,q9,q121 hc] at h0
 rw [q7];exact h0
lemma zx {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)}
  (h:TR f s ((w,tw)::(x,tx)::r)) :
  Nat.lor (Nat.lor (yx c (eW rp c r)) (wC c (eL rp c x)))
   (wC c (eL rp c w))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp] at h0
 rw [q135];exact h0
lemma zp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
  (h:∀u v,f u=false->f v=true->∃p∈(AV a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
  Nat.land (Nat.xor c.lok (v4 c (eW rp c r))) (wi c (eL rp c a))=0:=by
 apply q10 hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0
 rw [q7 (v4 c _),q7 (wU c (BI _ a)),qq];exact h0
lemma zn {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
  (h:∀u v,f u=false->f v=true->∃p∈(AU a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
  Nat.land (Nat.xor c.lok (v4 c (eW rp c r))) (k1 c (eL rp c a))=0:=by
 apply jb hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0
 rw [q7 (v4 c _),q7 (wU c (BI _ a)),qq];exact h0
lemma yj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)} (AM:((w,tw)::(x,tx)::r).length<=11)
  (FG:∀r0 r1 r2 r3 r4 r5:Fin n->Bool,
   f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
   3<=(((w,tw)::(x,tx)::r).map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
  z3 c (Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
   (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h1:=vt hc AM FG
 simp only [qy,w1] at h1
 have heq:Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
   (wV1 c (eL rp c w))=
   Nat.add (wV1 c (eL rp c w))
    (Nat.add (wV1 c (eL rp c x)) (va c (eW rp c r))):=by
  simp only [v8];omega
 rw [show yg c.sh1 c.m1 c.m12 (eL rp c w)=wV1 c (eL rp c w) from rfl,heq]
 exact h1
lemma k2 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:∀u v,f u=false->f v=true->∃p∈(AV a b,t)::r,p.1 u=false/\p.1 v=true) :
  Nat.lor (v4 c (eW rp c r)) (wU c (Nat.lor (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0;rw [q7];exact h0
lemma yt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (h:∀u v,f u=false->f v=true->∃p∈(AU a b,t)::r,p.1 u=false/\p.1 v=true) :
  Nat.lor (v4 c (eW rp c r)) (wU c (Nat.land (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0;rw [q7];exact h0
lemma kr {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((AV a b,t)::r))
  (AM:((AV a b,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr AM
 unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma k8 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((AU a b,t)::r))
  (AM:((AU a b,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (Nat.land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr AM
 unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma vq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((AV a b,t)::(x,tx)::r))
  (AM:((AV a b,t)::(x,tx)::r).length=s+1) :
  qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
   (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr AM
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma vf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((AU a b,t)::(x,tx)::r))
  (AM:((AU a b,t)::(x,tx)::r).length=s+1) :
  qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
   (qi c.m0 (Nat.land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr AM
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma q16 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a:BFn n} {t:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((BE a,t)::r))
  (AM:((BE a,t)::r).length=s+1) :
  qb c (zf c (eW rp c r)) (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr AM
 unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma q15 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {a:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
  (htr:TR f s ((BE a,t)::(a,tx)::r))
  (AM:((BE a,t)::(a,tx)::r).length=s+1) :
  qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c a)))
   (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr AM
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma jf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {w:BFn n} {t:Nat} {r:List (BFn n × Nat)} (AM:((w,t)::r).length<=11)
  (FG:∀r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
   3<=(((w,t)::r).map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
  z3 c (Nat.add (va c (eW rp c r)) (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h0:=vt hc AM FG
 simp only [qy,w1] at h0;rw [qt] at h0;exact h0
lemma q17 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
  (Gg:AP ws_b)
  (htr:TR f (s+1) ws_b)
  (AB:List (Nat × Nat)->Bool)
  (hon:∀zs_b,AP zs_b->
   TR f s zs_b->
   AB (eW rp c zs_b)=true) :
  Ch c s (eW rp c ws_b) AB=true:=by
 cases s with
 | zero=>unfold Ch;simp only [q0,↓reduceIte];exact q81 hc htr
 | succ s' =>
  have MD:Nat.beq (s'+1) 0=false:=q2 (Nat.succ_ne_zero s')
  unfold Ch;simp only [MD,bFT,↓reduceIte]
  obtain ⟨pl,MB,hsp⟩:=q82 c (eW rp c ws_b)
  rw [MB];dsimp only;rw [q187,show (eW rp c ws_b).length=ws_b.length from lLM _]
  have hws_len_le:ws_b.length<=s'+3:=htr.len_le
  have ET:∀{a ta r save},ws_b.Perm ((a,ta)::r)->
    ta≠1->ta≠2->(ta=3->save=false)->
    BE a≠(fun _=>false)->BE a≠(fun _=>true)->BE a≠a->(∀x∈r,x.1≠BE a)->
    TR f (s'+1) ((BE a,if ta=3 then 2 else 0)::qk save (a,0) r)->
    ∃l1 l2,ws_b=l1++(a,ta)::l2/\(save=true->ta=0)/\
     qj c.all1v (eW rp c ws_b) (eL rp c (BE a))=true/\
     AP ((BE a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2))/\
     TR f (s'+1)
      ((BE a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=by
   intro a ta r save hp h1 h2 h3 h0 h1' hna hnr AY
   have hvw:=jo hc ws_b (BE a) h0 h1' fun p hpm=>by
    rcases List.mem_cons.1 (hp.subset hpm) with rfl | Id;exact hna.symm;exact hnr p Id
   have Db:=Gg.perm hp
   have hta_le:ta<=3:=Db (a,ta) (by simp)
   have FD:save=true->ta=0:=fun hst=>by
    have hne3:ta≠3:=fun e=>by rw [h3 e] at hst;cases hst
    omega
   obtain ⟨l1,l2,hws,hrp⟩:=q68 hp
   have hkp:((BE a,if ta=3 then 2 else 0)::qk save (a,0) r).Perm
     ((BE a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=
    lPC _ (by cases save<;>simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _)
   exact ⟨l1,l2,hws,FD,hvw,(jc Db).perm hkp,AN.perm hkp AY⟩
  have Cy:∀{a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r)->
    ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false)->
    AV a b≠(fun _=>false)->AV a b≠(fun _=>true)->AV a b≠a->AV a b≠b->(∀x∈r,x.1≠AV a b)->
    TR f (s'+1)
     ((AV a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))->
    ∃l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2/\
     ta'≠2/\tb'≠2/\(ta'=1->ka'=false)/\(tb'=1->kb'=false)/\
     qj c.all1v (eW rp c ws_b) (eL rp c (AV a' b'))=true/\
     AP ((AV a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2)))/\
     TR f (s'+1)
      ((AV a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))):=by
   intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr AY
   have hvw:=jo hc ws_b (AV a b) h0 h1 fun p hpm=>by
    rcases List.mem_cons.1 (hp.subset hpm) with rfl | Id;exact hna.symm
    rcases List.mem_cons.1 Id with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
   have Db:=Gg.perm hp
   rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
   ·
    have hkp:((AV a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
      ((AV a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) (l1++mid++l2))):=
     lPC _ (by cases ka<;>cases kb<;>simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
    exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(k5 Db).perm hkp,AN.perm hkp AY⟩
   ·
    have hkp:((AV a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
      ((AV b a,0)::qk kb (b,if tb=3 then 1 else 0) (qk ka (a,if ta=3 then 1 else 0) (l1++mid++l2))):=by
     rw [kv b a];apply lPC;refine (q137 ka kb _ _ r).trans ?_
     cases kb<;>cases ka<;>simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
    rw [kv a b] at hvw
    exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(k5 Db).perm hkp,AN.perm hkp AY⟩
  have CR:∀{a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r)->
    ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false)->
    AU a b≠(fun _=>false)->AU a b≠(fun _=>true)->AU a b≠a->AU a b≠b->(∀x∈r,x.1≠AU a b)->
    TR f (s'+1)
     ((AU a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))->
    ∃l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2/\
     ta'≠1/\tb'≠1/\(ta'≠0->ka'=false)/\(tb'≠0->kb'=false)/\
     qj c.all1v (eW rp c ws_b) (eL rp c (AU a' b'))=true/\
     AP ((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2)))/\
     TR f (s'+1)
      ((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))):=by
   intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr AY
   have hvw:=jo hc ws_b (AU a b) h0 h1 fun p hpm=>by
    rcases List.mem_cons.1 (hp.subset hpm) with rfl | Id;exact hna.symm
    rcases List.mem_cons.1 Id with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
   have Db:=Gg.perm hp
   rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
   ·
    have hkp:((AU a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
      ((AU a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) (l1++mid++l2))):=
     lPC _ (by cases ka<;>cases kb<;>simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
    exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(yw Db).perm hkp,AN.perm hkp AY⟩
   ·
    have hkp:((AU a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
      ((AU b a,if tb=3\/ta=3 then 1 else 0)::qk kb (b,0) (qk ka (a,0) (l1++mid++l2))):=by
     have IC:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=by
      by_cases h1:ta=3<;>by_cases h2:tb=3<;>simp [h1,h2]
     rw [ku b a,IC]
     apply lPC;refine (q137 ka kb _ _ r).trans ?_
     cases kb<;>cases ka<;>simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
    rw [ku a b] at hvw
    exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(yw Db).perm hkp,AN.perm hkp AY⟩
  have BJ:∀(l1 mid l2:List (BFn n × Nat)),
    Nat.lor (yx c ([]++eW rp c l1++eW rp c mid)) (yx c (eW rp c l2))=yx c (eW rp c (l1++mid++l2))/\
    Nat.lor (v4 c ([]++eW rp c l1++eW rp c mid)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++mid++l2))/\
    Nat.add (zf c ([]++eW rp c l1++eW rp c mid)) (zf c (eW rp c l2))=zf c (eW rp c (l1++mid++l2))/\
    Nat.add (va c ([]++eW rp c l1++eW rp c mid)) (va c (eW rp c l2))=va c (eW rp c (l1++mid++l2))/\
    qx ((eW rp c l1).reverse++[]) (qx (eW rp c mid).reverse (eW rp c l2))=eW rp c (l1++mid++l2):=by
   intro l1 mid l2
   refine ⟨?_,?_,?_,?_,?_⟩
   . rw [←vc];simp [AQ,lAA]
   . rw [←zu];simp [AQ,lAA]
   . rw [←zy];simp [AQ,lAA]
   . rw [←y6];simp [AQ,lAA]
   . simp [q18,AQ,lAA]
  generalize hsl:Nat.sub (Nat.add (s'+1) 2) ws_b.length=slack
  cases slack with
  | zero=>
   have AM:ws_b.length=s'+3:=by simp at hsl;omega
   have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc (qf htr AM)
   simp only [hup,q0,bTA]
   rcases htr.inv_succ with
    ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,AY⟩ |
    ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩ |
    ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩
   ·
    have hle:=AY.len_le;have GI:=hp.length_eq
    cases save<;>simp [qk] at AM hle GI<;>omega
   ·
    obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,_,_,hvw,htc,AC⟩:=
     Cy hp hta htb hka hkb h0 h1 hna hnb hnr AY
    have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
    cases ka'<;>cases kb'<;>simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle<;>try omega
    simp only [qk,bFT,↓reduceIte] at htc AC
    have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
     simpa [hws,AQ,lAA] using hsp
    apply q97 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl CE rfl rfl
    intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.AS]
    obtain ⟨_,hU,hV0,_,hR⟩:=BJ l1 mid l2;rw [hU,hV0,hR]
    apply q5
    have AH:((AV a' b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
    have Bc:=k2 hc (qf AC AH)
    have ⟨hm1,hm2⟩:=y4 hc _ _ _ Bc
    have Az:=kr hc hs AC AH
    have AR:=hon _ htc AC
    simp only [q2 DG,q2 DI,bNF,wk hm1 hm2,q0,Az,←qc,hvw,bTA]
    exact AR
   ·
    obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,_,_,hvw,htc,AC⟩:=
     CR hp hta htb hka hkb h0 h1 hna hnb hnr AY
    have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
    cases ka'<;>cases kb'<;>simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle<;>try omega
    simp only [qk,bFT,↓reduceIte] at htc AC
    have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
     simpa [hws,AQ,lAA] using hsp
    apply q97 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl CE rfl rfl
    intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.AS]
    obtain ⟨_,hU,hV0,_,hR⟩:=BJ l1 mid l2;rw [hU,hV0,hR]
    apply q4;apply q5
    have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
    have Bc:=yt hc (qf AC AH)
    have ⟨hm1,hm2⟩:=vw hc _ _ _ Bc
    have Az:=k8 hc hs AC AH
    have AR:=hon _ htc AC
    have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
    simp only [q2 DG,q2 DI,bNF,wk hm1 hm2,q0,Az,←q9,hvw,hwt,bTA]
    exact AR
  | succ slack' =>
   cases slack' with
   | zero=>
    have AM:ws_b.length=s'+2:=by simp at hsl;omega
    have Kj:ws_b.length<=11:=by omega
    cases Jz:z3 c (va c (eW rp c ws_b))
    ·
     have Em : ¬ (∀r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
       3<=(ws_b.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=
      fun h=>by rw [vt hc Kj h] at Jz;cases Jz
     have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc ((qh htr AM).resolve_right Em)
     simp only [bFT,↓reduceIte,hup,q0,bTA]
     rcases htr.inv_succ with
      ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩
     ·
      exfalso;have hle:=AY.len_le;have GI:=hp.length_eq
      cases save
      ·
       apply Em;intro r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
       have hv:=kk AY (by simp [qk] at AM GI⊢;omega) r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
       have IS:∀l:List (BFn n × Nat),(l.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum<=
         (l.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
        intro l;induction l with | nil=>simp | cons x t iht=>simp only [lMC,List.sum_cons];have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5);omega
       have hs1:=le_trans hv (IS _)
       simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,BE,jp] at hs1
       rw [(hp.map _).sum_eq];exact hs1
      . simp [qk] at AM hle GI;omega
     ·
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       Cy hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q65 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl CE rfl rfl
      intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.AS]
      obtain ⟨_,hU,hV0,_,hR⟩:=BJ l1 mid l2;rw [hU,hV0,hR]
      apply q5
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((AV a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Ex:=(qh AC AH).resolve_right fun hcs=>Em fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' =>by
        have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
        rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
        simp only [lMC,List.sum_cons,AV] at h1s⊢
        have:=q14 (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
       have Bc:=k2 hc Ex
       have ⟨hm1,hm2⟩:=y4 hc _ _ _ Bc
       have AR:=hon _ htc AC
       simp only [hm1,hm2,q0,↓reduceIte];apply q5
       simp only [bTA,←qc,hvw];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       have AH:((AV a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
        have h0:=qf AC AH;rw [kv] at h0;exact zp hc h0
       have Az:=vq hc hs AC AH
       have AR:=hon _ htc AC
       have JW:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
       have Ib:Nat.beq (Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))) 0=true:=qz hm2
       split
       ·
        apply q4;apply q4
        simp only [q2 DK,bNF,Ib,Az,←qc,hvw,bTA,JW];exact AR
       . simp only [Ib,q2 DK,bNF,bTA,↓reduceIte,Az,←qc,hvw,JW];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have AH:((AV a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hm1:=zp hc (qf AC AH)
       have Az:=vq hc hs AC AH
       have AR:=hon _ htc AC
       have GJ:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
       simp only [hm1,q0,↓reduceIte]
       apply q4;apply q5
       simp only [q2 Bv,bNF,Az,←qc,hvw,bTA,GJ];exact AR
      . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     ·
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       CR hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q65 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl CE rfl rfl
      intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.AS]
      obtain ⟨_,hU,hV0,_,hR⟩:=BJ l1 mid l2;rw [hU,hV0,hR]
      apply q4;apply q5
      have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Ex:=(qh AC AH).resolve_right fun hcs=>Em fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' =>by
        have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
        rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
        simp only [lMC,List.sum_cons,AU] at h1s⊢
        have:=je (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
       have Bc:=yt hc Ex
       have ⟨hm1,hm2⟩:=vw hc _ _ _ Bc
       have AR:=hon _ htc AC
       simp only [hm1,hm2,q0,↓reduceIte];apply q5
       simp only [bTA,←q9,hvw,hwt];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
        have h0:=qf AC AH;rw [ku] at h0;exact zn hc h0
       have Az:=vf hc hs AC AH
       have AR:=hon _ htc AC
       have Ib:Nat.beq (Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))) 0=true:=qz hm2
       have hwt0:(if ta'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by subst DJ;simp [Nat.beq_eq]
       split
       ·
        apply q4;apply q4
        rw [hwt];simp only [qz DJ,Ib,Az,←q9,hvw,bTA];exact AR
       . rw [hwt0];simp only [Ib,qz DJ,bTA,↓reduceIte,Az,←q9,hvw];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hm1:=zn hc (qf AC AH)
       have Az:=vf hc hs AC AH
       have AR:=hon _ htc AC
       simp only [hm1,q0,↓reduceIte]
       apply q4;apply q5
       rw [hwt];simp only [qz CH,Az,←q9,hvw,bTA];exact AR
      . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
    ·
     simp only [↓reduceIte,bOT]
     rcases htr.inv_succ with
      ⟨a,ta,r,save,hp,Bv,Fd,GJ,h0,h1,hna,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩
     ·
      left
      obtain ⟨l1,l2,hws,_,hvw,htc,AC⟩:=ET hp Bv Fd GJ h0 h1 hna hnr AY
      have hle:=AC.len_le;have EC:l1.length+l2.length+1=s'+2:=by have:=congrArg List.length hws;simp at this;omega
      cases save
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((BE a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+2:=by simp;omega
       have Bc:Nat.lor (v4 c (eW rp c (l1++l2))) (Nat.land (wC c (eL rp c a)) (wi c (eL rp c a)))=c.lok:=by
        have h0u:=q6 hc (qf AC AH)
        simp only [qy,vo,qv hc,q168 hc] at h0u
        rw [q7];exact h0u
       have Az:=q16 hc hs AC AH
       have AR:=hon _ htc AC
       have CE:AE c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,AQ] using hsp
       apply q130 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 pl CE rfl rfl
       intro pl2 hpl2;unfold w7;dsimp only;rw [hpl2.AS,q18];apply q5
       have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [←zu];simp [AQ]
       have h1v:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [←zy];simp [AQ]
       have DA:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
       simp only [h1u,h1v,It,lRR,←kj,q2 Bv,q2 Fd,
        bNF,Bc,q0,Az,←qv hc,hvw,DA,bTA]
       exact AR
      . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       Cy hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) AB
       (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl CE rfl rfl rfl rfl
      intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,hU,hV0,hV1,hR⟩:=BJ l1 mid l2;rw [hC,hU,hV0,hV1,hR]
      apply q5
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((AV a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=jq hc AC
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have Bc:=k2 hc hcu
        have ⟨hm1,hm2⟩:=y4 hc _ _ _ Bc
        simp only [Aw,q0,↓reduceIte];apply q5
        simp only [Am,q0,hm1,hm2,bTA,Hi,←qc,hvw];exact AR
       ·
        have ID:=jf hc (by omega:((AV a' b',0)::(l1++mid++l2)).length<=11) hcs
        split
        . apply q5;simp only [Am,q0,←qc,ID,Hh,bTA,hvw];exact AR
        . simp only [Am,q0,←qc,ID,bTA,hvw];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       have AH:((AV a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hcu:=qf AC AH
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
        rw [kv] at hcu;exact zp hc hcu
       have Az:=vq hc hs AC AH
       have AR:=hon _ htc AC
       have JW:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
       simp only [Aw,q0,↓reduceIte];apply q4;apply q4
       simp only [q2 DK,bNF,hm2,q0,Az,←qc,hvw,bTA,JW];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have AH:((AV a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hcu:=qf AC AH
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have hm1:=zp hc hcu
       have Az:=vq hc hs AC AH
       have AR:=hon _ htc AC
       have GJ:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
       simp only [Aw,q0,↓reduceIte];apply q4;apply q5
       simp only [q2 Bv,bNF,hm1,q0,Az,←qc,hvw,bTA,GJ];exact AR
      . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       CR hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have hle:=AC.len_le;have EC:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) AB
       (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl CE rfl rfl rfl rfl
      intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,hU,hV0,hV1,hR⟩:=BJ l1 mid l2;rw [hC,hU,hV0,hV1,hR]
      apply q4;apply q5
      have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=wq hc AC
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have Bc:=yt hc hcu
        have ⟨hm1,hm2⟩:=vw hc _ _ _ Bc
        simp only [Aw,q0,↓reduceIte];apply q5
        simp only [Am,q0,hm1,hm2,bTA,Hi,←q9,hvw,hwt];exact AR
       ·
        have ID:=jf hc (by omega:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
        split
        . apply q5;simp only [Am,q0,←q9,ID,Hh,bTA,hvw,hwt];exact AR
        . simp only [Am,q0,←q9,ID,bTA,hvw,hwt];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hcu:=qf AC AH
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
        rw [ku] at hcu;exact zn hc hcu
       have Az:=vf hc hs AC AH
       have AR:=hon _ htc AC
       simp only [Aw,q0,↓reduceIte];apply q4;apply q4
       rw [hwt];simp only [qz DJ,hm2,q0,Az,←q9,hvw,bTA];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hcu:=qf AC AH
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have hm1:=zn hc hcu
       have Az:=vf hc hs AC AH
       have AR:=hon _ htc AC
       simp only [Aw,q0,↓reduceIte];apply q4;apply q5
       rw [hwt];simp only [qz CH,hm1,q0,Az,←q9,hvw,bTA];exact AR
      . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
   | succ slack'' =>
    cases slack'' with
    | zero=>
     have AM:ws_b.length=s'+1:=by simp at hsl;omega
     simp only [bOT]
     rcases htr.inv_succ with
      ⟨a,ta,r,save,hp,Bv,Fd,GJ,h0,h1,hna,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩
     ·
      left
      obtain ⟨l1,l2,hws,FD,hvw,htc,AC⟩:=ET hp Bv Fd GJ h0 h1 hna hnr AY
      have EC:l1.length+l2.length+1=s'+1:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,AQ] using hsp
      apply q128 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 0 0 pl CE rfl rfl rfl rfl
      intro pl2 hpl2;unfold w6;dsimp only;rw [hpl2.AS,q18];apply q5
      have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [←vc];simp [AQ]
      have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [←zu];simp [AQ]
      have h1v0:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [←zy];simp [AQ]
      have h1v1:Nat.add (va c ([]++eW rp c l1)) (va c (eW rp c l2))=va c (eW rp c (l1++l2)):=by rw [←y6];simp [AQ]
      simp only [h1c,h1u,h1v0,h1v1,It,lRR,q2 Bv,q2 Fd,
       bOS,bFT,↓reduceIte,bOT]
      cases save
      ·
       left;simp only [qk,bFT,↓reduceIte] at htc AC
       have AH:((BE a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+1:=by simp;omega
       have Am:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
        have hc0:=zz hc (yd AC)
        simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
       have Lw:(Nat.beq (Nat.lor (v4 c (eW rp c (l1++l2))) (Nat.land (wC c (eL rp c a)) (wi c (eL rp c a)))) c.lok||
         z3 c (Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))))=true:=by
        rcases qh AC AH with hcu | hcs
        ·
         have h0u:=q6 hc hcu
         simp only [qy,vo,qv hc,q168 hc] at h0u
         rw [q7] at h0u;rw [h0u,q0];rfl
        ·
         have h1s:=vt hc (by omega:((BE a,if ta=3 then 2 else 0)::(l1++l2)).length<=11) hcs
         simp only [qy,w1,qv hc,q200 hc] at h1s
         have LS:Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))=
          Nat.add (wV1 c (eL rp c a)) (va c (eW rp c (l1++l2))):=by simp;omega
         rw [LS,h1s];simp
       have AR:=hon _ htc AC
       have DA:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
       simp only [Am,q0,Lw,←qv hc,hvw,DA,←kj,bTA];exact AR
      ·
       right;have CH:=FD rfl;simp only [qk,↓reduceIte,CH] at htc AC
       have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl
       rw [h03] at htc AC
       have AH:((BE a,0)::(a,0)::(l1++l2)).length=s'+2:=by simp;omega
       have Bc:Nat.lor (v4 c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
        have h0u:=q6 hc (qf AC AH)
        simp only [qy,vo,qv hc] at h0u
        rw [←qq,q78 hc,q7] at h0u;exact h0u
       have Az:=q15 hc hs AC AH
       have AR:=hon _ htc AC
       simp only [CH,q0,Bc,Az,←qv hc,hvw,←kj,bTA];exact AR
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       Cy hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have EC:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) AB
       (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl CE rfl rfl rfl
      intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,hU,_,hV1,hR⟩:=BJ l1 mid l2;rw [hC,hU,hV1,hR]
      apply q5
      have DA:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
      have FH:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Am:=jq hc AC;have AR:=hon _ htc AC
       split<;>simp only [Am,q0,←qc,hvw,bTA,bOT]
       . left;left;left;exact AR
       . left;left;exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       have AH:((AV a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=zx hc AC;rw [q41,q169 hc] at Am
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
         rw [kv] at hcu;exact zp hc hcu
        simp only [Aw,q0,↓reduceIte,bOT];left;right
        simp only [q2 DK,bNF,Am,hm2,q0,Hi,←qc,hvw,FH,bTA]
        exact AR
       ·
        have h2s:=yj hc (by omega:((AV a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
        split<;>simp only [bOT]
        . left;right;simp only [q2 DK,bNF,Am,q0,←qc,h2s,Hh,hvw,FH,bTA];exact AR
        . right;simp only [q2 DK,bNF,Am,q0,←qc,h2s,hvw,FH,bTA];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have AH:((AV a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=zx hc AC;rw [q41,q169 hc] at Am
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have hm1:=zp hc hcu
        simp only [Aw,q0,↓reduceIte,bOT];left;left;right
        simp only [q2 Bv,bNF,Am,hm1,q0,Hi,←qc,hvw,DA,bTA]
        exact AR
       ·
        have h2s:=yj hc (by omega:((AV a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
        split<;>simp only [bOT]
        . left;left;right;simp only [q2 Bv,bNF,Am,q0,←qc,h2s,Hh,hvw,DA,bTA];exact AR
        . left;right;simp only [q2 Bv,bNF,Am,q0,←qc,h2s,hvw,DA,bTA];exact AR
      ·
       simp only [qk,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       have AH:((AV a' b',0)::(a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=zk (ka:=true) (kb:=true) (qf AC AH u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have JX:zf c (eW rp c ((a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)))=zf c (eW rp c ws_b):=by
        have h1:zf c (eW rp c ws_b)=zf c (eW rp c ((a',ta')::(b',tb')::(l1++mid++l2))):=by
         rw [hws];exact vu c ((ql l1 mid l2 _ _).map _)
        rw [h1];rfl
       have Az:=kr hc hs AC AH;rw [JX] at Az
       have AR:=hon _ htc AC
       simp only [Aw,q0,↓reduceIte,bOT];right
       simp only [q2 Bv,q2 DK,bNF,Az,←qc,hvw,DA,FH,bTA]
       exact AR
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       CR hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have EC:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) AB
       (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl CE rfl rfl rfl
      intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,hU,_,hV1,hR⟩:=BJ l1 mid l2;rw [hC,hU,hV1,hR]
      apply q4;apply q5
      have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
      have DL:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
      simp only [q2 DG,q2 DI,bOS,bFT,↓reduceIte]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Am:=wq hc AC;have AR:=hon _ htc AC
       split<;>simp only [Am,q0,←q9,hvw,bTA,bOT,DL]
       . left;left;left;exact AR
       . left;left;exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=zx hc AC;rw [q40,q121 hc] at Am
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
         rw [ku] at hcu;exact zn hc hcu
        simp only [Aw,q0,↓reduceIte,bOT];left;right
        rw [DL];simp only [qz DJ,Am,hm2,q0,Hi,←q9,hvw,bTA];exact AR
       ·
        have h2s:=yj hc (by omega:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length<=11) hcs
        split<;>simp only [bOT]
        . left;right;simp only [DL,qz DJ,Am,q0,←q9,h2s,Hh,hvw,bTA];exact AR
        . right;simp only [DL,qz DJ,Am,q0,←q9,h2s,hvw,bTA];exact AR
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have AH:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
       have Am:=zx hc AC;rw [q40,q121 hc] at Am
       have AR:=hon _ htc AC
       rcases qh AC AH with hcu | hcs
       ·
        have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
         obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
         exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
        have hm1:=zn hc hcu
        simp only [Aw,q0,↓reduceIte,bOT];left;left;right
        rw [DL];simp only [qz CH,Am,hm1,q0,Hi,←q9,hvw,bTA];exact AR
       ·
        have h2s:=yj hc (by omega:((AU a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length<=11) hcs
        split<;>simp only [bOT]
        . left;left;right;simp only [DL,qz CH,Am,q0,←q9,h2s,Hh,hvw,bTA];exact AR
        . left;right;simp only [DL,qz CH,Am,q0,←q9,h2s,hvw,bTA];exact AR
      ·
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       simp only [qk,↓reduceIte,CH,DJ] at htc AC
       have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
       rw [h03] at htc AC
       have AH:((AU a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have Aw:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
        obtain ⟨p,hpm,h1u,h2v⟩:=za (ka:=true) (kb:=true) (qf AC AH u v hu hv)
        exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
       have BX:((AU a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((AU a' b',0)::ws_b):=by
        apply lPC;rw [hws,CH,DJ];exact (ql l1 mid l2 _ _).symm
       have Az:=k8 hc hs (AN.perm BX AC) (by rw [←BX.length_eq];exact AH)
       have AR:=hon _ (htc.perm BX) (AN.perm BX AC)
       simp only [Aw,q0,↓reduceIte,bOT];right
       simp only [CH,DJ,q0,Az,←q9,hvw,bTA];exact AR
    | succ _=>
     simp only [bOT]
     rcases htr.inv_succ with
      ⟨a,ta,r,save,hp,Bv,Fd,GJ,h0,h1,hna,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩ |
      ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,AY⟩
     ·
      left
      obtain ⟨l1,l2,hws,FD,hvw,htc,AC⟩:=ET hp Bv Fd GJ h0 h1 hna hnr AY
      have CE:AE c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,AQ] using hsp
      apply q126 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 pl CE rfl
      intro pl2 hpl2;unfold w5;dsimp only;rw [hpl2.AS,q18];apply q5
      have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [←vc];simp [AQ]
      simp only [h1c,It,lRR,q2 Bv,q2 Fd,
       bNF,bTA,←qv hc,hvw,bOT]
      cases save
      ·
       left;simp only [qk,bFT,↓reduceIte] at htc AC
       have Am:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
        have hc0:=zz hc (yd AC)
        simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
       have AR:=hon _ htc AC
       have DA:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
       simp only [Am,q0,bTA,DA,←kj];exact AR
      ·
       right;have CH:=FD rfl;simp only [qk,↓reduceIte,CH] at htc AC
       have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl;rw [h03] at htc AC
       have BX:((BE a,0)::(a,0)::(l1++l2)).Perm ((BE a,0)::ws_b):=
        lPC _ (by rw [hws,CH];exact List.perm_middle.symm)
       have AR:=hon _ (htc.perm BX) (AN.perm BX AC)
       simp only [CH,q0,bTA];exact AR
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       Cy hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q91 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl CE rfl
      intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,_,_,_,hR⟩:=BJ l1 mid l2;rw [hC,hR]
      apply q5
      have DA:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
      have FH:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
      simp only [q2 DG,q2 DI,bNF,bTA,←qc,hvw,bOT]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       left;left;left;simp only [jq hc AC,q0,bTA];exact hon _ htc AC
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       have Am:=zx hc AC;rw [q41,q169 hc] at Am
       left;right;simp only [q2 DK,bNF,Am,q0,FH,bTA];exact hon _ htc AC
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have Am:=zx hc AC;rw [q41,q169 hc] at Am
       left;left;right;simp only [q2 Bv,bNF,Am,q0,DA,bTA];exact hon _ htc AC
      ·
       simp only [qk,↓reduceIte] at htc AC
       have Bv:ta'≠1:=fun e=>by have:=DD e;cases this
       have DK:tb'≠1:=fun e=>by have:=DE e;cases this
       right;simp only [q2 Bv,q2 DK,bNF,DA,FH,bTA];exact hon _ htc AC
     ·
      right
      obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,DG,DI,DD,DE,hvw,htc,AC⟩:=
       CR hp hta htb hka hkb h0 h1 hna hnb hnr AY
      have CE:AE c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
       simpa [hws,AQ,lAA] using hsp
      apply q91 c (eW rp c ws_b) AB (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl CE rfl
      intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.AS]
      obtain ⟨hC,_,_,_,hR⟩:=BJ l1 mid l2;rw [hC,hR]
      apply q4;apply q5
      have DL:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
      simp only [q2 DG,q2 DI,bNF,bTA,←q9,hvw,bOT,DL]
      cases ka'<;>cases kb'
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       left;left;left;simp only [wq hc AC,q0,bTA];exact hon _ htc AC
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       have Am:=zx hc AC;rw [q40,q121 hc] at Am
       left;right;simp only [qz DJ,q0,Am,bTA];exact hon _ htc AC
      ·
       simp only [qk,bFT,↓reduceIte] at htc AC
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have Am:=zx hc AC;rw [q40,q121 hc] at Am
       left;left;right;simp only [qz CH,q0,Am,bTA];exact hon _ htc AC
      ·
       have CH:ta'=0:=Classical.byContradiction fun hne=>by have:=DD hne;cases this
       have DJ:tb'=0:=Classical.byContradiction fun hne=>by have:=DE hne;cases this
       simp only [qk,↓reduceIte,CH,DJ] at htc AC
       have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
       rw [h03] at htc AC
       have BX:((AU a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((AU a' b',0)::ws_b):=by
        apply lPC;rw [hws,CH,DJ];exact (ql l1 mid l2 _ _).symm
       right;simp only [CH,DJ,q0,bTA]
       exact hon _ (htc.perm BX) (AN.perm BX AC)
lemma wj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
  (Gg:AP ws_b)
  (htr:TR f (s+1) ws_b) :
  BO c s (eW rp c ws_b)=true:=by
 rw [wu]
 exact q17 hc hs Gg htr (fun _=>true) (fun _ _ _=>rfl)
def ki {n:Nat}:Nat->List (BFn n × Nat)->BFn n × Nat
 | _,[]=>((fun _=>false),0)
 | 0,a::_=>a
 | k+1,_::rest=>ki k rest
def yl {n:Nat}:Nat->List (BFn n × Nat)->List (BFn n × Nat)
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::yl k rest
def q136 {n:Nat} (code:Nat) (ws:List (BFn n × Nat)):List (BFn n × Nat):=
 if Nat.ble code 32 then
  let c:=Nat.sub code 1;let i:=Nat.shiftRight c 1;let save:=Nat.beq (Nat.land c 1) 1
  let (a,ta):=ki i ws;let wt:=if Nat.beq ta 3 then 2 else 0
  let w:=BE a;let r:=yl i ws
  if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
  let rem:=Nat.sub code 33
  let kb:=Nat.beq (Nat.land rem 1) 1
  let ka:=Nat.beq (Nat.land (Nat.shiftRight rem 1) 1) 1
  let conj:=Nat.beq (Nat.land (Nat.shiftRight rem 2) 1) 1
  let (i,j):=q42 (Nat.shiftRight rem 3) 16 1
  let (a,ta):=ki i ws;let (b,tb):=ki j ws
  let r:=yl i (yl j ws)
  if conj then
   let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
   let r1:=if kb then (b,0)::r else r
   let r2:=if ka then (a,0)::r1 else r1
   (AU a b,wt)::r2
  else
   let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
   let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
   (AV a b,0)::r2
def q31 {n:Nat} (xs_b:List (BFn n × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (BFn n × Nat)
 | 0,_,_=>xs_b
 | d+1,s,j=>
  let e:=q192 (PT s) j;let code:=Nat.land e 1023
  if Nat.beq code 0 then xs_b
  else q136 code (q31 xs_b PT d (Nat.add s 1) (Nat.land (Nat.shiftRight e 10) 8191))
def EU {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):List (BFn n × Nat):=
 q31 xs_b PT (Nat.sub cap s) s j
lemma q27 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
  jw i (AQ rows ws)=(BI rows (ki i ws).1,(ki i ws).2):=by
 induction i generalizing ws with
 | zero=>cases ws with | nil=>simp [jw,ki,AQ,q39] | cons _ _=>rfl
 | succ k ih=>cases ws with | nil=>simp [jw,ki,AQ,q39] | cons _ t=>exact ih t
lemma q28 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
  q38 i (AQ rows ws)=AQ rows (yl i ws):=by
 induction i generalizing ws with
 | zero=>cases ws<;>rfl
 | succ k ih=>cases ws with | nil=>rfl | cons p t=>simp only [qy,q38,yl,ih]
lemma q153 {n:Nat} (rows:List Nat) (code:Nat) (ws:List (BFn n × Nat)) :
  q203 (2^rows.length-1) code (AQ rows ws)=AQ rows (q136 code ws):=by
 unfold q203 q136;simp only [v5]
 split
 . simp only [q27,q28];split<;>simp [AQ,q145]
 ·
  simp only [q27,q28]
  split
  . cases Nat.beq (Nat.land (Nat.sub code 33) 1) 1<;>cases Nat.beq (Nat.land (Nat.shiftRight (Nat.sub code 33) 1) 1) 1<;>simp [AQ,q9]
  . cases Nat.beq (Nat.land (Nat.sub code 33) 1) 1<;>cases Nat.beq (Nat.land (Nat.shiftRight (Nat.sub code 33) 1) 1) 1<;>simp [AQ,qc]
lemma q119 {n:Nat} (rows:List Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (d s j:Nat) :
  q120 (2^rows.length-1) (AQ rows xs_b) PT d s j=AQ rows (q31 xs_b PT d s j):=by
 induction d generalizing s j with
 | zero=>rfl
 | succ d ih=>simp only [q120,q31,v5];split;rfl;rw [ih,q153]
lemma q102 {n:Nat} (rows:List Nat) (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
  Rgen (2^rows.length-1) cap (AQ rows xs_b) PT s j=AQ rows (EU cap xs_b PT s j):=
 q119 rows xs_b PT (Nat.sub cap s) s j
lemma q150 {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
  Rgen (2^(2^n)-1) cap (Ac n xs_b) PT s j=Ac n (EU cap xs_b PT s j):=by
 have AM:(List.range (2^n)).length=2^n:=List.length_range
 simpa [Ac,AQ,BB,AM] using q102 (List.range (2^n)) cap xs_b PT s j
lemma wm {n:Nat} (i:Nat) (ws:List (BFn n × Nat)):(yl i ws).Sublist ws:=by
 induction i generalizing ws with
 | zero=>cases ws with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih=>cases ws with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Bool) (x : α × Nat) (l:List (α × Nat))
  (hx:x.2<=3) (hl:AP l):AP (if b then x::l else l):=by
 intro p hp;cases b
 . exact hl p hp
 ·
  rcases List.mem_cons.1 hp with rfl | h'
  . exact hx
  . exact hl p h'
lemma vn {α:Type} (x : α × Nat) (l:List (α × Nat))
  (hx:x.2<=3) (hl:AP l):AP (x::l):=by
 intro p hp;rcases List.mem_cons.1 hp with rfl | h';exact hx;exact hl p h'
lemma q43 {n:Nat} (code:Nat) {ws:List (BFn n × Nat)} (h:AP ws) :
  AP (q136 code ws):=by
 unfold q136
 have her:∀i,AP (yl i ws):=fun i p hp=>h p ((wm i ws).subset hp)
 have La:∀i j,AP (yl i (yl j ws)):=fun i j p hp=>her j p ((wm i _).subset hp)
 split
 ·
  dsimp only;split
  . exact vn _ _ (by split<;>omega) (vn _ _ (by omega) (her _))
  . exact vn _ _ (by split<;>omega) (her _)
 ·
  dsimp only;split
  ·
   exact vn _ _ (by split<;>omega)
    (vj _ _ _ (by omega) (vj _ _ _ (by omega) (La _ _)))
  ·
   exact vn _ _ (by omega)
    (vj _ _ _ (by split<;>omega) (vj _ _ _ (by split<;>omega) (La _ _)))
lemma q59 {n:Nat} (cap:Nat) {xs_b:List (BFn n × Nat)} (h:AP xs_b)
  (PT:Nat->Nat) (s j:Nat):AP (EU cap xs_b PT s j):=by
 unfold EU;generalize Nat.sub cap s=d
 induction d generalizing s j with
 | zero=>exact h
 | succ d ih=>simp only [q31];split;exact h;exact q43 _ (ih _ _)
lemma q195 (T h fuel lo hi:Nat) (hlo:lo<hi):q167 T h fuel lo hi<hi:=by
 induction fuel generalizing lo hi with
 | zero=>exact hlo
 | succ fuel ih=>
  simp only [q167,v5];split
  ·
   rename_i hle;have Ki:lo+2<=hi:=Eq.mp Nat.ble_eq hle
   have FZ:Nat.div (Nat.add lo hi) 2=(lo+hi)/2:=rfl
   have HW:Nat.div (Nat.add lo hi) 2<hi:=by rw [FZ];omega
   have Gt:lo<Nat.div (Nat.add lo hi) 2:=by rw [FZ];omega
   split;exact ih _ hi HW;exact lt_trans (ih lo _ Gt) HW
  . exact hlo
lemma j8 (NN FL HT:Nat->Nat) (s h:Nat) (hne:q85 NN FL HT s h≠999999) :
  q85 NN FL HT s h<NN s:=by
 unfold q85 at hne⊢;simp only [v5] at hne⊢
 cases hz:Nat.beq (NN s) 0
 ·
  rw [hz] at hne;simp only [bFT,↓reduceIte] at hne⊢
  have Ge : 0<NN s:=by have:=y3 hz;omega
  cases hm:Nat.beq (q205 (HT s) (q167 (HT s) h (FL s) 0 (NN s))) h
  . rw [hm] at hne;simp only [bFT,↓reduceIte] at hne;exact absurd rfl hne
  . simp only [↓reduceIte];exact q195 (HT s) h (FL s) 0 (NN s) Ge
 . rw [hz] at hne;exact absurd rfl hne
lemma q181 (a b:Nat × Nat):Je a b=true↔a=b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp [Je,Nat.beq_eq]
lemma q142 (x:Nat × Nat) (bs bs':List (Nat × Nat)) (h:jy x bs=some bs'):bs.Perm (x::bs'):=by
 induction bs generalizing bs' with
 | nil=>simp [jy] at h
 | cons a t ih=>
  simp only [jy] at h;split at h
  . rename_i heq;cases h;rw [(q181 x a).1 heq]
  ·
   cases he:jy x t with
   | none=>rw [he] at h;cases h
   | some r=>rw [he] at h;cases h;exact (lPC a (ih r he)).trans (List.Perm.swap x a r)
lemma y5 (xs ys:List (Nat × Nat)) (h:jk xs ys=true):xs.Perm ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>exact List.Perm.nil | cons _ _=>simp [jk] at h
 | cons a t ih=>
  simp only [jk] at h
  cases he:jy a ys with
  | none=>rw [he] at h;cases h
  | some ys' =>rw [he] at h;exact (lPC a (ih ys' h)).trans (q142 a ys ys' he).symm
lemma q113 (x:Nat × Nat) (xs:List (Nat × Nat)):(q62 x xs).Perm (x::xs):=by
 induction xs with | nil=>exact lPR _ | cons a t ih=>simp only [q62];split;exact lPR _;exact (lPC a ih).trans (List.Perm.swap x a t)
lemma q64 (xs:List (Nat × Nat)):(q125 xs).Perm xs:=by
 induction xs with | nil=>exact List.Perm.nil | cons a t ih=>exact (q113 a (q125 t)).trans (lPC a ih)
lemma kg {n:Nat} (rp shTT:Nat) (ws:List (BFn n × Nat)) :
  q72 shTT (AQ (AZ n rp shTT) ws)=Ac n ws:=by
 induction ws with
 | nil=>rfl
 | cons p t ih=>
  rcases p with ⟨g,tg⟩;simp only [qy,q49,q72,v5,ih]
  have hsh:=q116 (n:=n) (q106 rp shTT) g
  rw [jj rp shTT] at hsh;rw [AZ,hsh]
lemma yk {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g) (ws:List (BFn n × Nat)) :
  ∃π:(Fin n->Bool)->(Fin n->Bool),Function.Bijective π/\(∀x,f (π x)=f x)/\
   wx g (Ac n ws)=Ac n (ws.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 obtain ⟨π,Ew,Cs,happ⟩:=hg;refine ⟨π,Ew,Cs,?_⟩
 induction ws with | nil=>rfl | cons p t ih=>rcases p with ⟨h,tg⟩;simp only [q49,lMC,wx,v5,happ,ih]
lemma yv {α β:Type} {f : α->β} (hf:Function.Injective f) :
  ∀{xs ys:List α},(xs.map f).Perm (ys.map f)->xs.Perm ys
 | [],ys,hp=>by cases ys with | nil=>exact List.Perm.nil | cons _ _=>exact absurd hp.length_eq (by simp)
 | x::xs,ys,hp=>by
  have Bd:f x∈ys.map f:=hp.subset (by simp)
  obtain ⟨y,hy,heq⟩:=List.mem_map.1 Bd
  have hxy:y=x:=hf heq;subst hxy
  obtain ⟨l1,l2,rfl⟩:=List.append_of_mem hy
  have hp2:(f y::xs.map f).Perm (f y::(l1++l2).map f):=
   hp.trans (by simpa [lMA] using (lPM (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
  exact (lPC y (yv hf (List.Perm.cons_inv hp2))).trans List.perm_middle.symm
lemma zv {n:Nat} (xs ys:List (BFn n × Nat)):(Ac n xs).Perm (Ac n ys)↔xs.Perm ys:=by
 constructor
 ·
  intro hp
  have Cu:Function.Injective (fun p:BFn n × Nat=>(BB n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e=>by
   simp only [Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
  exact yv Cu hp
 . exact fun hp=>hp.map _
lemma q19 {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g)
  (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (Ac n ws_b)) :
  ∃π:(Fin n->Bool)->(Fin n->Bool),Function.Bijective π/\(∀x,f (π x)=f x)/\
   (q69 g ws).Perm (Ac n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold q69;dsimp only;split
 ·
  obtain ⟨π,Ew,Cs,hmg⟩:=yk hg ws_b;refine ⟨π,Ew,Cs,?_⟩
  have HV:∀l,wx g l=l.map (fun p=>(ym g p.1,p.2)):=fun l=>by
   induction l with | nil=>rfl | cons p t ih=>simp [wx,v5,ih]
  have hmgp:(wx g ws).Perm (wx g (Ac n ws_b)):=by rw [HV,HV];exact hp.map _
  exact (q64 _).trans (hmgp.trans (by rw [hmg]))
 . exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa using hp⟩
lemma q20 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
  (EY:∀g∈gens,vh f g) (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (Ac n ws_b)) :
  ∃π:(Fin n->Bool)->(Fin n->Bool),Function.Bijective π/\(∀x,f (π x)=f x)/\
   (q35 gens ws).Perm (Ac n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 induction gens generalizing ws ws_b with
 | nil=>exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa [q35] using hp⟩
 | cons g rest ih=>
  obtain ⟨π1,hb1,hf1,hp1⟩:=q19 (EY g (by simp)) ws ws_b hp
  obtain ⟨π2,hb2,hf2,hp2⟩:=ih (fun g' hm=>EY g' (List.mem_cons_of_mem g hm)) (q69 g ws) _ hp1
  exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [q35,Fe,fCD] using hp2⟩
lemma q152 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
  (EY:∀g∈gens,vh f g) (ws_b:List (BFn n × Nat)) :
  ∃π:(Fin n->Bool)->(Fin n->Bool),Function.Bijective π/\(∀x,f (π x)=f x)/\
   (q186 gens (Ac n ws_b)).Perm (Ac n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold q186;have hs0:=q64 (Ac n ws_b)
 cases gens with
 | nil=>exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa using hs0⟩
 | cons g rest=>
  cases rest with
  | nil=>exact q19 (EY g (by simp)) _ ws_b hs0
  | cons g2 rest2=>
   obtain ⟨π1,hb1,hf1,hp1⟩:=q20 (g::g2::rest2) EY _ ws_b hs0
   obtain ⟨π2,hb2,hf2,hp2⟩:=q20 (g::g2::rest2) EY _ _ hp1
   exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [Fe,fCD] using hp2⟩
def w2 {n:Nat} (f:BFn n) (rows:List Nat) (NN:Nat->Nat)
  (BL:Nat->Nat->List (BFn n × Nat)) (BH:Nat->List (Nat × Nat)->Bool):Prop:=
 ∀s zs_b,BH s (AQ rows zs_b)=true->
  ∃j<NN s,∃π:(Fin n->Bool)->(Fin n->Bool),
   Function.Bijective π/\(∀x,f (π x)=f x)/\
   (zs_b.map fun p=>((fun x=>p.1 (π x)),p.2)).Perm (BL s j)
lemma q86 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
  (g0:List (Nat × Nat × Nat × Nat)) (hg0:vh f g0) (NN FL HT:Nat->Nat)
  (BL:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
  (hRtt:∀s j,Rtt s j=Ac n (BL s j)) :
  w2 f (AZ n rp shTT) NN BL (Cp shTT salt g0 Rtt NN FL HT):=by
 intro s zs_b h;unfold Cp at h;simp only [v5,kg] at h
 split at h
 ·
  rename_i h0;simp only [bAT,bNT,zh] at h0
  obtain ⟨hne,EG⟩:=h0;rw [hRtt] at EG
  exact ⟨_,j8 NN FL HT s _ hne,id,Function.bijective_id,fun _=>rfl,
   by simpa using (zv zs_b (BL s _)).1 (y5 _ _ EG)⟩
 ·
  simp only [bAT,bNT,zh] at h
  obtain ⟨hne,EG⟩:=h;obtain ⟨π,Ew,Cs,hmg⟩:=yk hg0 zs_b
  rw [hmg] at hne EG;rw [hRtt] at EG
  exact ⟨_,j8 NN FL HT s _ hne,π,Ew,Cs,(zv _ _).1 (y5 _ _ EG)⟩
lemma q37 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
  (path:List (List (Nat × Nat × Nat × Nat))) (Lx:∀g∈path,vh f g)
  (NN FL HT:Nat->Nat) (BL:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
  (hRtt:∀s j,Rtt s j=Ac n (BL s j)) :
  w2 f (AZ n rp shTT) NN BL (Bz shTT salt path Rtt NN FL HT):=by
 have CG:∀p:List (List (Nat × Nat × Nat × Nat)),(∀g∈p,vh f g)->∀s (zs_b:List (BFn n × Nat)),
   vm salt Rtt NN FL HT s p (Ac n zs_b)=true->
   ∃j<NN s,∃π:(Fin n->Bool)->(Fin n->Bool),Function.Bijective π/\(∀x,f (π x)=f x)/\
    (zs_b.map fun q=>((fun x=>q.1 (π x)),q.2)).Perm (BL s j):=by
  intro p;induction p with
  | nil=>
   intro _ s zs_b h
   simp only [vm,v5,bAT,bNT,zh] at h
   obtain ⟨hne,EG⟩:=h;rw [hRtt] at EG
   exact ⟨_,j8 NN FL HT s _ hne,id,Function.bijective_id,fun _=>rfl,
    by simpa using (zv zs_b (BL s _)).1 (y5 _ _ EG)⟩
  | cons g rest ih=>
   intro hp s zs_b h;simp only [vm,v5] at h
   split at h
   ·
    rename_i h0;simp only [bAT,bNT,zh] at h0
    obtain ⟨hne,EG⟩:=h0;rw [hRtt] at EG
    exact ⟨_,j8 NN FL HT s _ hne,id,Function.bijective_id,fun _=>rfl,
     by simpa using (zv zs_b (BL s _)).1 (y5 _ _ EG)⟩
   ·
    obtain ⟨π1,hb1,hf1,hmg⟩:=yk (hp g (by simp)) zs_b;rw [hmg] at h
    obtain ⟨j,hj,π2,hb2,hf2,CS⟩:=ih (fun g' hm=>hp g' (List.mem_cons_of_mem g hm)) s _ h
    exact ⟨j,hj,π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [Fe,fCD] using CS⟩
 intro s zs_b h;unfold Bz at h;rw [kg] at h;exact CG path Lx s zs_b h
lemma q55 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
  (gens:List (List (Nat × Nat × Nat × Nat))) (EY:∀g∈gens,vh f g)
  (aut:Nat->List (Nat × Nat × Nat × Nat)) (KR:∀k,vh f (aut k))
  (NN FL HT PT:Nat->Nat) (BL:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
  (hRtt:∀s j,Rtt s j=Ac n (BL s j)) :
  w2 f (AZ n rp shTT) NN BL (CO shTT salt gens aut Rtt NN FL HT PT):=by
 intro s zs_b h;unfold CO at h;simp only [v5,kg] at h
 split at h;· cases h
 ·
  rename_i Lr
  have hne:=y3 (Bool.eq_false_iff.2 Lr)
  set j:=q85 NN FL HT s (q75 salt (q186 gens (Ac n zs_b)))
  have hj:j<NN s:=j8 NN FL HT s _ hne
  set aidx:=Nat.shiftRight (q192 (PT s) j) 23
  obtain ⟨π1,hb1,hf1,hori⟩:=q152 gens EY zs_b
  obtain ⟨π2,hb2,hf2,hmg⟩:=yk (KR aidx) (BL s j)
  rw [hRtt,hmg] at h
  have JP:=(zv _ _).1 (hori.symm.trans (y5 _ _ h))
  obtain ⟨π2_inv,Ll,Gz⟩:=Function.bijective_iff_has_inverse.1 hb2
  have IK:Function.Bijective π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,Gz,Ll⟩
  have IL:∀x,f (π2_inv x)=f x:=fun x=>by have:=hf2 (π2_inv x);rw [Gz x] at this;exact this.symm
  refine ⟨j,hj,π1 ∘ π2_inv,hb1.comp IK,fun x=>by simp [hf1,IL],?_⟩
  have Gd:=JP.map (fun p:BFn n × Nat=>((fun x=>p.1 (π2_inv x)),p.2))
  have hrhs:(((BL s j).map fun p=>((fun x=>p.1 (π2 x)),p.2)).map fun p=>((fun x=>p.1 (π2_inv x)),p.2))=BL s j:=by
   rw [Fe]
   have hfg:((fun p:BFn n × Nat=>((fun x=>p.1 (π2_inv x)),p.2)) ∘ fun p:BFn n × Nat=>((fun x=>p.1 (π2 x)),p.2))=id:=by
    funext ⟨g,tg⟩;simp only [fCD,id];congr 1;funext x;exact congrArg g (Gz x)
   rw [hfg,List.map_id]
  rw [hrhs] at Gd
  simpa [Fe,fCD] using Gd
lemma BP (P:Nat->Bool) (len start:Nat) (h:span P len start=true) :
  ∀i,start<=i->i<start+len->P i=true:=by
 induction len generalizing start with
 | zero=>intro i h1 h2;omega
 | succ m ih=>
  simp only [span,bAT] at h;intro i h1 h2
  by_cases heq:i=start
  . subst heq;exact h.1
  . exact ih (start+1) h.2 i (by omega) (by omega)
lemma q179 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:Al n f rp c)
  (cap:Nat) (LR:cap<=11) (NN:Nat->Nat)
  (BL:Nat->Nat->List (BFn n × Nat)) (R:Nat->Nat->List (Nat × Nat))
  (hR:∀s j,R s j=eW rp c (BL s j))
  (hTags:∀s j,AP (BL s j))
  (BH:Nat->List (Nat × Nat)->Bool)
  (hFind:w2 f (aR n rp c) NN BL BH)
  (hBar:∀s≤cap,∀i<NN s,bar c BH R s i=true) :
  ∀s≤cap,∀i<NN s,
   ¬ TR f s (BL s i):=by
 intro s;induction s with
 | zero=>
  intro _ i hi htr;have hb:=hBar 0 (nZL cap) i hi;obtain ⟨tg,heq⟩:=htr.inv_zero
  simp only [bar,hR,heq,AQ,lMC,List.map_nil,hc.goalv_eq,q0] at hb;cases hb
 | succ s ih=>
  intro hs i hi htr
  have hih:=ih (by omega)
  have hb:=hBar (s+1) hs i hi
  simp only [bar,v8] at hb
  have Ea:Ch c s (R (s+1) i)
    (fun zs=> !(BH s zs)&&(Nat.beq s 0||BO c (Nat.sub s 1) zs))=false:=by simpa using hb
  have HB:Ch c s (eW rp c (BL (s+1) i))
    (fun zs=> !(BH s zs)&&(Nat.beq s 0||BO c (Nat.sub s 1) zs))=true:=by
   apply q17 hc (by omega:s<=10) (hTags (s+1) i) htr
   intro zs_b hzt KA
   have hnf:BH s (eW rp c zs_b)=false:=by
    cases hf:BH s (eW rp c zs_b)
    . rfl
    ·
     exfalso;obtain ⟨j,hj,π,Ew,Cs,CS⟩:=hFind s zs_b hf
     exact hih j hj (AN.perm CS (wp π Ew Cs KA))
   simp only [hnf,bNF,bTA]
   cases s with
   | zero=>rfl
   | succ s' =>
    simp only [q2 (Nat.succ_ne_zero s'),Bool.false_or]
    exact wj hc (by omega:s'<=10) hzt KA
  rw [hR,HB] at Ea;cases Ea
def BG (n:Nat) (f:BFn n):List (List (Nat × Nat × Nat × Nat))->List (List (Nat × Nat))->Bool
 | [],[]=>true
 | sw::sws,ps::pss=>
  kq n ps&&(q163 n ps==sw)&&(ym sw (BB n f)==BB n f)&&BG n f sws pss
 | _,_=>false
lemma ye (n:Nat) (f:BFn n) (gsw:List (List (Nat × Nat × Nat × Nat)))
  (gsp:List (List (Nat × Nat))) (h:BG n f gsw gsp=true) :
  ∀sw∈gsw,vh f sw:=by
 induction gsw generalizing gsp with
 | nil=>intro _ hm;cases hm
 | cons sw sws ih=>
  cases gsp with
  | nil=>simp [BG] at h
  | cons ps pss=>
   simp only [BG,bAT,beq_iff_eq] at h
   obtain ⟨⟨⟨hv,hmk⟩,Cs⟩,Ig⟩:=h
   intro g hg;rcases List.mem_cons.1 hg with rfl | hg2
   . rw [←hmk] at Cs⊢;exact kw f ps hv Cs
   . exact ih pss Ig g hg2
def Eo (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat))):Bool:=
 (List.range autp.length).all fun i=>
  let ps:=autp.getD i []
  kq n ps&&(q163 n ps==aut i)&&(ym (aut i) (BB n f)==BB n f)
lemma q58 (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat))
  (autp:List (List (Nat × Nat))) (h:Eo n f aut autp=true) (KX:∀i≥autp.length,aut i=[]) :
  ∀i,vh f (aut i):=by
 intro i;by_cases hi:i<autp.length
 ·
  have h1:=List.all_eq_true.1 h i (List.mem_range.2 hi)
  simp only [bAT,beq_iff_eq] at h1
  obtain ⟨⟨hv,hmk⟩,Cs⟩:=h1;rw [←hmk] at Cs⊢;exact kw f (autp.getD i []) hv Cs
 . rw [KX i (by omega)];exact q138 f
def w8 (n:Nat) (f:BFn n):Bool:=
 let t:=BB n f;!(Nat.beq t 0)&&!(Nat.beq t (2^(2^n)-1))
lemma ju (n:Nat) (f:BFn n) (h:w8 n f=true) :
  ∃y y':Fin n->Bool,f y≠f y':=by
 unfold w8 at h;simp only [bAT,bNT,zh] at h
 obtain ⟨Ia,Kp⟩:=h
 have hex1:∃r<2^n,f (q1 n r)=true:=by
  by_contra Cl;push Not at Cl;apply Ia;apply nEQ;intro r
  rw [vr,nZT];split;exact Bool.eq_false_iff.2 (Cl r ‹_›);rfl
 have hex0:∃r<2^n,f (q1 n r)=false:=by
  by_contra Cl;push Not at Cl;apply Kp;apply nEQ;intro r
  rw [vr,nTB];split
  ·
   rename_i hr;have:f (q1 n r)=true:=by cases hf:f (q1 n r);exact absurd hf (Cl r hr);rfl
   simp [hr,this]
  . rename_i hr;simp [hr]
 obtain ⟨r1,_,h1⟩:=hex1;obtain ⟨r0,_,h0⟩:=hex0
 exact ⟨q1 n r1,q1 n r0,by rw [h1,h0];decide⟩
def q77 (n:Nat) (f:BFn n):Bool:=
 (List.finRange n).all fun v=>
  (List.range (2^n)).any fun r=>let x:=q1 n r;f (Function.update x v (!x v))!=f x
lemma q44 (n:Nat) (f:BFn n) (h:q77 n f=true) :
  ∀v:Fin n,∃x:Fin n->Bool,f (Function.update x v (!x v))≠f x:=by
 intro v;have h1:=List.all_eq_true.1 h v (List.mem_finRange v)
 obtain ⟨r,_,hr⟩:=List.any_eq_true.1 h1;exact ⟨q1 n r,bne_iff_ne.1 hr⟩
def q147 (c:Cfg) (BH:Nat->List (Nat × Nat)->Bool) (xs:List (Nat × Nat)) (s0:Nat):Bool:=
 BH s0 xs||!(Nat.beq s0 0||BO c (Nat.sub s0 1) xs)
def Cb (n cap:Nat) (f:BFn n) (rp:Nat) (c:Cfg) (AJ:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (BH:Nat->List (Nat × Nat)->Bool):Bool:=
 let rows:=aR n rp c
 let xs_b:=List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)
 Nat.ble cap 11&&w3 n f rp c&&w8 n f&&q77 n f&&
 ((List.finRange n).all fun i=>Nat.ble (AJ i) 3)&&
 (xs==AQ rows xs_b)&&(xstt==Ac n xs_b)&&
 ((List.range (cap+1)).all fun s0=>Nat.blt (Nat.add s0 1) n||q147 c BH xs s0)
lemma Du {n cap:Nat} (f:BFn n) (rp:Nat) (c:Cfg) (AJ:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (NN PT:Nat->Nat) (BH:Nat->List (Nat × Nat)->Bool)
  (Dy:Cb n cap f rp c AJ xs xstt BH=true)
  (hFind:w2 f (aR n rp c) NN
   (EU cap (List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)) PT) BH)
  (hBar:∀s≤cap,∀i<NN s,bar c BH (Rgen c.all1v cap xs PT) s i=true)
  (GK:∀v:Fin n,AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-2<=s')) :
  ∀t:Nat,HasCircuitSize n f t->cap+1<=t:=by
 unfold Cb at Dy
 simp only [bAT,Nat.ble_eq,beq_iff_eq] at Dy
 rcases Dy with ⟨⟨⟨⟨⟨⟨⟨LR,KS⟩,Lq⟩,KY⟩,JV⟩,hxs⟩,Fs⟩,Ku⟩
 have hc:=jn n f rp c KS
 have hnc:=ju n f Lq
 have Ay:=q44 n f KY
 set xs_b:List (BFn n × Nat):=List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)
 have GY:AP xs_b:=fun p hp=>by
  rw [List.mem_ofFn] at hp;obtain ⟨i,rfl⟩:=hp
  exact Eq.mp Nat.ble_eq (List.all_eq_true.1 JV i (List.mem_finRange i))
 have Fq:=zl n rp c.shTT
 have hR:∀s j,Rgen c.all1v cap xs PT s j=eW rp c (EU cap xs_b PT s j):=fun s j=>by
  rw [hxs,hc.all1v_eq,←Fq,q102]
 have KJ:=q179 hc cap LR NN (EU cap xs_b PT) (Rgen c.all1v cap xs PT) hR
  (fun s j=>q59 cap GY PT s j) BH hFind hBar
 intro t hcirc;by_contra hlt;have hle:t<=cap:=by omega
 obtain ⟨s0,hs0,htr⟩:=q88 f cap AJ hnc Ay GK t hle hcirc
 have Jx:=List.all_eq_true.1 Ku s0 (List.mem_range.2 (by omega))
 simp only [bOT] at Jx
 rcases Jx with Gr | KT
 ·
  have hlt_n:s0+1<n:=by simpa [Nat.blt_eq,v8] using Gr
  have htr_len:n<=s0+1:=by simpa using htr.len_le
  omega
 ·
  unfold q147 at KT;simp only [bOT] at KT
  rcases KT with IG | hkill
  ·
   rw [hxs] at IG;obtain ⟨j,hj,π,Ew,Cs,CS⟩:=hFind s0 xs_b IG
   exact KJ s0 hs0 j hj (AN.perm CS (wp π Ew Cs htr))
  ·
   simp only [bNT,Bool.or_eq_false_iff,zh] at hkill
   obtain ⟨Kw,GD⟩:=hkill
   cases s0 with
   | zero=>exact Kw rfl
   | succ s' =>
    rw [hxs] at GD;have Kf:=wj hc (by omega:s'<=10) GY htr
    change BO c s' (eW rp c xs_b)=false at GD
    rw [Kf] at GD;cases GD
lemma CC {n Bi cap:Nat} (Cl:Bi=2^2^n-1)
  (xs_b:List (BFn n × Nat)) (xstt:List (Nat × Nat)) (hxs:xstt=Ac n xs_b)
  (PT:Nat->Nat) (s j:Nat) :
  Rgen Bi cap xstt PT s j=Ac n (EU cap xs_b PT s j):=by
 rw [Cl,hxs];exact q150 cap xs_b PT s j
lemma CZ {P:Nat->Nat->Bool} {cap:Nat} {NN:Nat->Nat}
  (h:(List.range (cap+1)).all (fun s=>span (P s) (NN s) 0)=true) :
  ∀s≤cap,∀i<NN s,P s i=true:=fun s hs i hi=>
 BP (P s) (NN s) 0 (List.all_eq_true.1 h s (List.mem_range.2 (by omega))) i (nZL _) (by omega)
lemma Ee {P:Nat->Bool} {a b d:Nat}
  (h1:span P a 0=true) (h2:span P b a=true) (h3:span P (d-(a+b)) (a+b)=true) :
  ∀i<d,P i=true:=fun i hi=>by
 by_cases h1i:i<a
 . exact BP P a 0 h1 i (nZL _) (by omega)
 ·
  by_cases h2i:i<a+b
  . exact BP P b a h2 i (by omega) (by omega)
  . exact BP P (d-(a+b)) (a+b) h3 i (by omega) (by omega)
lemma DQ {n:Nat} (f g:BFn n) (h:Nat.beq (BB n f) (BB n g)=true):f=g:=
 yc (Eq.mp Nat.beq_eq h)
lemma Ed {n cap Bi:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (AJ:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (g0:List (Nat × Nat × Nat × Nat)) (g0p:List (Nat × Nat))
  (NN FL HT PT:Nat->Nat)
  (Cl:Bi=2^2^n-1)
  (Fs:xstt=Ac n (List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)))
  (hg0:BG n f [g0] [g0p]=true)
  (Dy:Cb n cap f rp c AJ xs xstt
   (Cp c.shTT salt g0 (Rgen Bi cap xstt PT) NN FL HT)=true)
  (hBar:∀s≤cap,∀i<NN s,bar c (Cp c.shTT salt g0 (Rgen Bi cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
  (GK:∀v:Fin n,AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-2<=s')) :
  ∀t:Nat,HasCircuitSize n f t->cap+1<=t:=
 Du f rp c AJ xs xstt NN PT _ Dy
  (q86 f rp c.shTT salt g0 (ye n f [g0] [g0p] hg0 g0 (by simp))
   NN FL HT _ _ (CC Cl _ xstt Fs PT)) hBar GK
lemma FR {n cap Bi:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (AJ:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (gsw path:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
  (NN FL HT PT:Nat->Nat)
  (Cl:Bi=2^2^n-1)
  (Fs:xstt=Ac n (List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)))
  (Gq:BG n f gsw gsp=true)
  (AY:path.all (fun g=>gsw.contains g)=true)
  (Dy:Cb n cap f rp c AJ xs xstt
   (Bz c.shTT salt path (Rgen Bi cap xstt PT) NN FL HT)=true)
  (hBar:∀s≤cap,∀i<NN s,bar c (Bz c.shTT salt path (Rgen Bi cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
  (GK:∀v:Fin n,AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-2<=s')) :
  ∀t:Nat,HasCircuitSize n f t->cap+1<=t:=by
 have hg:=ye n f gsw gsp Gq
 have hp:∀g∈path,vh f g:=fun g hgp=>
  hg g (List.contains_iff_mem.1 (List.all_eq_true.1 AY g hgp))
 exact Du f rp c AJ xs xstt NN PT _ Dy
  (q37 f rp c.shTT salt path hp NN FL HT _ _ (CC Cl _ xstt Fs PT)) hBar GK
lemma Fh {n cap Bi:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (AJ:Fin n->Nat)
  (xs xstt:List (Nat × Nat)) (gsw:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
  (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat)))
  (NN FL HT PT:Nat->Nat)
  (Cl:Bi=2^2^n-1)
  (Fs:xstt=Ac n (List.ofFn fun i:Fin n=>((fun x:Fin n->Bool=>x i),AJ i)))
  (Gq:BG n f gsw gsp=true)
  (KR:Eo n f aut autp=true)
  (KX:∀i≥autp.length,aut i=[])
  (Dy:Cb n cap f rp c AJ xs xstt
   (CO c.shTT salt gsw aut (Rgen Bi cap xstt PT) NN FL HT PT)=true)
  (hBar:∀s≤cap,∀i<NN s,bar c (CO c.shTT salt gsw aut (Rgen Bi cap xstt PT) NN FL HT PT) (Rgen c.all1v cap xs PT) s i=true)
  (GK:∀v:Fin n,AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize n (fun x=>f (Function.update x v false)) s'->cap-2<=s')) :
  ∀t:Nat,HasCircuitSize n f t->cap+1<=t:=
 Du f rp c AJ xs xstt NN PT _ Dy
  (q55 f rp c.shTT salt gsw (ye n f gsw gsp Gq)
   aut (q58 n f aut autp KR KX) NN FL HT PT _ _ (CC Cl _ xstt Fs PT)) hBar GK
structure BQ where
 k:Nat
 E:List (Fin k × Fin k)
 lb:Nat
def Bf (bs:List BQ):Prop:=
 ∀b∈bs,∀s:Nat,HasCircuitSize b.k (gfn [] b.E) s->b.lb<=s
def q61 {n:Nat}:List (Fin n)->Bool
 | []=>true
 | a::t=> !t.contains a&&q61 t
lemma q83 {n:Nat} (l:List (Fin n)) (h:q61 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a t ih=>
  simp only [q61,bAT,bNT] at h
  exact List.nodup_cons.2 ⟨by simpa [List.contains_eq_mem] using h.1,ih h.2⟩
inductive GTree (n:Nat) where
 | emp
 | base (idx:Nat) (π:List Nat)
 | f0 (p:Fin n) (t:GTree n)
 | f1 (p:Fin n) (t:GTree n)
 | b2 (p:Fin n) (t0 t1:GTree n)
def At (bs:List BQ) (n:Nat)
  (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat):GTree (n+1)->Bool
 | GTree.emp=>E.isEmpty&&q61 A&&Nat.ble req (A.length-1)
 | GTree.base idx π=>
  match bs[idx]? with
  | none=>false
  | some b=>
   if h : 0<b.k then
    A.isEmpty&&Nat.ble req b.lb&&
    EI E b.E (fun i=>⟨π.getD i.1 0%b.k,Nat.mod_lt _ h⟩)
   else false
 | GTree.f0 p t=>
  let A':=EV A p;let E':=CA E p
  By A E p&&(!A'.isEmpty||!E'.isEmpty)&&At bs n A' E' (req-1) t
 | GTree.f1 p t=>
  let A':=Ce A E p;let E':=EW A E p
  By A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2)&&
   (!A'.isEmpty||!E'.isEmpty)&&At bs n A' E' (req-1) t
 | GTree.b2 p t0 t1=>
  let A0:=EV A p;let E0:=CA E p
  let A1:=Ce A E p;let E1:=EW A E p
  By A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2)&&
   (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty)&&
   At bs n A0 E0 (req-2) t0&&At bs n A1 E1 (req-2) t1
lemma Cn (bs:List BQ) (hbs:Bf bs) {n:Nat}
  (t:GTree (n+1)) (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat)
  (h:At bs n A E req t=true) :
  ∀s:Nat,HasCircuitSize (n+1) (gfn A E) s->req<=s:=by
 induction t generalizing A E req with
 | emp=>
  simp only [At,bAT,List.isEmpty_iff] at h
  rcases h with ⟨⟨rfl,hnd⟩,hle⟩
  intro s hs;have h1:=q176 A (q83 A hnd) s hs
  have h2:req<=A.length-1:=Eq.mp Nat.ble_eq hle;omega
 | base idx π=>
  unfold At at h
  cases hb:bs[idx]? with
  | none=>rw [hb] at h;cases h
  | some b=>
   rw [hb] at h;dsimp only at h
   split at h
   ·
    rename_i hk
    simp only [bAT,List.isEmpty_iff] at h
    rcases h with ⟨⟨rfl,hle⟩,Hs⟩
    have LQ:b∈bs:=List.mem_of_getElem? hb
    intro s hs
    have h1:=q191 E b.E (fun i=>⟨π.getD i.1 0%b.k,Nat.mod_lt _ hk⟩) Hs (hbs b LQ) s hs
    have h2:req<=b.lb:=Eq.mp Nat.ble_eq hle;omega
   . cases h
 | f0 p t ih=>
  simp only [At,bAT] at h
  rcases h with ⟨⟨Ay,hnc⟩,AY⟩
  intro s hs;have h1:=q190 A E p (EV A p) (CA E p) (req-1) Ay rfl rfl hnc (ih _ _ _ AY) s hs;omega
 | f1 p t ih=>
  simp only [At,bAT] at h
  rcases h with ⟨⟨⟨⟨Ay,hpA⟩,CG⟩,hnc⟩,AY⟩
  intro s hs;have h1:=q189 A E p (Ce A E p) (EW A E p) (req-1) Ay hpA CG rfl rfl hnc (ih _ _ _ AY) s hs;omega
 | b2 p t0 t1 ih0 ih1=>
  simp only [At,bAT] at h
  rcases h with ⟨⟨⟨⟨⟨⟨Ay,hpA⟩,CG⟩,FA⟩,Ko⟩,FE⟩,hsub1⟩
  intro s hs
  have h1:=q155 A E p (EV A p) (CA E p) (Ce A E p) (EW A E p) (req-2)
   Ay hpA CG rfl rfl rfl rfl FA Ko (ih0 _ _ _ FE) (ih1 _ _ _ hsub1) s hs;omega
def Hj (bs:List BQ) (n cap:Nat) (E:List (Fin (n+1) × Fin (n+1)))
  (AJ:Fin (n+1)->Nat) (trees:List (GTree (n+1))):Bool:=
 (List.finRange (n+1)).all fun v=>
  let tg:=AJ v
  let E0:=CA E v
  let tr:=trees.getD v.1 GTree.emp
  Nat.beq tg 0||
  (Nat.beq tg 1&&!E0.isEmpty&&At bs n [] E0 (cap-1) tr)||
  (Nat.beq tg 3&&!E0.isEmpty&&At bs n [] E0 (cap-2) tr)
lemma DO (bs:List BQ) (hbs:Bf bs) {n cap:Nat}
  (f:BFn (n+1)) (E:List (Fin (n+1) × Fin (n+1))) (AJ:Fin (n+1)->Nat)
  (trees:List (GTree (n+1)))
  (hf:Nat.beq (BB (n+1) f) (BB (n+1) (gfn [] E))=true)
  (h:Hj bs n cap E AJ trees=true) :
  ∀v:Fin (n+1),AJ v=0\/
   (AJ v=1/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize (n+1) (fun x=>f (Function.update x v false)) s'->cap-1<=s')\/
   (AJ v=3/\(∃x y,f (Function.update x v false)≠f (Function.update y v false))/\
    ∀s',HasCircuitSize (n+1) (fun x=>f (Function.update x v false)) s'->cap-2<=s'):=by
 have JN:f=gfn [] E:=DQ _ _ hf
 intro v
 have hv:=List.all_eq_true.1 h v (List.mem_finRange v)
 simp only [bOT,bAT] at hv
 rcases hv with (h0 | ⟨⟨h1,hnc⟩,htr⟩) | ⟨⟨h3,hnc⟩,htr⟩
 . exact Or.inl (Eq.mp Nat.beq_eq h0)
 ·
  refine Or.inr (Or.inl ⟨Eq.mp Nat.beq_eq h1,?_,?_⟩)
  ·
   have Cz:(fun x=>f (Function.update x v false))=gfn [] (CA E v):=by
    rw [JN];exact zo [] E v
   obtain ⟨x,y,hxy⟩:=q99 [] (CA E v) (by simp [hnc])
   exact ⟨x,y,by simpa [congrFun Cz] using hxy⟩
  ·
   intro s' hs'
   have Cz:(fun x=>f (Function.update x v false))=gfn [] (CA E v):=by
    rw [JN];exact zo [] E v
   rw [Cz] at hs';exact Cn bs hbs _ [] (CA E v) (cap-1) htr s' hs'
 ·
  refine Or.inr (Or.inr ⟨Eq.mp Nat.beq_eq h3,?_,?_⟩)
  ·
   have Cz:(fun x=>f (Function.update x v false))=gfn [] (CA E v):=by
    rw [JN];exact zo [] E v
   obtain ⟨x,y,hxy⟩:=q99 [] (CA E v) (by simp [hnc])
   exact ⟨x,y,by simpa [congrFun Cz] using hxy⟩
  ·
   intro s' hs'
   have Cz:(fun x=>f (Function.update x v false))=gfn [] (CA E v):=by
    rw [JN];exact zo [] E v
   rw [Cz] at hs';exact Cn bs hbs _ [] (CA E v) (cap-2) htr s' hs'
lemma CM (b:BQ) (bs:List BQ)
  (hb:∀s:Nat,HasCircuitSize b.k (gfn [] b.E) s->b.lb<=s)
  (hbs:Bf bs):Bf (b::bs):=fun x hx=>by
 rcases List.mem_cons.1 hx with rfl | hx2;exact hb;exact hbs x hx2
lemma En {k lb:Nat} (f:BFn k) (E:List (Fin k × Fin k))
  (hf:Nat.beq (BB k f) (BB k (gfn [] E))=true)
  (h:∀s:Nat,HasCircuitSize k f s->lb<=s) :
  ∀s:Nat,HasCircuitSize k (gfn [] E) s->lb<=s:=by
 rw [←DQ _ _ hf];exact h
def a1t3:=0xff
def a1t6:=0xffffffffffffffff
def a1t7:=0xffffffffffffffffffffffffffffffff
def tv0:=0xaaaaaaaaaaaaaaaa
def tv1:=0xcccccccccccccccc
def tv2:=0xf0f0f0f0f0f0f0f0
def tv3:=0xff00ff00ff00ff00
def tv4:=0xffff0000ffff0000
def tv5:=0xffffffff00000000
def tv6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def tv7:=0xcccccccccccccccccccccccccccccccc
def tv8:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def tv9:=0xff00ff00ff00ff00ff00ff00ff00ff00
def tv10:=0xffff0000ffff0000ffff0000ffff0000
def tv11:=0xffffffff00000000ffffffff00000000
def tv12:=0xffffffffffffffff0000000000000000
def sw0:Nat×Nat×Nat×Nat:=(2,0x30,0xc,0xc3)
def sw1:Nat×Nat×Nat×Nat:=(1,0x44,0x22,0x99)
def sw9:Nat×Nat×Nat×Nat:=(16,0xffff00000000,0xffff0000,0xffff00000000ffff)
def sw10:Nat×Nat×Nat×Nat:=(2,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xc3c3c3c3c3c3c3c3)
def sw11:Nat×Nat×Nat×Nat:=(8,0xff000000ff0000,0xff000000ff00,0xff0000ffff0000ff)
def sw12:Nat×Nat×Nat×Nat:=(1,0x4444444444444444,0x2222222222222222,0x9999999999999999)
def sw13:Nat×Nat×Nat×Nat:=(28,0xf0f0f0f00000000,0xf0f0f0f0,0xf0f0f0f00f0f0f0f)
def sw14:Nat×Nat×Nat×Nat:=(7,0x5500550055005500,0xaa00aa00aa00aa,0xaa55aa55aa55aa55)
def sw16:Nat×Nat×Nat×Nat:=(14,0x3333000033330000,0xcccc0000cccc,0xcccc3333cccc3333)
def sw17:Nat×Nat×Nat×Nat:=(12,0xf0f00000f0f0000,0xf0f00000f0f0,0xf0f00f0ff0f00f0f)
def sw21:Nat×Nat×Nat×Nat:=(30,0x3333333300000000,0xcccccccc,0xcccccccc33333333)
def sw34:Nat×Nat×Nat×Nat:=(7,0x55005500550055005500550055005500,0xaa00aa00aa00aa00aa00aa00aa00aa,0xaa55aa55aa55aa55aa55aa55aa55aa55)
def sw35:Nat×Nat×Nat×Nat:=(60,0xf0f0f0f0f0f0f0f0000000000000000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f)
def sw36:Nat×Nat×Nat×Nat:=(30,0x33333333000000003333333300000000,0xcccccccc00000000cccccccc,0xcccccccc33333333cccccccc33333333)
def mk0:=0x9e3779b97f4a7c15f39cc0605cedc835
def mk1:=0x3fffffffff
def mk2:=0x1ff
def mk3:=0x3f
def mk4:=0x1
def mk5:=0x1d
def mk6:=0x20
def mk7:=0x2
def mk8:=0xffffffffffffffffffffffffffffffffffffffffff
def mk9:=0x3ffffffffffff
def mk10:=0x3fffffff
def mk11:=0x1041041
def mk12:=0x1d75d75d
def mk13:=0x20820820
def mk15:=0xfffffffffffffffffffffffffffffffffffffffffffff
def mk16:=0xfffffffff
def mk17:=0x41041041
def mk18:=0x75d75d75d
def mk19:=0x820820820
def mk20:=0x41
def mk21:=0x82
def mk22:=0x75d
def mk23:=0x820
def mk25:=0xffffffffffffffffff
def mk27:=0x1041041041041
def mk28:=0x1d75d75d75d75d
def mk29:=0x20820820820820
def mk33:=0x3fffffffffffffffffffffffff
def mk34:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk35:=0xffffffffffffffffffffff
def mk36:=0x1041
def mk37:=0x2082
def mk38:=0x1d75d
def mk39:=0x20820
def mk40:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk41:=0x41041041041041041
def mk42:=0x75d75d75d75d75d75d
def mk43:=0x820820820820820820
def mk48:=0x1041041041041041041041041
def mk49:=0x1d75d75d75d75d75d75d75d75d
def mk50:=0x20820820820820820820820820
def mk106:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk107:=0x1ffffffffffffffffffffffffffffffffffffff
def mk108:=0x2082082082082
def E0:List (Fin 3×Fin 3):=[(0,1),(0,2),(1,2)]
abbrev f0:=gfn [] E0
def r0:=0x101081828304042060a0c1850c18286061418404041010804202
def x0:=[(0x2a934f2e54,0),(0x332596daa1,0),(0x3c0e39f50a,0)]
def xt0:=[(0xaa,0),(0xcc,0),(0xf0,0)]
def c0:Cfg:=⟨9,18,24,30,mk1,0x3a071ffe00,mk2,mk3,mk4,mk5,mk6,mk4,mk7,mk5,mk6⟩
def N0:Nat->Nat
 | 3=>1
 | _=>0
def L0:Nat->Nat
 | 3=>0
 | _=>0
def H0:Nat->Nat
 | 3=>0x790df1
 | _=>0
def P0:Nat->Nat
 | 3=>0x0
 | _=>0
def JI:=[sw0]
def KF:=[sw1]
def gs0:=[JI,KF]
def pa0:=[JI,KF,JI,KF,JI]
lemma LE:(List.range 4).all (fun s=>span ((bar c0 (Bz c0.shTT mk0 pa0 (Rgen a1t3 3 xt0 P0) N0 L0 H0) (Rgen c0.all1v 3 x0 P0)) s) (N0 s) 0)=true:=by decide+kernel
lemma lb0:∀t,HasCircuitSize 3 f0 t->4<=t:=FR f0 r0 mk0 c0 (fun _=>0) x0 xt0 gs0 pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide+kernel) (by decide+kernel) (by decide) (by decide+kernel) (CZ LE) (fun _=>Or.inl rfl)
def E1:List (Fin 5×Fin 5):=[(0,1),(0,4),(1,2),(2,3),(3,4)]
abbrev f1:=gfn [] E1
def r1:=0x404a162a0c8080a446180404a110c0c404246030c20045180644282123018622606060644c0c0c0c8981818191303030322606060668c982a44e1a30346161c346062c2c3860654991160ca142850a122448912142850a142448912242850a1428a1220281284880508485091008a090a100942440502
def c1:Cfg:=⟨50,100,130,136,mk8,0xffeaf8c81c71c71c7ffffffffffffc000000000000,mk9,mk10,mk11,mk12,mk13,mk4,mk7,mk5,mk6⟩
def E2:List (Fin 5×Fin 5):=[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
abbrev f2:=gfn [] E2
def r2:=0x8041060614808024449818045060614201244430520200911260202021418624045180644501246088930188890a0cc06222428330188890a0cc0622242833018e1a3044e1a3024b0e0c14b0e0c0ca9322345890a0ca142850a142448912244860c183060c142850a14280811828401284880124281012830201284880c1420202
def c2:Cfg:=⟨50,100,136,148,mk15,0xffeaeae81c71c71c71c7ffffffffffffc000000000000,mk9,mk16,mk17,mk18,mk19,mk20,mk21,mk22,mk23⟩
def r3:=0xa0170f148504042060a0c88470904854209c12120c60270909064405c12120c50470909060804106061410108182832805c241214202021418648483090a0d2120c2428348483090a0d2120c2428378d162474c8d1272a4c8978d5a2e58992a42a3830574cd9233c68b13243830372ad4a33a64a8d162428370e1c3870e18b162c58b154a952a54a8e1c3870e1c38506045488502628488170c582a50890a0222810170c58213860a11203020170a94223860a0c1420202
def r4:=0x40460e1a0d00824c0528040460a0a0c80442c029410090a80628301245018560a0a0a0a0d828282828360a0a0a0a0d828282828360a0a0a0a0dcb864c582c52a1b3464c581c2c5172c54a541a1c2929d3858a941a1519b344c70b140d3a5464c6870a0d3264c9932642850a14284c993264c992448912244860c183060c326091120304884c9112140303044c9112140483024264c1222404814264c1118244014c911121818202
def r5:=0x20202141862021030506091108182832208a060a0c901281828314246060a0c80840c141860a0c060a0d828301828360a0c060a0d828301828360a0c060a0d828301828360a0c060a0d828301828360a0c060a0da3262c162a52a1a3262c0e1a326162a52a0e1a32613252c5470d0c153232c4c70b0c0d2a32a4c68b0a0d2244891224448912244890a142850a12850a14285091224489122244891224460c183060c142850a142848912244892848890182848848890a0182848848890a02848890448491114241014884a1118242014888a121828202
def E6:List (Fin 6×Fin 6):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]
abbrev f6:=gfn [] E6
def r6:=0x804106061500822c4ca820090b1464820202141861804506061501014a093040208b012a1121481828360a090612141b050483090a0d828241848506c14120c2428360a090612141b050483090a0de3868c582c54a1a3262c0d1258a94a832253252a383054c8cf1a2c4c90e0c0d2a33a64a8d162428348912244891222448912244890a142850a14270e1c3870e1c2244891224488a142850a1428e18284480c1421222428050248890a0220512122281014884e18284480c08052223860a0c1420202
def x6:=[(0xaaaaaaaaaaaaaaaa4ce38e4c02930e1c3870e1c4082d9447ff0003f80fe004082d944400,0),(0xcccccccccccccccc3804d338a0253264c993264093426ffd0901fc00001fc09342600109,0),(0xf0f0f0f0f0f0f0f094002594000e142850a142a92083fa9ab2fe0007f0002920800a9ab2,0),(0xff00ff00ff00ff00013000a0c4c0489122448931c2fc4310dc000007f01ff1c2004310dc,0),(0xffff0000ffff000000e940013300a142850a143e3f0883e0e0000007ffe03e000883e0e0,0),(0xffffffff00000000025380025978c183060c183ffcf30c0300fffff80000003cf30c0300,0)]
def xt6:=[(tv0,0),(tv1,0),(tv2,0),(tv3,0),(tv4,0),(tv5,0)]
def c6:Cfg:=⟨88,176,206,224,mk34,0xffffffe8eeeceae81c71c71c71c7ffffffffffffffffffffff0000000000000000000000,mk35,mk10,mk11,mk12,mk13,mk36,mk37,mk38,mk39⟩
def N6:Nat->Nat
 | 6=>1
 | 7=>14
 | 8=>1
 | _=>0
def L6:Nat->Nat
 | 6=>0
 | 7=>4
 | 8=>0
 | _=>0
def H6:Nat->Nat
 | 6=>0x3a0f39
 | 7=>0xfebd69fa694af58505f36e68e0d75cb6bc27974b798d306b4aeee2418be33aef8a3a85243a0f39001f92
 | 8=>0x3a0f39
 | _=>0
def P6:Nat->Nat
 | 6=>0x0
 | 7=>0x5000000040000000280000000700000030000000900000006c000000740000007000000005000000010000000b0000000000000024
 | 8=>0x0
 | _=>0
def g6:=[sw11,sw12]
lemma LF:(List.range 9).all (fun s=>span ((bar c6 (Cp c6.shTT mk0 g6 (Rgen a1t6 8 xt6 P6) N6 L6 H6) (Rgen c6.all1v 8 x6 P6)) s) (N6 s) 0)=true:=by decide+kernel
lemma lb6:∀t,HasCircuitSize 6 f6 t->9<=t:=Ed f6 r6 mk0 c6 (fun _=>0) x6 xt6 g6 [(3,4),(0,1)] N6 L6 H6 P6 rfl (by decide+kernel) (by decide+kernel) (by decide+kernel) (CZ LF) (fun _=>Or.inl rfl)
def LH : List BQ:=[⟨3,E0,4⟩]
lemma hT1 : Bf LH:=CM _ _ lb0 (fun _ h=>by cases h)
def E7:List (Fin 6×Fin 6):=[(0,1),(0,2),(0,3),(1,2),(3,4),(3,5),(4,5)]
def f7:BFn 6:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 3&&x 4)||(x 3&&x 5)||(x 4&&x 5)
def r7:=0x10108182830808085061890a44c951a2208a060a0d201441818514046060a0c60114181852228918062490128182832421130506100820c0c280808085061908a44a01892804906061501010a0c3060a0c0612141b050603090a0d828301848506c14180c2428360a0c0612141b050603090a0d828301848506c14180c2428368c98b058a943464c581c346162a52a0e1a32604a64a58a8e0c153232c4c706069519526345890a0d22448912244889122448912242850a142850942850a142850912244891224448912244891183060c183060a142850a1428a12224060a1091121403050848890a02848890028909222281014884a1118100a4445090c1420202
def x7:=[(0x2aaaaaaaaaaaaaaa933808d34d38d30003a34c00e1c3870e1c38720408aa54ffc000fe0007f000081022a95200,0),(0x3333333333333333254ff54e94e6a5a004da380122448912244894489115bfaa407f0003f8001fd122445600a9,3),(0x3c3c3c3c3c3c3c3c0e9403a53a500e000940940142850a142850a891221feb54bf8001fc000fe022448800ad52,3),(0x3fc03fc03fc03fc000013000a285404d301500e68d1a3468d1a340e1ffe1020700000000000fffc3870004081c,0),(0x3fffc0003fffc00000025a00000b2894e000a13a142850a142850f1fc3c60c18000001fffff0003c000f183060,3),(0x3fffffffc00000000000e0280000003a502c025c183060c183060ffe3c1830603ffffe000000000078f060c180,3)]
def xt7:=[(tv0,0),(tv1,3),(tv2,3),(tv3,0),(tv4,3),(tv5,3)]
def c7:Cfg:=⟨102,204,276,294,mk40,0x3ffffffa3ffa3aba071c71c71c71c71c71c71c7fffffffffffffffffffffffffc0000000000000000000000000,mk33,mk25,mk41,mk42,mk43,mk36,mk37,mk38,mk39⟩
def N7:Nat->Nat
 | 5=>2
 | 6=>8
 | 7=>29
 | 8=>10
 | 9=>1
 | _=>0
def L7:Nat->Nat
 | 5=>1
 | 6=>3
 | 7=>5
 | 8=>4
 | 9=>0
 | _=>0
def H7:Nat->Nat
 | 5=>0xdb6fbcb59fba
 | 6=>0xff4208b8920aa522bf75dad66127d83e4ab5329e30073865
 | 7=>0xf6a0f1cdee20cc92b8cb3eaabe18aeb8920aabab409e48b08bb10987d58b7fd1897e822678ec1b73bbc36127d854ce3551601750a3d94acccc477f9a42f4983e088739321e2aff512322a72181e91a87070e618f0260cc
 | 8=>0xf6a0f1be18ae9f3eed73bbc36127d842f49840121b2181e91a870713d354
 | 9=>0x6127d8
 | _=>0
def P7:Nat->Nat
 | 5=>0x1c3d01000839
 | 6=>0x1801c4a01000c3900002c3d0080542d000000000000043d0080489900805441
 | 7=>0x145c00800c7a000000720080105601001403010008390000107200801042000010520180104a00801876008018a20100083b008014540000000000801c720000243e000008010200184a01001001000014240180103d0000003e0000083a010024a20000144000801401010010620080189a
 | 8=>0x5c01000003008000020080005400000000000000240000003c000000400080000100000034
 | 9=>0x0
 | _=>0
def tg7:Fin 6->Nat | 0=>0 | 1=>3 | 2=>3 | 3=>0 | 4=>3 | 5=>3
def gs7:=[[sw9],[sw10],[sw13,sw16,sw14]]
def au7:Nat->List (Nat×Nat×Nat×Nat)
 | 0=>[]
 | 1=>[sw13,sw16,sw14]
 | 2=>[sw17,sw21,sw14]
 | 3=>[sw10]
 | 4=>[sw9]
 | _=>[]
def ap7:List (List (Nat×Nat)):=[[],[(2,5),(1,4),(0,3)],[(2,4),(1,5),(0,3)],[(1,2)],[(4,5)]]
lemma LG:(List.range 10).all (fun s=>span ((bar c7 (CO c7.shTT mk0 gs7 au7 (Rgen a1t6 9 xt7 P7) N7 L7 H7 P7) (Rgen c7.all1v 9 x7 P7)) s) (N7 s) 0)=true:=by decide+kernel
lemma lb7:∀t,HasCircuitSize 6 f7 t->10<=t:=Fh f7 r7 mk0 c7 tg7 x7 xt7 gs7 [[(4,5)],[(1,2)],[(2,5),(1,4),(0,3)]] au7 ap7 N7 L7 H7 P7 rfl (by decide+kernel) (by decide+kernel) (by decide+kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 5<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide+kernel) (CZ LG) (DO LH hT1 f7 E7 tg7 [.emp,.b2 2 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.b2 1 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.emp,.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2])),.b2 4 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))] (by decide+kernel) (by decide))
def LI : List BQ:=[⟨6,E7,10⟩,⟨6,E6,9⟩]
lemma hT2 : Bf LI:=CM _ _ (En f7 E7 (by decide+kernel) lb7) (CM _ _ lb6 (fun _ h=>by cases h))
def E20:List (Fin 7×Fin 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(3,6),(4,5),(5,6)]
def f20:BFn 7:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 3&&x 6)||(x 4&&x 5)||(x 5&&x 6)
def r20:=0x202225418648890a546982020214186100522c4a2480242c519220092344c4a008418144848851264695010858a93088061060615121481828342212280a26008418144808088920a18202021418685062060a0e08843804c82222a480a26242821418618045090c16208498144822090b006492214418185404052824c110a858a52a28092300c4b03090a090612141e061214120c24283c0c24282418485078184850483090a0f03090a090612141e061214120c24283c0c24282418485078184850483090a0f262c382e58992a474e3c3262c381e3868c582c54a293464c581a2572cd8992a4c858a94a83226ac68a992951c182d6a74a3434c8cf1a2c4c90e0c0eac5869519d325468b12141d4a952a54a952a54a3468d1a3468d1a30a142850a1428509224489122448912224489122448912242850a142850a14270e1c3870e1c387050a142850a1428524448501c3030508a946844850601c3050890182844248890a0140aa51a112141809112140440d185051212228101a946844829109c305089018100d489092223860a0c1420202
def x20:=[(0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8e38e4ce0004c04d38c028e4ea8ce540a93000000e070381c0e070381c8088404222eb29447ffe00ff8000000ff8000040442021117594a22000,0),(0x33333333333333333333333333333333134d30134c038e3a50005539400132804ce2bf4c32190c86432190c86504100a984414dfffca1200007fc01ff00003fe8208054c220a60000509,0),(0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2596538038094094e2808e53802a58e8025000a8140a05028140a0502a29229104883ff2a9b565ff00003fe00007fc011491488244000954dab2,3),(0x3fc03fc03fc03fc03fc03fc03fc03fc000000940013000000553000013540b1300031300c86432190c864321903e031c17ffc0803101b800000000000007fffe1f018e080000401880dc,0),(0x3fffc0003fffc0003fffc0003fffc0000c000025940013000000300000a000009404c09520904824120904824031c3e3ff00a11c3e21c1ffff8000000007fc0018e1f00380508e1f10e0,1),(0x3fffffffc00000003fffffffc000000000fc038e38efe5038b0e00000c00000e3389653341a0d068341a0d0683c1fffde00f0600c006000000003ffffff80001e00000f0078300600300,0),(0x3fffffffffffffffc0000000000000000000000002500ea00025000e2533802500000e028140a05028140a0503fffc0207f0381f003801ffffffc0000000000000fe0103f81c0f801c00,3)]
def xt20:=[(tv6,0),(tv7,0),(tv8,3),(tv9,0),(tv10,1),(tv11,0),(tv12,3)]
def c20:Cfg:=⟨153,306,408,462,mk106,0x3ffffffffffb3ffa3ffffffa3bbb3aba071c71c71c71c71c71c71c71c71c71c71c71c71ffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000,mk107,mk33,mk48,mk49,mk50,mk27,mk108,mk28,mk29⟩
def N20:Nat->Nat
 | 6=>1
 | 7=>51
 | 8=>557
 | 9=>410
 | 10=>19
 | 11=>1
 | _=>0
def L20:Nat->Nat
 | 6=>0
 | 7=>6
 | 8=>10
 | 9=>9
 | 10=>5
 | 11=>0
 | _=>0
def H20:Nat->Nat
 | 6=>0xa42216
 | 7=>0xf516ddf3d698f3b005ef2d88ef296dec3ef7e16af5dac726d875c4cfaf00cbee06ca61babe5151bba5feb88817b15ee4b07008b008d0a860e9a1a97d9f95879b582c800dd478105a72a6956d10426ab7766655f663c4b9604d3a60096c55fd9f5544855101a64b7aac411bdc38e87e32dd1431e16028d5d72515fa21f0eb1e016f1ab779168c3610bf0810a6890b76a30a4dfd08ccdf07c914
 | 8=>0xff685cff5216ff0ad8fe2f92fdb975fc3e2cfbb49ffb9938fb937cfa5699fa2f5ff9f2a7f9b957f9a091f94e2af8b624f842bcf83bccf724cbf6262ef5938cf52b62f5275af516ddf4c749f46d38f441e4f3e634f334b2f32c8af2c99df29fe5f29ceaf1b87df185e9f180e0f1640bf15542f0fea8f00069ef296def07adef0623ee81c9ee2129ee0febed95d0ed331ded0541ed01e4eccbcaea706be7f1c1e7a100e78497e74fc3e6953fe68025e4ca19e4c4f3e47cc3e4734ee3c687e38b28e2d928e1ee0be1df9ee17396e04f8adfb725df95daddec46dde6dedd364bdc85c9dbfe57dabde3d9b5f8d98160d9180ed90713d8e425d7ff38d794c6d77473d77233d75052d73b4fd59ce5d5795fd54188d52279d47a8bd446aad40458d3db94d3b9ebd3a916d396a6d2dffad1fcf6d1cdfad17648d164fcd139c3cffefacff265cfdbb1ce8aa1ce7a52ccd9b9cc502ccb7d46cb6aabcb66dacb0f9ccaf976cacb81ca54ecca3468ca2998ca1e98c9c1e7c955dbc94ac1c9164ec8e865c8c647c8b151c8a19ac80bdbc77833c74bbfc6fa90c5e5b9c5de98c5aa60c52214c4f355c4c196c42305c3d1dbc377d8c2e192c2d7f7c2b03cc1d951c1051ec0e5e8c0a75abebcb6be48f4be3bbabc8344bc0d67bbe807bb4706bb3bc2bb0b38bab9b6ba7fb8ba48abb9eab3b8ce66b85a99b7ab30b6ebe4b6e0c5b6d6ebb66270b65919b647aab63bddb6371cb5e572b5445fb510b1b4bed5b49842b49233b42eb8b42640b3be8fb35943b341dab304f9b150c3b0e950b05e5ab03167afb85eaf7b04af6086af573caf307aaecacfaea15cadc0c7ad8218ad2734ab6656aaacaeaa16bea97513a8d44ea8d348a8b59aa88036a668a4a64576a643ffa63f3ea55c51a44eada30978a2eb0fa2e154a2dd36a2008ba1f802a1ef869f849f9f29f19deaaa9d47be9d234b9cec8d9bf9249b85819b03ef9afee799a8559921f197388296c20c94b4b1947de693fe82939b0992fc6d92a5ab9299989232be90d61e90a3a8904d1f8fe90a8fe5e08fa9028f9d6f8f22948ee9918d8d598ced928ce5578cd87f8c40cd8b49f78a34e989d00e898348897fa989720c895bcf8787dc875c4d8665fb861ee585e15b8564ef84991f83a7c482d2b58281ff8224cb808650808003804ae8801a157f94d77ee5727eb1827e6c877cc3227c962c7c786c7c25d17bba547b54917a7b2c7a2b9f7a145c79b84578d2b378b64778a7a8788c94784e517827be77fcca77d99c778e5376018d75b15075732274fc9b74f3c174a8aa74757a74559474313d73b56f73725772a6957294a87288ed7278ce715c0f7102a270f10d70b6b06f8d6f6f2a1b6db44f6d17a56cd7686c94f46c32b26bddbe6a90e66a8faa6a23e76a007969fab369eec469ce666943f568f76868f39a68a7c968a1e567ccf066c3df6570e86485ac648505647f27640ef9640e7964015a63178d63015362fe0962495c6091f2608554604d3a5f23bb5ebf325e78525e38c85e31915de4045dd4f35db8b05d66005d50fb5c96445c40695b33ef5b255d5b085a5ac4f15a80d35a6cd059205058117a56cc11568be95670a755c3a35542b9553b24532f7951be16519a5a51828050d0ef50a09a505eba50496d5002704ffc104fac374ed9734de47e4dc0d24c951a4b01b84ac4784a5d2e49e27749e1ca4971aa48cbc6483d904811f1475340468e5746849e46242b45e9ba44e2f0442dab4422d4441ac34418754406444346e342c0b24265c5423fb34102bd4014fd3fe5ee3fab7b3e3d5f3e17223dfe443d72643c09943aab7f3a562a3a37cd39f202399cd438e85237231a36dd09369cc2366ab235f94535c4ea35872c35513f34de4a34827d348089342b7233fef03276de3225e431dcff2fdffe2fdbaf2f249f2ecba22cd8a22ccc202ca71b2ca31a2c27262ba30b2b3de52b2f652b145b2b027e2ad2112a8f88295a7b2947d7278a25273009271fad27191d26292325abc82536e925254e24cbef24980b2490f4245423243e652435b02414d022d91222b4d422adbe22998922892821e0b221df9c21357720e10820d2a21fcfe51fca2b1fafef1f58181e9fbe1e50781c9ad81c3e221bd16e1b64001aa7681a75361a472c19b1e419117118e64f18c2e017ce0817446c172c5e16d09616a483169f7d15bb5314ccfb142c1613fdd913e1e113d423134c8a12e9a91011100ec9ed0e20070deace0de10a0cea8c0bdfb70aefdb0a5a88094b7007def207b9290744f907386e06c33806aaf00699e10665f50616a30606a405af4c03f97203bcf00346ff03000e02253d0184e301259900f5b10038a8
 | 9=>0xff0ad8fdb133fcc89dfb37f5fa5875f9d9e0f8cd4df887d0f842bcf7bfadf6e301f5f727f59913f5275af4d0f0f4b35cf3d698f18a60f14f21f03db3ef551def12edee81c9ed6843ed0cf3ecfb84eba7d3eb22aceb1450ea706bea4c2de9b63be6c4c8e4c4f3e4c15ce4182ee3d54ae3c14fe395fbe37165e358abe260c1e1a0bee19f6de12971de9c43de7035de2178dd283cdd2197dc8127dbe84fdb46d3da1874d9ce8cd9cc9cd9c84dd8df6bd88f5bd857eed82a2cd77babd77473d6a4aed639c7d56931d51664d4f1ced4e616d466a4d3b9ebd39e1dd33d78d21430d164fcd105ccd0a1f4cffefacf79b4cdc98dccd9b9cca9d3cc96eecc502ccc3036cbb18ccb4ef5cae46ecadc85cab08fc955dbc8c647c7a826c6667fc5458cc28d5dc27de4bf8f27bebcb6bda4e7bcdae1bc5ceeba48abb8fa36b8f425b7ab30b728cfb65919b647aab62c7db60f97b5f3b6b50a64b4f735b42b2cb36c11b312dfb304f9b0e24db0bdb7b0b031b03167b008d0b0050eaf6b82af6a06af573caf503baf374faea15cad149dac617eab4737a9be1ea88e92a88036a8587aa83053a80ab7a750cba72577a71adea700e1a6cf61a668a4a5ad30a387aba2f6fea2e154a23268a1f802a1dcbba0ea6f9f75999f38d49dd3b79d5e089d1d989c4a9e9c3dd99c1dbe9bd59f9b582c99c7a8996c719921f19875929834d59828d7977714973882972d9996abbc95d1769595fb95781d9425b593d61b92dd87927ae591da388ff2248fa9028ead988e6c018d926f8d79a28d75ee8c4a768c40cd8be4848aa29e89309088c72f88049d877f368724408665fb83df2283af9983a7c48311fa82bf4482b1728193ba80f06580ba0680a97e80661280026e7fb3177d77557cc3227c0df77a1f8d79e4e17913b878543a784e51782fa477f8d0778e5376dbf37680c7766ba275657d7540e774fc9b74f65d74559473ed367339ed72f98272f292723f977173b470f10d6e8ccb6de4b26d53b06cd7686c71616c37b26c00a56b9e0e6b75926ae0ba6abc246a8faa6a20496a007969a4556982a5696873695e0f685c5c683968680a90679f3066b598665c426633ed6541d8651d4263c9916366bc6307db62c38a622ae961aade61194b605b20604d3a5f9ac45eff705e59895e1b235d57245d1a6d5cac075c30d55b7a695b54af5ae8dc5ad2c059a9bf598e49598ac758096e5691f3567b965629ab5549fa5481d753ee075303f252274450ff4a50496d4f7ea64d23ce4c88624b7bc44ae9214951d44786ba467a874511f64428454399af426fa24230ae4211a84139884102bd40dba540da583fd1a13fc4b23f13753e4d2a3e08443c472c3c24b83a6b6f37cf72377cb23749c436b4c5366211351a1834827d31e160319ff53115e330cb4e2fbcf92f884c2f13562ddf022dbfa52cf7ef2c998f2c58802c27262c01132b99da2b972a2abf962abd0c2a61762a0c9b27ce4f27590d2697d025707d243e6522d91222adbe22a9522289282214cc21f0eb21357721126720d2a22088071fcfe51f400e1ea3a91d53001d498c1c9ad81c75ea1c0a431be5ad1b73851a91fc1a492f19e58d19b1e41948e618e64f17aaaa168c36167e7614a84a13fdd913d42312b5e00fb9b70f6dd30cea8c0c12650b192c0aefdb0ad1b909f44809515a09381208ab75086d9e08096107c9140744f907292b0703e306804803c3d70350cd
 | 10=>0xee81c9e4c4f3d8df6bb5f3b6b304f9a88036a2e15482b1726cd768604d3a59a9bf2abf9622adbe22892821357718e64f13fdd912b5e009f448
 | 11=>0x604d3a
 | _=>0
def P20:Nat->Nat
 | 6=>0xb02f
 | 7=>0x80c90007c47100011899000068d10002189d000118510003cc390001dc510003a47a0003cc230005c027000118c90007402e0008109b0003a46a0003cc3b000810730000fc390001b8510003cc9b000000cd0007c4390002ac790003cc5300061c3d0007e83d0003cc730002ec5500046cd1000000000001bc55000154790007cc510001b8710001b8c90003cc3a000030490002acd10007c4510008102b000154590007c499000810530003a4270000fc510002c0550008103b0002aca10007403a000154d10007c4c9
 | 8=>0x46ccb0005d0990002a44a0000bc54000428c90005245a0005185a00046cca000018c0000314d20002d05200064d0500013401000544d20003285600056cd30003383e000270390003ec5100007c350003d49a00038c9e0000b801000054c9000284520005283500013480000364560003ecc90004843d0001a43600046c730001b8510004ac750003b4710004bc290000a85b0002f476000154510005307600017c9d0000343d000524ca000224340004dc8a00014c390003b501000624880006242800038c3600040c5a00006c3e00006440000624980003447a0004dc2d0000fc55000064280003342900022428000438d10005dc5600025451000110390000bc60000474610005bc710000a8a30000142b0003f03d0004808a0000e0510001a49e000480ca000014c90004c90900001471000070560003887a0005d0790000387300002028000280290004407a0000b8530005183d000004ca0003285a0001e4a20004c899000038cb0001389b00040c410002ccc90003645a0002d0ca0000c4ce0002d03f000134280000208c0002cc9900026c3d0000149b0004144a0003507a0000583e0004c9010001a4d20002f4320004f88a00041452000414620003288a0004289900040c6a000478560005d0a10001fc9a0004390900003899000018a80000643c000270c90000b87300017c0100049c7600063052000058d2000018600000389e0002fca6000270990000a8d3000428510000843d000540900006305700046c9900030c8a00003c760002450100040c2d000284d2000438990004f85a00001453000244c900036c320003ec990003bc8a000030d20006248400046c0100042839000488550002d03a0003b4c900053c2e00029c29000470550002a0cd0000c43e0000449e0004dc5a0005fc3d0002a462000228760001c85a0003b451000438a10005e0530000f43e0000d09b000624800004807a0004103d000388d2000624600005d0c900064ccd0001903d0001bc5a0000b09e0000a87b00025051000224030004a0560005c05100046cc9000030a20003b0760001347800064c59000058760000b0560000d0530000f4010001483d000410550005d0710004ac790004ec3d0004785a000340d20006303a0006243c00043c9e000224010005e09b0001e4520004ccce0003b89900047cc40000d83d0004a00100047c3c000224240001e45a0003dc3c000414420000385300015c760003bcca000624300004aca1000038430003bc5a00057c390003b05a0004207100064c750000d09e0002a4560004149a000038010003dc8800009c560002847a00025071000540480003103d0002405d0002b4d300033c3d00042871000070360002b4a30002743d00005056000624580003dc900002d09a00038c530000d0cb000420990005bc510005e0cb0005d1010004789e0001c8d20002d0cf0004603e000018580003448a00015471000094d20000c4620003ec7100030c760004c8c900014c510000f4d20001bc0100005473000064010005b4cd0003b4990001083d0004c03e00056c7b0002b4a600005c5e0001e4d200006c6200013853000054010006443b0004ac5500030c5600004ca20004c03f000110510001bc8a00023cc90001a45a00053c2d0000e8360005e073000438c90004b8a30001343c00006c76000568cd000038a2000004320000303e0001f43d00014c990000e0710005e00100030c5a0003bc01000624780004c03d0005343500060436000014520000bc58000544560000b83b000438710000a8a60000945200003871000018a00002242c0000bc010002ec710001fc320005943d0000584a00011099000338560005e83d000038c9000014990002cc51000054ca000088510001709a00004cd20005249a000388760005445a0000747a0000e0c90000fc3d00023d010000d43200003cd200058c3d00036c560003c43d0000103d0005183f0003d02e000000000001fc2e000270510003dc010003885600038c510000a85e0004b8d30003dc800006240100047c01000150360003dc480005404c0002cc71000014510000204000014cc900022832000244710004cc2e0001983d000540380005dc5a0000386a0001c8760006383d00004c5200047c280000545300043c36000544a20002707100000051000414ca00008039000110c90006303f00043901000424d30003b85100001801000244990000d0010000e1010004b87b00006061000328ca0000200100046c530003405600048c3d00014c710001e45600018c3200064c790004ac59000014cb0002d09f0005d10900064c550002390100043c9a00052401000014730003dc40000058ca000074d20003642e0003bc7600004c5a00005c6a0000140100003841000110710006246c0003b4390003442d0002fca300003c5a0001c8ce000100550000049a000038510000e09900064cd10002cc390000389b000054cb000664520005e09e0004205100040c42000360510001c87a0005c071000304c900043451000094ce0000382b0002183d0004c8710002d89e0003ec390004f87a00006cce0003d432000134880005a8510003d0730006449b0004703d0002d0570004c05a000290560000542b0002b45b0001bc760002d49e000188290001a4a60001387300009c9e0006343d000138010000903d0005903d0004a89a0003142d0000382e0005e05600017032000224780004dc7a0002249c0004806a00038c42000224400003885a000414010005e03b0002fcd3000138cb0004f86a000018280001e49e0000c44a0002f4ca00064d090003643200018c2e0001e83d0005f43d000058620002b47b000224a400050c3d0006643e0003b0d20005449e00004c9e000440560005f09b0003b07e0003407600046c9b000224740004787a0000c476000214010004883d0003d03b00038c73000134740000549b0003607100041456000064c40002a43e0006643d0002405100064ca1000350ce00060c3e00053c520004805a0003dc3000017c9e00040c2e0004b8a6000421010002ec51000350d2000420c9000038560003dc280000887100032876000018b00000d0730005408c
 | 9=>0x284a00003c5800003c6c0000340300002c010000384c0000440200003c3400002c3e00003c0e000018400000286c00000432000010010000380c000008cc000044710000187800004444000034400000344c00003c5400002434000020010000049e000014e4000010b4000030a000003c3200000c3e0000340c0000306c00002002000024280000285200003cbc000048fc00001040000010a8000010d400001cd400003840000028700000343c0000388c000038240000084c000044b0000004a40000289e0000443c0000382c000018e4000044fc000010e40000309c00002c5800002405000044c000003ce400002840000044cc000010530000348c000008d4000038ac000004b0000004dc000010a4000000b4000014ce00000468000010520000303d0000304a000030bc0000103c0000083e00001801000044540000305200004090000008e400003062000000d400000430000004d4000034ac000000380000387400001073000008d200003037000004ac000030e4000000e400003c4400003834000000d2000000a400000c78000004640000143e000044a0000048a400002862000014020000445300001c3e00000454000010020000240200003c420000489a0000203a000000370000389c000024030000186c0000146c000004ec000000a200001039000018ca000030440000106c0000087600003cb0000044ac00001c0100000874000004a600003cfc00003cc00000309e00002401000038c40000187200003c5600004458000044a8000048d4000044d4000038900000449b000044600000342c00004856000024240000086c000030420000348000000444000004a00000143c000034c4000044dc0000088c00003490000030b0000014ec0000045c000044390000404800003c5200002856000044a4000030fc0000006c000018900000309a00000438000030c00000449a00000c3c00003c2c0000105400000801000030cc00000cec00001802000014cc00000456000018520000445c000008640000400d00003c30000004b4000044cb0000042a0000349c0000043a000008900000342400000460000000010000146200003c0d0000084000001cd200002052000044ec000024ac00000c020000380b00001c400000289a00003cac0000342800003ca0000004a200000c62000020ec000028ca00003c9c00001c0200003ca80000447300003cd40000049a00000c7600003c600000003c0000340b00003880000038a40000003e000028010000440100003848000048540000444c0000347c0000347800000cd00000103b00003cdc00004464000030ac0000242c000034740000480200003828000004d2000048ca00003ca600003cd20000084a00002c0200002c5600003ca40000189400003c5e0000149400003c060000140100002c400000380d0000387c00002858000028b8000030a8000030d400003060000030020000087800001478000028fc00001c3c000034a4000004ca0000000000003c5c0000489e000044b40000303a000040380000340d0000384400003ca2000030dc00003c3a000034040000089400002480000044680000046c0000443a000030a40000383c00004840000004340000040e00003cec000044ca00003c5a000038b4000030ca0000305800001cec0000305c00003c0a0000083c0000445200000802000034b4000018ec00003c4c000010ec00003cca000028020000045800000442000008ca000030ec000004bc00003c2a0000387800003c640000042c0000340800000c010000045a00003c3800003c2e00000436000028b400003434000008ec000004e40000449e00004451000034440000304c0000000200000c4000003cb4000028d4000020400000286000003c3600003884000000ec00000cce000030640000446c000038050000247c00003c680000049c00003c9e0000045e0000303800003407000028e400003c9a0000445600002478000014d00000249c0000348400004499000024400000340500003001000028a40000443b0000044c0000004000004801000034480000144a000030b400001850000014e800004034000010b80000449c00003036000008620000042e000024a400003068000010510000285c0000303f0000247400001476000024040000103a0000305400003056000004a80000183a0000283e000028ec0000243c000008dc0000144000003c0500001071000004fc000044c90000483e000044e40000408c000004c000000452000000b8
 | 10=>0x34000000280000000500000002000000030000000100000024000000ac0000002c00000000000000800000007c000000780000009c00000040000000a400000074000000040000003c
 | 11=>0x0
 | _=>0
def tg20:Fin 7->Nat | 0=>0 | 1=>0 | 2=>3 | 3=>0 | 4=>1 | 5=>0 | 6=>3
def g20:=[sw35,sw36,sw34]
abbrev bf20:=bar c20 (Cp c20.shTT mk0 g20 (Rgen a1t7 11 xt20 P20) N20 L20 H20) (Rgen c20.all1v 11 x20 P20)
lemma Fy:([6,7,10,11]).all (fun s=>span (bf20 s) (N20 s) 0)=true:=by decide+kernel
lemma JC:span (bf20 8) 200 0=true:=by decide+kernel
lemma JD:span (bf20 8) 200 200=true:=by decide+kernel
lemma JE:span (bf20 8) (557-(200+200)) (200+200)=true:=by decide+kernel
lemma JF:span (bf20 9) 200 0=true:=by decide+kernel
lemma JG:span (bf20 9) 200 200=true:=by decide+kernel
lemma JH:span (bf20 9) (410-(200+200)) (200+200)=true:=by decide+kernel
lemma lb20:∀t,HasCircuitSize 7 f20 t->12<=t:=Ed f20 r20 mk0 c20 tg20 x20 xt20 g20 [(2,6),(1,5),(0,3)] N20 L20 H20 P20 rfl (by decide+kernel) (by decide+kernel) (by decide+kernel) (fun s hs=>match s,hs with | 0,_=>fun i hi=>by simp [N20] at hi | 1,_=>fun i hi=>by simp [N20] at hi | 2,_=>fun i hi=>by simp [N20] at hi | 3,_=>fun i hi=>by simp [N20] at hi | 4,_=>fun i hi=>by simp [N20] at hi | 5,_=>fun i hi=>by simp [N20] at hi | 6,_=>fun i hi=>BP (bf20 6) (N20 6) 0 (lAL.1 Fy 6 (by decide)) i (nZL _) (by omega) | 7,_=>fun i hi=>BP (bf20 7) (N20 7) 0 (lAL.1 Fy 7 (by decide)) i (nZL _) (by omega) | 8,_=>Ee JC JD JE | 9,_=>Ee JF JG JH | 10,_=>fun i hi=>BP (bf20 10) (N20 10) 0 (lAL.1 Fy 10 (by decide)) i (nZL _) (by omega) | 11,_=>fun i hi=>BP (bf20 11) (N20 11) 0 (lAL.1 Fy 11 (by decide)) i (nZL _) (by omega) | _+12,hs=>by omega) (DO LI hT2 f20 E20 tg20 [.emp,.emp,.base 1 [3,5,0,0,4,1,2],.emp,.base 0 [0,1,2,3,0,4,5],.emp,.base 1 [0,1,2,3,4,5]] (by decide+kernel) (by decide))
end Cert
-- Selective gate elimination reused from 4a7cd775089cbcd35483e2bfdd8d6de055272853,
-- lean/PEqualNP/Outside/L_meta_10426.lean, Apache-2.0, with local qualifiers.
-- That file adapts the project's Shannon, support, elimination, parity,
-- input permutation, reader, exchange and edge-function modules under Apache-2.0.
namespace BridgeModel
open PEqualNP.MetaComplexity
section ShannonModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
def AA (gs : List Gate) (w : List Bool) : List Bool:=
 gs.foldl (fun w g=>w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
theorem Aj (gs gs' : List Gate) (w : List Bool) :
  AA (gs ++gs') w=AA gs' (AA gs w):=by
 simp [AA,List.foldl_append]
theorem Bx (gs : List Gate) : ∀w : List Bool,
  ∃t : List Bool,AA gs w=w ++t/\t.length=gs.length:=by
 induction gs with
 | nil=>intro w;exact ⟨[],by simp [AA],rfl⟩
 | cons g gs ih=>
  intro w
  obtain ⟨t,ht,hl⟩:=ih (w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
  refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false) :: t,?_,by simp [hl]⟩
  have : AA (g :: gs) w
   =AA gs (w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw [this,ht];simp
theorem AW (gs : List Gate) (w : List Bool) :
  (AA gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=Bx gs w
 rw [ht];simp [hl]
theorem Ar (gs : List Gate) (w : List Bool) (i : ℕ) (h : i<w.length) :
  (AA gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=Bx gs w
 rw [ht,List.getD_append _ _ _ _ h]
def Ok (g : Gate) : Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)/\g.inputs.length<=2
end Helpers
end ShannonModule
section SupportModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
variable {n : ℕ}
theorem AT {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j≠L.length) :
  (L ++[S]).getD j d=L.getD j d:=by
 by_cases hj : j<L.length
 · exact List.getD_append _ _ _ _ hj
 · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
theorem Ag {α : Type} (L : List α) (S d : α) : (L ++[S]).getD L.length d=S:=by
 simp
def BD (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n):=
 (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
theorem Ej (l : List ℕ) (F : ℕ->Finset (Fin n)) (i : Fin n) :
  i∈(l.map F).foldr (· ∪ ·) ∅ ↔ ∃a∈l,i∈F a:=by
 induction l with
 | nil=>simp
 | cons b l ih=>simp [ih]
theorem CI (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
  i∈BD L g↔ ∃a∈g.inputs,i∈L.getD a ∅ :=
 Ej _ _ _
def AK (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)):=
 gs.foldl (fun L g=>L ++[BD L g]) L
def AF (n : ℕ) : List (Finset (Fin n)):=List.ofFn fun i : Fin n=>{i}
def Agree (x y : Fin n->Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop:=
 L.length=w.length/\w.length=w'.length/\
  ∀j : ℕ,(∀i∈L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
theorem BA (x y : Fin n->Bool) (gs : List Gate) :
  ∀(L : List (Finset (Fin n))) (w w' : List Bool),Agree x y L w w' ->
   Agree x y (AK gs L) (AA gs w) (AA gs w'):=by
 induction gs with
 | nil=>intro L w w' h;exact h
 | cons g gs ih=>
  intro L w w' h
  obtain ⟨h1,h2,h3⟩:=h
  apply ih (L ++[BD L g])
   (w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
   (w' ++[g.op.eval (g.inputs.map fun i=>w'.getD i false)])
  refine ⟨by simp [h1],by simp [h2],?_⟩
  intro j hj
  by_cases hjl : j=L.length
  ·
   subst hjl
   rw [Ag] at hj
   rw [h1,Ag,h2,Ag]
   congr 1
   apply List.map_congr_left
   intro a ha
   exact h3 a (fun i hi=>hj i ((CI L g i).2 ⟨a,ha,hi⟩))
  ·
   rw [AT _ _ _ _ hjl] at hj
   rw [AT _ _ _ _ (by omega),AT _ _ _ _ (by omega)]
   exact h3 j hj
theorem BR (x y : Fin n->Bool) :
  Agree x y (AF n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [AF],by simp,?_⟩
 intro j hj
 by_cases hjn : j<n
 ·
  have hx : x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [AF,hjn])
  simp [hjn,hx]
 · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
end Helpers
end SupportModule
section ElimModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
def BC (g : Gate) : Gate:=
 match g.op with
 | GateOp.not=>⟨GateOp.not,g.inputs.take 1⟩
 | _=>g
theorem Ff (g : Gate) (F : ℕ->Bool) :
  (BC g).op.eval ((BC g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op<;>simp only [BC]
 cases inputs<;>simp [GateOp.eval]
def NOk (g : Gate) : Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
theorem EJ (g : Gate) (h : Ok g) : NOk (BC g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,AM⟩:=h
 rcases hop with h | h | h
 ·
  have : op=GateOp.and:=h
  subst this;exact ⟨⟨Or.inl rfl,AM⟩,by simp [BC]⟩
 ·
  have : op=GateOp.or:=h
  subst this;exact ⟨⟨Or.inr (Or.inl rfl),AM⟩,by simp [BC]⟩
 ·
  have : op=GateOp.not:=h
  subst this
  refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _=> ?_⟩<;>simp [BC]<;>omega
theorem Dj (gs : List Gate) : ∀w : List Bool,
  AA (gs.map BC) w=AA gs w:=by
 induction gs with
 | nil=>intro w;rfl
 | cons g gs ih=>
  intro w
  have s1 : AA ((g :: gs).map BC) w=AA (gs.map BC)
   (w ++[(BC g).op.eval ((BC g).inputs.map fun i=>w.getD i false)]):=rfl
  have s2 : AA (g :: gs) w
   =AA gs (w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw [s1,s2,Ff,ih]
inductive Stat : Type
 | const (c : Bool)
 | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat->Bool
 | Stat.const c=>c
 | Stat.wire j=>w.getD j false
def Stat.Valid (m : ℕ) : Stat->Prop
 | Stat.const _=>True
 | Stat.wire j=>j<m
def DN (m : ℕ) : List Stat->Option Gate × Stat
 | []=>(none,Stat.const true)
 | Stat.const c :: _=>(none,Stat.const (!c))
 | Stat.wire j :: _=>(some ⟨GateOp.not,[j]⟩,Stat.wire m)
def Ci (m : ℕ) : List Stat->Option Gate × Stat
 | []=>(none,Stat.const true)
 | [Stat.const c]=>(none,Stat.const c)
 | [Stat.wire j]=>(none,Stat.wire j)
 | [Stat.const c,Stat.const d]=>(none,Stat.const (c&&d))
 | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.wire j else Stat.const false)
 | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.wire j else Stat.const false)
 | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.and,[j,k]⟩,Stat.wire m)
 | _=>(none,Stat.const false)
def Dg (m : ℕ) : List Stat->Option Gate × Stat
 | []=>(none,Stat.const false)
 | [Stat.const c]=>(none,Stat.const c)
 | [Stat.wire j]=>(none,Stat.wire j)
 | [Stat.const c,Stat.const d]=>(none,Stat.const (c||d))
 | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.const true else Stat.wire j)
 | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.const true else Stat.wire j)
 | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.or,[j,k]⟩,Stat.wire m)
 | _=>(none,Stat.const false)
def AL (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat:=
 match op with
 | GateOp.and=>Ci m ins
 | GateOp.or=>Dg m ins
 | GateOp.not=>DN m ins
 | _=>(none,Stat.const false)
theorem Gl (op : GateOp) (m : ℕ) (ins : List Stat) :
  ∀g∈(AL op m ins).1,Ok g:=by
 intro g hg
 cases op<;>simp only [AL] at hg
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [Ci] at hg<;>(subst hg;simp [Ok])
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [Dg] at hg<;>(subst hg;simp [Ok])
 ·
  rcases ins with _ | ⟨a,l⟩<;>(try cases a)<;>
   simp [DN] at hg<;>(subst hg;simp [Ok])
 · simp at hg
 · simp at hg
theorem CY (op : GateOp) (m : ℕ) (ins : List Stat)
  (hop : op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (AM : ins.length<=2)
  (ER : op=GateOp.not->ins.length<=1) (hc : ∃c,Stat.const c∈ins) :
  (AL op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp_all [AL,Ci]
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp_all [AL,Dg]
 ·
  have:=ER rfl
  rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩<;>(try cases a)<;>simp_all [AL,DN]
theorem FT (op : GateOp) (hop : op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
  (w : List Bool) (ins : List Stat) (AM : ins.length<=2)
  (hv : ∀s∈ins,s.Valid w.length) :
  ((AL op w.length ins).2).Valid (w.length+(AL op w.length ins).1.toList.length)/\
  ((AL op w.length ins).2).val (AA (AL op w.length ins).1.toList w)
   =op.eval (ins.map (Stat.val w)):=by
 rcases hop with rfl | rfl | rfl
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
  · simp [AL,Ci,Stat.Valid,Stat.val,GateOp.eval]
  · cases a<;>simp_all [AL,Ci,Stat.Valid,Stat.val,GateOp.eval,AA]
  ·
   cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e)<;>
    simp_all [AL,Ci,Stat.Valid,Stat.val,GateOp.eval,AA]
  · simp at AM
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
  · simp [AL,Dg,Stat.Valid,Stat.val,GateOp.eval]
  · cases a<;>simp_all [AL,Dg,Stat.Valid,Stat.val,GateOp.eval,AA]
  ·
   cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e)<;>
    simp_all [AL,Dg,Stat.Valid,Stat.val,GateOp.eval,AA]
  · simp at AM
 ·
  rcases ins with _ | ⟨a,l⟩
  · simp [AL,DN,Stat.Valid,Stat.val,GateOp.eval]
  · cases a<;>simp_all [AL,DN,Stat.Valid,Stat.val,GateOp.eval,AA]
def AG (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate:=
 (acc.1 ++[(AL g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2],
  acc.2 ++(AL g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate:=
 gs.foldl (AG n) acc
theorem Af {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length=k) :
  (L ++[S]).getD k d=S:=by
 subst h;simp
theorem Bg (n k : ℕ) (d : Stat) (gs : List Gate) : ∀acc : List Stat × List Gate,
  k<acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil=>intro acc _;rfl
 | cons g gs ih=>
  intro acc hk
  have h3 : elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
  rw [h3,ih (AG n acc g) (by simp [AG];omega)]
  exact AT _ _ _ _ (by omega)
theorem BT {α : Type} (o : Option α) : o.toList.length<=1:=by
 cases o<;>simp
theorem HN (n : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  (∀g∈acc.2,Ok g)-> ∀g∈(elim n gs acc).2,Ok g:=by
 induction gs with
 | nil=>intro acc h;exact h
 | cons g gs ih=>
  intro acc h
  apply ih (AG n acc g)
  intro g' hg'
  rcases List.mem_append.1 hg' with h1 | h1
  · exact h g' h1
  · exact Gl _ _ _ g' (by simpa using h1)
theorem Co (n : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc;simp [elim]
 | cons g gs ih=>
  intro acc
  have h1:=ih (AG n acc g)
  have h2 : (AG n acc g).2.length<=acc.2.length+1:=by
   simp only [AG,List.length_append]
   have:=BT (AL g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
   omega
  have h3 : elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
  rw [h3,List.length_cons];omega
theorem Cd (n k : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  (∀g∈gs,NOk g)->k<acc.1.length->(∃c,acc.1.getD k (Stat.const false)=Stat.const c)->
  (∃g∈gs,k∈g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih=>
  intro acc hok hk hc hex
  have h3 : elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
  rw [h3,List.length_cons]
  by_cases hkg : k∈g.inputs
  ·
   obtain ⟨c,hc⟩:=hc
   have BW:=hok g List.mem_cons_self
   have EE : (AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
    apply CY
    · exact BW.1.1
    · simpa using BW.1.2
    · intro h;simpa using BW.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
   have h2 : (AG n acc g).2.length=acc.2.length:=by
    show (acc.2 ++(AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
    rw [EE];simp
   have:=Co n gs (AG n acc g)
   omega
  ·
   have KZ : ∃g' ∈gs,k∈g'.inputs:=by
    obtain ⟨g',hg',hk'⟩:=hex
    rcases List.mem_cons.1 hg' with rfl | h
    · exact absurd hk' hkg
    · exact ⟨g',h,hk'⟩
   have h1:=ih (AG n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
    (by simp [AG];omega)
    (by
     obtain ⟨c,hc⟩:=hc
     refine ⟨c,?_⟩
     simp only [AG]
     rw [AT _ _ _ _ (by omega)];exact hc)
    KZ
   have h2 : (AG n acc g).2.length<=acc.2.length+1:=by
    simp only [AG,List.length_append]
    have:=BT (AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
    omega
   omega
theorem Stat.valid_mono {m m' : ℕ} (h : m<=m') : ∀s : Stat,s.Valid m->s.Valid m'
 | Stat.const _,_=>trivial
 | Stat.wire _,hj=>lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀s : Stat,s.Valid w.length->
  s.val (w ++t)=s.val w
 | Stat.const _,_=>rfl
 | Stat.wire _,hj=>List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop:=
 acc.1.length=w.length/\ ∀i : ℕ,
  (acc.1.getD i (Stat.const false)).Valid (n+acc.2.length)/\
  (acc.1.getD i (Stat.const false)).val (AA acc.2 y)=w.getD i false
theorem Bm (n : ℕ) (y : List Bool) (hy : y.length=n) (gs : List Gate) :
  ∀(w : List Bool) (acc : List Stat × List Gate),(∀g∈gs,Ok g)->Inv n y w acc->
   Inv n y (AA gs w) (elim n gs acc):=by
 induction gs with
 | nil=>intro w acc _ h;exact h
 | cons g gs ih=>
  intro w acc hok h
  apply ih (w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (AG n acc g)
   (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
  obtain ⟨hl,hi⟩:=h
  set w' :=AA acc.2 y with hw'
  have lw' : w'.length=n+acc.2.length:=by rw [hw',AW,hy]
  set ins:=g.inputs.map fun i=>acc.1.getD i (Stat.const false) with Fa
  have Dr:=hok g List.mem_cons_self
  have hs:=FT g.op Dr.1 w' ins (by simpa [Fa] using Dr.2)
   (by
    intro s hs
    obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
    rw [lw'];exact (hi a).1)
  rw [lw'] at hs
  set r:=AL g.op (n+acc.2.length) ins with hr
  have Iq : ins.map (Stat.val w')=g.inputs.map fun i=>w.getD i false:=by
   rw [Fa,List.map_map]
   apply List.map_congr_left
   intro a _
   exact (hi a).2
  have CD : AA (acc.2 ++r.1.toList) y=AA r.1.toList w' :=by
   rw [Aj]
  obtain ⟨t,ht,htl⟩:=Bx r.1.toList w'
  refine ⟨by simp [AG,hl],?_⟩
  intro i
  show ((acc.1 ++[r.2]).getD i (Stat.const false)).Valid (n+(acc.2 ++r.1.toList).length)/\
   ((acc.1 ++[r.2]).getD i (Stat.const false)).val (AA (acc.2 ++r.1.toList) y)=_
  rw [CD,List.length_append,←Nat.add_assoc]
  by_cases hil : i=acc.1.length
  ·
   subst hil
   rw [Ag,hl,Ag]
   exact ⟨hs.1,by rw [hs.2,Iq]⟩
  ·
   rw [AT _ _ _ _ hil,AT _ _ _ _ (by omega)]
   refine ⟨Stat.valid_mono (by omega) _ (hi i).1,?_⟩
   rw [ht,Stat.val_append _ _ _ (by rw [lw'];exact (hi i).1)]
   exact (hi i).2
def AI (n : ℕ) (b : Bool) : List Stat:=
 List.ofFn (fun i : Fin n=>Stat.wire i) ++[Stat.const b]
theorem Gi (n : ℕ) (b : Bool) (y : Fin n->Bool) :
  Inv n (List.ofFn y) (List.ofFn y ++[b]) (AI n b,[]):=by
 refine ⟨by simp [AI],?_⟩
 intro i
 have l1 : (List.ofFn (fun i : Fin n=>Stat.wire i)).length=n:=by simp
 have l2 : (List.ofFn y).length=n:=by simp
 by_cases hin : i=n
 ·
  subst hin
  simp only [AI]
  rw [Af _ _ _ _ l1,Af _ _ _ _ l2]
  exact ⟨trivial,rfl⟩
 ·
  simp only [AI]
  rw [AT _ _ _ _ (by omega),AT _ _ _ _ (by omega)]
  by_cases hlt : i<n
  · simp [hlt,Stat.Valid,Stat.val,AA]
  ·
   rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
   exact ⟨trivial,rfl⟩
theorem Fv (n : ℕ) (y : Fin n->Bool) (b : Bool) :
  List.ofFn (Fin.snoc y b : Fin (n+1)->Bool)=List.ofFn y ++[b]:=by
 rw [List.ofFn_succ']
 simp
theorem Di (n : ℕ) (gs : List Gate) : ∀L : List (Finset (Fin (n+1))),
  (∀g∈gs,n∉g.inputs)->(∀j : ℕ,j≠n->Fin.last n∉L.getD j ∅)->
  ∀j : ℕ,j≠n->Fin.last n∉(AK gs L).getD j ∅ :=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
  intro L hno h
  apply ih (L ++[BD L g]) (fun g' hg' =>hno g' (List.mem_cons_of_mem _ hg'))
  intro j hj
  by_cases hjl : j=L.length
  ·
   subst hjl
   rw [Ag]
   intro Bd
   obtain ⟨a,ha,hia⟩:=(CI L g _).1 Bd
   exact h a (fun e=>hno g List.mem_cons_self (e ▸ ha)) hia
  · rw [AT _ _ _ _ hjl];exact h j hj
theorem Ei (m j : ℕ) (h : j<m) :
  (AF m).getD j ∅ ={⟨j,h⟩}:=by
 simp [AF,h]
theorem Bl (n : ℕ) : ∀j : ℕ,j≠n->
  Fin.last n∉(AF (n+1)).getD j ∅ :=by
 intro j hj
 by_cases hlt : j<n+1
 ·
  have e : (AF (n+1)).getD j ∅ ={⟨j,hlt⟩}:=Ei (n+1) j hlt
  rw [e,Finset.mem_singleton]
  intro e'
  exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 · rw [List.getD_eq_default _ _ (by simp [AF];omega)];simp
theorem Hn (n : ℕ) (f : (Fin (n+1)->Bool)->Bool) (b : Bool) (s : ℕ)
  (Ay : ∃x : Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
  (hnc : ∃y y' : Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
  (h : HasCircuitSize (n+1) f (s+1)) :
  HasCircuitSize n (fun y : Fin n->Bool=>f (Fin.snoc y b)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht : C.gates.length<=s+1:=hsz
 set gs:=C.gates.map BC with hgs
 have BW : ∀g∈gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact EJ g0 (ok g0 hg0)
 have Dq : ∀x : Fin (n+1)->Bool,(AA gs (List.ofFn x)).getD C.output false=f x:=by
  intro x
  rw [hgs,Dj,←hev x];rfl
 set acc:=elim n gs (AI n b,[]) with Cc
 have Bp : ∀y : Fin n->Bool,
   Inv n (List.ofFn y) (AA gs (List.ofFn (Fin.snoc y b : Fin (n+1)->Bool))) acc:=by
  intro y
  rw [Fv]
  exact Bm n _ (by simp) gs _ _ (fun g hg=>(BW g hg).1) (Gi n b y)
 have Ae : ∀y : Fin n->Bool,
   (acc.1.getD C.output (Stat.const false)).val (AA acc.2 (List.ofFn y))
    =f (Fin.snoc y b):=by
  intro y
  rw [((Bp y).2 C.output).2,Dq]
 have HE : (acc.1.getD C.output (Stat.const false)).Valid (n+acc.2.length):=by
  obtain ⟨y,_,_⟩:=hnc
  exact ((Bp y).2 C.output).1
 cases hst : acc.1.getD C.output (Stat.const false) with
 | const c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  rw [←Ae y,←Ae y',hst];rfl
 | wire j=>
  have AM : acc.2.length<=s:=by
   by_cases CT : ∃g∈gs,n∈g.inputs
   ·
    have:=Cd n n gs (AI n b,[]) BW (by simp [AI])
     ⟨b,Af _ _ _ _ (by simp)⟩ CT
    rw [←Cc] at this
    have hl : gs.length=C.gates.length:=by simp [hgs]
    simp only [List.length_nil,zero_add] at this
    omega
   ·
    exfalso
    push Not at CT
    have Dt : C.output≠n:=by
     intro e
     rw [e,Cc,Bg n n _ gs _ (by simp [AI])] at hst
     have hb : (AI n b).getD n (Stat.const false)=Stat.const b:=
      Af _ _ _ _ (by simp)
     rw [show ((AI n b,([] : List Gate))).1=AI n b from rfl,hb] at hst
     cases hst
    obtain ⟨x,hx⟩:=Ay
    apply hx
    have hns:=Di n gs (AF (n+1)) CT (Bl n) C.output Dt
    have hag:=(BA (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (BR _ _)).2.2 C.output (by
      intro k hk
      have : k≠Fin.last n:=fun e=>hns (e ▸ hk)
      simp [Function.update_of_ne this])
    rw [←Dq,←Dq]
    exact hag
  refine ⟨⟨acc.2,j⟩,HN n gs _ (by simp),AM,?_⟩
  intro y
  have:=Ae y
  rw [hst] at this
  exact this
end Helpers
end ElimModule
section ParityModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
theorem EN (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
 elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
theorem DW (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
  elim n (pre ++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
theorem BS (n : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil=>intro acc;rfl
 | cons g gs ih=>
  intro acc
  rw [EN,ih]
  simp only [AG,List.length_append,List.length_cons,List.length_nil]
  omega
theorem CV (n : ℕ) (b : Bool) :
  (AI n b).getD n (Stat.const false)=Stat.const b:=
 Af _ _ _ _ (by simp)
theorem Dh (op : GateOp) (m : ℕ) (ins : List Stat)
  (hop : op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (AM : ins.length<=2)
  (ER : op=GateOp.not->ins.length<=1) (b : Bool)
  (Dm : op=GateOp.and->b=false) (hor : op=GateOp.or->b=true)
  (hc : Stat.const b∈ins) : ∃c,(AL op m ins).2=Stat.const c:=by
 rcases hop with rfl | rfl | rfl
 ·
  have:=Dm rfl
  subst this
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
   simp_all [AL,Ci]
 ·
  have:=hor rfl
  subst this
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
   simp_all [AL,Dg]
 ·
  have:=ER rfl
  rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩<;>(try cases a)<;>simp_all [AL,DN]
theorem Dn (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
  (hk : k∈g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false)=Stat.const c) :
  (AG n acc g).2.length=acc.2.length:=by
 have EE : (AL g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
  apply CY
  · exact hg.1.1
  · simpa using hg.1.2
  · intro h;simpa using hg.2 h
  · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2 ++(AL g.op (n+acc.2.length)
  (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
 rw [EE];simp
def Ab (g : Gate) : Bool:=
 match g.op with
 | GateOp.or=>true
 | _=>false
theorem DV (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
  (hk : k∈g.inputs) (hc : acc.1.getD k (Stat.const false)=Stat.const (Ab g)) :
  ∃c,(AG n acc g).1.getD acc.1.length (Stat.const false)=Stat.const c:=by
 have e : (AG n acc g).1.getD acc.1.length (Stat.const false)
   =(AL g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2:=Ag _ _ _
 rw [e]
 apply Dh _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=>by simpa using hg.2 h)
  (Ab g)
 · intro h;simp [Ab,h]
 · intro h;simp [Ab,h]
 · exact List.mem_map.2 ⟨k,hk,hc⟩
theorem DB {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
  AK (pre ++post) L=AK post (AK pre L):=by
 simp [AK,List.foldl_append]
theorem Bw {n : ℕ} (gs : List Gate) : ∀L : List (Finset (Fin n)),
  (AK gs L).length=L.length+gs.length:=by
 induction gs with
 | nil=>intro L;rfl
 | cons g gs ih=>
  intro L
  have h : AK (g :: gs) L=AK gs (L ++[BD L g]):=rfl
  rw [h,ih]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega
theorem GQ (n : ℕ) (D : ℕ->Prop) (gs : List Gate) :
  ∀L : List (Finset (Fin (n+1))),
  (∀g∈gs,∀a∈g.inputs,¬ D a)->(∀j : ℕ,¬ D j->Fin.last n∉L.getD j ∅)->
  ∀j : ℕ,¬ D j->Fin.last n∉(AK gs L).getD j ∅ :=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
  intro L hno h
  apply ih (L ++[BD L g]) (fun g' hg' =>hno g' (List.mem_cons_of_mem _ hg'))
  intro j hj
  by_cases hjl : j=L.length
  ·
   subst hjl
   rw [Ag]
   intro Bd
   obtain ⟨a,ha,hia⟩:=(CI L g _).1 Bd
   exact h a (hno g List.mem_cons_self a ha) hia
  · rw [AT _ _ _ _ hjl];exact h j hj
theorem Hw (n : ℕ) (gs : List Gate) (BW : ∀g∈gs,NOk g) (o : ℕ)
  (Ay : Fin.last n∈(AK gs (AF (n+1))).getD o ∅)
  (Dt : ∀b c,(elim n gs (AI n b,[])).1.getD o (Stat.const false)≠Stat.const c) :
  ∃b,(elim n gs (AI n b,[])).2.length+2<=gs.length:=by
 have hon : o≠n:=by
  intro e
  apply Dt false false
  rw [e,Bg n n _ gs _ (by simp [AI])]
  exact CV n false
 by_cases CT : ∃g∈gs,n∈g.inputs
 swap
 ·
  exfalso
  push Not at CT
  exact Di n gs (AF (n+1)) CT (Bl n) o hon Ay
 obtain ⟨g,hg,hng⟩:=CT
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn : NOk g:=BW g hg
 have If : ∀g' ∈pre,NOk g' :=fun g' h=>BW g' (List.mem_append_left _ h)
 have FC : ∀g' ∈post,NOk g' :=
  fun g' h=>BW g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have Bu : ∀b,elim n (pre ++g :: post) (AI n b,[])
   =elim n post (AG n (elim n pre (AI n b,[])) g):=
  fun b=>by rw [DW,EN]
 have hAn : ∀b,(elim n pre (AI n b,[])).1.getD n (Stat.const false)=Stat.const b:=by
  intro b
  rw [Bg n n _ pre _ (by simp [AI])]
  exact CV n b
 have hAl : ∀b,(elim n pre (AI n b,[])).1.length=n+1+pre.length:=by
  intro b
  rw [BS]
  simp [AI]
 have hA2 : ∀b,(elim n pre (AI n b,[])).2.length<=0+pre.length:=
  fun b=>Co n pre (AI n b,[])
 have hB2:=fun b=>Dn n (elim n pre (AI n b,[])) g hgn n hng b (hAn b)
 have hBl : ∀b,(AG n (elim n pre (AI n b,[])) g).1.length
   =n+1+pre.length+1:=by
  intro b
  simp [AG,hAl b]
 have hBn : ∀b,(AG n (elim n pre (AI n b,[])) g).1.getD n (Stat.const false)
   =Stat.const b:=by
  intro b
  show ((elim n pre (AI n b,[])).1 ++[_]).getD n _=_
  rw [AT _ _ _ _ (by rw [hAl b];omega)]
  exact hAn b
 have hF:=fun b=>Co n post (AG n (elim n pre (AI n b,[])) g)
 have AM : (pre ++g :: post).length=pre.length+post.length+1:=by
  simp only [List.length_append,List.length_cons];omega
 by_cases h1 : ∃g' ∈pre,n∈g'.inputs
 ·
  refine ⟨false,?_⟩
  have a1 : (elim n pre (AI n false,[])).2.length+1<=0+pre.length:=
   Cd n n pre (AI n false,[]) If (by simp [AI])
    ⟨false,CV n false⟩ h1
  have:=hF false
  have:=hB2 false
  rw [Bu,AM]
  omega
 by_cases h2 : ∃g' ∈post,n∈g'.inputs
 ·
  refine ⟨false,?_⟩
  have a1:=Cd n n post (AG n (elim n pre (AI n false,[])) g) FC
   (by rw [hBl];omega) ⟨false,hBn false⟩ h2
  have:=hA2 false
  have:=hB2 false
  rw [Bu,AM]
  omega
 obtain ⟨c,hc⟩:=DV n (elim n pre (AI n (Ab g),[])) g hgn n hng
  (hAn (Ab g))
 rw [hAl (Ab g)] at hc
 refine ⟨Ab g,?_⟩
 by_cases h3 : ∃g' ∈post,(n+1+pre.length)∈g'.inputs
 ·
  have a1:=Cd n (n+1+pre.length) post
   (AG n (elim n pre (AI n (Ab g),[])) g) FC
   (by rw [hBl];omega) ⟨c,hc⟩ h3
  have:=hA2 (Ab g)
  have:=hB2 (Ab g)
  rw [Bu,AM]
  omega
 ·
  exfalso
  have hom : o≠n+1+pre.length:=by
   intro e
   apply Dt (Ab g) c
   rw [Bu,e,Bg n _ _ post _ (by rw [hBl];omega)]
   exact hc
  push Not at h1 h2 h3
  have hs : AK (pre ++g :: post) (AF (n+1))
    =AK post (AK pre (AF (n+1))
     ++[BD (AK pre (AF (n+1))) g]):=by
   rw [DB];rfl
  rw [hs] at Ay
  have hL:=Di n pre (AF (n+1)) h1 (Bl n)
  have hLl : (AK pre (AF (n+1))).length=n+1+pre.length:=by
   rw [Bw]
   simp [AF]
  refine GQ n (fun j=>j=n\/j=n+1+pre.length) post _ ?_ ?_ o
   (by simp [hon,hom]) Ay
  ·
   intro g' hg' a ha hD
   rcases hD with rfl | rfl
   · exact h2 g' hg' ha
   · exact h3 g' hg' ha
  ·
   intro j hj
   have hj' : j≠n/\j≠n+1+pre.length:=by
    constructor
    · exact fun e=>hj (Or.inl e)
    · exact fun e=>hj (Or.inr e)
   rw [AT _ _ _ _ (by rw [hLl];exact hj'.2)]
   exact hL j hj'.1
theorem FY (n : ℕ) (f : (Fin (n+1)->Bool)->Bool) (s : ℕ)
  (Ay : ∃x : Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
  (hnc : ∀b : Bool,∃y y' : Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
  (h : HasCircuitSize (n+1) f s) :
  ∃(b : Bool) (s' : ℕ),s' +2<=s/\
   HasCircuitSize n (fun y : Fin n->Bool=>f (Fin.snoc y b)) s' :=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht : C.gates.length<=s:=hsz
 set gs:=C.gates.map BC with hgs
 have hl : gs.length=C.gates.length:=by simp [hgs]
 have BW : ∀g∈gs,NOk g:=by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact EJ g0 (ok g0 hg0)
 have Dq : ∀x : Fin (n+1)->Bool,(AA gs (List.ofFn x)).getD C.output false=f x:=by
  intro x
  rw [hgs,Dj,←hev x];rfl
 have Bp : ∀(b : Bool) (y : Fin n->Bool),
   Inv n (List.ofFn y) (AA gs (List.ofFn (Fin.snoc y b : Fin (n+1)->Bool)))
    (elim n gs (AI n b,[])):=by
  intro b y
  rw [Fv]
  exact Bm n _ (by simp) gs _ _ (fun g hg=>(BW g hg).1) (Gi n b y)
 have Ae : ∀(b : Bool) (y : Fin n->Bool),
   ((elim n gs (AI n b,[])).1.getD C.output (Stat.const false)).val
    (AA (elim n gs (AI n b,[])).2 (List.ofFn y))=f (Fin.snoc y b):=by
  intro b y
  rw [((Bp b y).2 C.output).2,Dq]
 have Dt : ∀b c,
   (elim n gs (AI n b,[])).1.getD C.output (Stat.const false)≠Stat.const c:=by
  intro b c hst
  obtain ⟨y,y',hne⟩:=hnc b
  apply hne
  rw [←Ae b y,←Ae b y',hst];rfl
 have Ik : Fin.last n∈(AK gs (AF (n+1))).getD C.output ∅ :=by
  by_contra hns
  obtain ⟨x,hx⟩:=Ay
  apply hx
  have hag:=(BA (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
   (BR _ _)).2.2 C.output (by
    intro k hk
    have : k≠Fin.last n:=fun e=>hns (e ▸ hk)
    simp [Function.update_of_ne this])
  rw [←Dq,←Dq]
  exact hag
 obtain ⟨b,hb⟩:=Hw n gs BW C.output Ik Dt
 cases hst : (elim n gs (AI n b,[])).1.getD C.output (Stat.const false) with
 | const c=>exact absurd hst (Dt b c)
 | wire j=>
  refine ⟨b,(elim n gs (AI n b,[])).2.length,by omega,
   ⟨(elim n gs (AI n b,[])).2,j⟩,HN n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=Ae b y
  rw [hst] at this
  exact this
end Helpers
end ParityModule
section Parity3Module
namespace Helpers
open PEqualNP.CircuitLowerBounds
def Bq (m : ℕ) (g : Gate) : Prop:=
 (g.op=GateOp.not/\ ∃j,j<m/\g.inputs=[j])\/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\ ∃j k,j<m/\k<m/\g.inputs=[j,k])
def AO (m : ℕ) (gs : List Gate) : Prop:=
 ∀(p : ℕ) (g : Gate),gs[p]? =some g->Bq (m+p) g
theorem Bq.nok {m : ℕ} {g : Gate} (h : Bq m g) : NOk g:=by
 rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
 ·
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [h1];exact Or.inr (Or.inr rfl)
  · rw [h2];simp
  · intro _;rw [h2];simp
 ·
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [h1];exact Or.inl rfl
  · rw [h2];simp
  · intro h;rw [h1] at h;cases h
 ·
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [h1];exact Or.inr (Or.inl rfl)
  · rw [h2];simp
  · intro h;rw [h1] at h;cases h
theorem Bq.lt {m : ℕ} {g : Gate} (h : Bq m g) : ∀a∈g.inputs,a<m:=by
 intro a ha
 rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
 ·
  rw [h2] at ha
  simp at ha
  subst ha;exact hj
 ·
  rw [h2] at ha
  simp at ha
  rcases ha with rfl | rfl
  · exact hj
  · exact hk
theorem Bs (m : ℕ) (gs : List Gate) (h : AO m gs) : ∀g∈gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp⟩:=List.mem_iff_getElem?.1 hg
 exact (h p g hp).nok
theorem Zy (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀s∈ins,s.Valid m) :
  ∀g∈(AL op m ins).1,Bq m g:=by
 intro g hg
 cases op<;>simp only [AL] at hg
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [Ci] at hg
  subst hg
  refine Or.inr ⟨Or.inl rfl,_,_,?_,?_,rfl⟩
  · exact hv _ List.mem_cons_self
  · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
 ·
  rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
   simp [Dg] at hg
  subst hg
  refine Or.inr ⟨Or.inr rfl,_,_,?_,?_,rfl⟩
  · exact hv _ List.mem_cons_self
  · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
 ·
  rcases ins with _ | ⟨a,l⟩<;>(try cases a)<;>simp [DN] at hg
  subst hg
  refine Or.inl ⟨rfl,_,?_,rfl⟩
  exact hv _ List.mem_cons_self
 · simp at hg
 · simp at hg
theorem FV? {α : Type} (o : Option α) (k : ℕ) (a : α)
  (h : o.toList[k]? =some a) : k=0/\a∈o:=by
 cases o with
 | none=>simp at h
 | some b=>
  cases k with
  | zero=>simp at h;simp [h]
  | succ k=>simp at h
theorem CN (n : ℕ) (y : List Bool) (hy : y.length=n) (gs : List Gate) :
  ∀(w : List Bool) (acc : List Stat × List Gate),(∀g∈gs,Ok g)->Inv n y w acc->
   AO n acc.2->AO n (elim n gs acc).2:=by
 induction gs with
 | nil=>intro w acc _ _ h;exact h
 | cons g gs ih=>
  intro w acc hok Bp hcl
  have Li : Inv n y (AA [g] w) (AG n acc g):=
   Bm n y hy [g] w acc (fun g' hg' =>hok g' (by simp at hg';simp [hg'])) Bp
  refine ih _ (AG n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg')) Li ?_
  intro p g' hp
  have hp' : (acc.2 ++(AL g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)[p]? =some g' :=hp
  by_cases hlt : p<acc.2.length
  ·
   rw [List.getElem?_append_left hlt] at hp'
   exact hcl p g' hp'
  ·
   rw [List.getElem?_append_right (by omega)] at hp'
   obtain ⟨h0,Bd⟩:=FV? _ _ _ hp'
   have hpl : p=acc.2.length:=by omega
   rw [hpl]
   exact Zy _ _ _ (fun s hs=>by
    obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
    exact (Bp.2 a).1) g' Bd
def GR (n : ℕ) (f : (Fin n->Bool)->Bool) (s : ℕ) : Prop:=
 ∃(gs : List Gate) (o : ℕ),AO n gs/\gs.length<=s/\
  ∀x : Fin n->Bool,(AA gs (List.ofFn x)).getD o false=f x
def AX (n : ℕ) : List Stat:=List.ofFn (fun i : Fin n=>Stat.wire i)
theorem FO (n : ℕ) (y : Fin n->Bool) :
  Inv n (List.ofFn y) (List.ofFn y) (AX n,[]):=by
 refine ⟨by simp [AX],?_⟩
 intro i
 by_cases hlt : i<n
 · simp [AX,hlt,Stat.Valid,Stat.val,AA]
 ·
  rw [List.getD_eq_default _ _ (by simp [AX];omega),
   List.getD_eq_default _ _ (by simp;omega)]
  exact ⟨trivial,rfl⟩
theorem Hy (n : ℕ) (f : (Fin n->Bool)->Bool) (s : ℕ)
  (hnc : ∃y y' : Fin n->Bool,f y≠f y') (h : HasCircuitSize n f s) : GR n f s:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have Ht : C.gates.length<=s:=hsz
 have hok : ∀g∈C.gates,Ok g:=ok
 set acc:=elim n C.gates (AX n,[]) with Cc
 have Bp : ∀y : Fin n->Bool,
   Inv n (List.ofFn y) (AA C.gates (List.ofFn y)) acc:=
  fun y=>Bm n _ (by simp) C.gates _ _ hok (FO n y)
 have Ae : ∀y : Fin n->Bool,
   (acc.1.getD C.output (Stat.const false)).val (AA acc.2 (List.ofFn y))=f y:=by
  intro y
  rw [((Bp y).2 C.output).2,←hev y];rfl
 cases hst : acc.1.getD C.output (Stat.const false) with
 | const c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  rw [←Ae y,←Ae y',hst];rfl
 | wire j=>
  refine ⟨acc.2,j,?_,?_,?_⟩
  ·
   exact CN n (List.ofFn fun _ : Fin n=>false) (by simp) C.gates _ _ hok
    (FO n _) (by intro p g hp;simp at hp)
  ·
   have:=Co n C.gates (AX n,[])
   rw [←Cc] at this
   simp only [List.length_nil,zero_add] at this
   omega
  ·
   intro y
   have:=Ae y
   rw [hst] at this
   exact this
theorem CJ {α : Type} (m : ℕ) (F : Fin m->α) (d : α) (j : Fin m) :
  (List.ofFn F).getD j d=F j:=by
 simp
def Ao (n : ℕ) (i : Fin (n+1)) (b : Bool) : List Stat:=
 List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n=>Stat.wire k) : Fin (n+1)->Stat)
theorem BZ (n : ℕ) (i : Fin (n+1)) (b : Bool) : (Ao n i b).length=n+1:=by
 simp [Ao]
theorem Fw (n : ℕ) (i : Fin (n+1)) (b : Bool) :
  (Ao n i b).getD i (Stat.const false)=Stat.const b:=by
 rw [Ao,CJ,Fin.insertNth_apply_same]
theorem GP (n : ℕ) (i : Fin (n+1)) (b : Bool) (k : Fin n) :
  (Ao n i b).getD (i.succAbove k) (Stat.const false)=Stat.wire k:=by
 rw [Ao,CJ,Fin.insertNth_apply_succAbove]
theorem Is (n : ℕ) (i : Fin (n+1)) (b : Bool) (y : Fin n->Bool) :
  Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n+1)->Bool))
   (Ao n i b,[]):=by
 refine ⟨by simp [Ao],?_⟩
 have key : ∀j : Fin (n+1),
   ((Ao n i b).getD j (Stat.const false)).Valid (n+0)/\
   ((Ao n i b).getD j (Stat.const false)).val (List.ofFn y)
    =(List.ofFn (Fin.insertNth i b y : Fin (n+1)->Bool)).getD j false:=by
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  ·
   rw [Fw,CJ,Fin.insertNth_apply_same]
   exact ⟨trivial,rfl⟩
  ·
   rw [GP,CJ,Fin.insertNth_apply_succAbove]
   refine ⟨?_,?_⟩
   ·
    show (k : ℕ)<n+0
    have:=k.isLt
    omega
   ·
    show (List.ofFn y).getD k false=y k
    exact CJ n y false k
 intro j
 by_cases hlt : j<n+1
 · exact key ⟨j,hlt⟩
 ·
  show ((Ao n i b).getD j (Stat.const false)).Valid (n+0)/\
   ((Ao n i b).getD j (Stat.const false)).val (List.ofFn y)
    =(List.ofFn (Fin.insertNth i b y : Fin (n+1)->Bool)).getD j false
  rw [List.getD_eq_default _ _ (by rw [BZ];omega),
   List.getD_eq_default _ _ (by simp;omega)]
  exact ⟨trivial,rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n+1)) (b : Bool) (a : ℕ) : Stat:=
 (elim n gs (Ao n i b,[])).1.getD a (Stat.const false)
theorem FU (n : ℕ) (gs : List Gate) (i : Fin (n+1)) (b : Bool) :
  stF n gs i b i=Stat.const b:=by
 show (elim n gs (Ao n i b,[])).1.getD i (Stat.const false)=_
 rw [Bg n i _ gs _ (by
  show (i : ℕ)<(Ao n i b).length
  rw [BZ];exact i.isLt)]
 exact Fw n i b
theorem Ca {α : Type} : ∀(l : List α) (p : ℕ) (g : α),l[p]? =some g->
  ∃pre post,l=pre ++g :: post/\pre.length=p:=by
 intro l
 induction l with
 | nil=>intro p g h;simp at h
 | cons x l ih=>
  intro p g h
  cases p with
  | zero=>
   simp at h
   subst h
   exact ⟨[],l,rfl,rfl⟩
  | succ p=>
   simp at h
   obtain ⟨pre,post,rfl,rfl⟩:=ih p g h
   exact ⟨x :: pre,post,rfl,rfl⟩
theorem Ba (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a<=acc.1.length+pre.length) :
  (elim n (pre ++g :: post) acc).1.getD a d=(AG n (elim n pre acc) g).1.getD a d:=by
 rw [DW,EN,Bg n a d post _ (by
  show a<((elim n pre acc).1 ++[_]).length
  rw [List.length_append,BS,List.length_singleton];omega)]
theorem Bb (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a<acc.1.length+pre.length) :
  (elim n (pre ++g :: post) acc).1.getD a d=(elim n pre acc).1.getD a d:=by
 rw [Ba n pre g post acc a d (le_of_lt h)]
 show ((elim n pre acc).1 ++[_]).getD a d=_
 exact AT _ _ _ _ (by rw [BS];omega)
theorem FX (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
  (hp : gs[p]? =some g) (hg : NOk g) (a : ℕ) (ha : a∈g.inputs)
  (hlt : a<acc.1.length+p)
  (hc : (elim n gs acc).1.getD a (Stat.const false)=Stat.const (Ab g)) :
  ∃c,(elim n gs acc).1.getD (acc.1.length+p) (Stat.const false)=Stat.const c:=by
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hp
 rw [Bb n pre g post acc a _ hlt] at hc
 obtain ⟨c,hc'⟩:=DV n (elim n pre acc) g hg a ha hc
 refine ⟨c,?_⟩
 rw [Ba n pre g post acc _ _ (le_refl _)]
 rw [BS] at hc'
 exact hc'
theorem Do (n : ℕ) (acc : List Stat × List Gate) : ∀gs : List Gate,
  (∀g∈gs,NOk g)-> ∀S : Finset ℕ,
  (∀p∈S,∃g,gs[p]? =some g/\ ∃a∈g.inputs,a<acc.1.length+p/\
    ∃c,(elim n gs acc).1.getD a (Stat.const false)=Stat.const c)->
   (elim n gs acc).2.length+S.card<=acc.2.length+gs.length:=by
 intro gs
 induction gs using List.reverseRecOn with
 | nil=>
  intro _ S hS
  have hE : S= ∅ :=by
   apply Finset.eq_empty_of_forall_notMem
   intro p hp
   obtain ⟨g,hg,_⟩:=hS p hp
   simp at hg
  subst hE
  simp [elim]
 | append_singleton gs g ih=>
  intro hok S hS
  have Aa : elim n (gs ++[g]) acc=AG n (elim n gs acc) g:=by
   rw [DW];rfl
  have Ie : ∀(a : ℕ) (d : Stat),a<acc.1.length+gs.length->
    (elim n (gs ++[g]) acc).1.getD a d=(elim n gs acc).1.getD a d:=
   fun a d h=>Bb n gs g [] acc a d h
  have Gw : ∀g' ∈gs,NOk g' :=fun g' h=>hok g' (List.mem_append_left _ h)
  have ih' :=ih Gw (S.erase gs.length) (by
   intro p hp
   obtain ⟨hne,hpS⟩:=Finset.mem_erase.1 hp
   obtain ⟨g',hg',a,ha,hlt,c,hc⟩:=hS p hpS
   have hpl : p<gs.length:=by
    obtain ⟨h1,_⟩:=List.getElem?_eq_some_iff.1 hg'
    rw [List.length_append,List.length_singleton] at h1
    omega
   rw [List.getElem?_append_left hpl] at hg'
   rw [Ie a _ (by omega)] at hc
   exact ⟨g',hg',a,ha,hlt,c,hc⟩)
  rw [Aa,List.length_append,List.length_singleton]
  by_cases hin : gs.length∈S
  ·
   obtain ⟨g',hg',a,ha,hlt,c,hc⟩:=hS _ hin
   have hgg : g' =g:=by
    rw [List.getElem?_concat_length] at hg'
    exact (Option.some.inj hg').symm
   subst hgg
   rw [Ie a _ hlt] at hc
   have h2:=Dn n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
   have Fo:=Finset.card_erase_of_mem hin
   have Ge : 1<=S.card:=Finset.card_pos.2 ⟨_,hin⟩
   omega
  ·
   have h2 : (AG n (elim n gs acc) g).2.length<=(elim n gs acc).2.length+1:=by
    simp only [AG,List.length_append]
    have:=BT (AL g.op (n+(elim n gs acc).2.length)
     (g.inputs.map fun i=>(elim n gs acc).1.getD i (Stat.const false))).1
    omega
   rw [Finset.erase_eq_of_notMem hin] at ih'
   omega
def RC (n : ℕ) (gs : List Gate) (i : Fin (n+1)) (b : Bool) (p : ℕ) : Prop:=
 ∃g,gs[p]? =some g/\ ∃a∈g.inputs,∃c,stF n gs i b a=Stat.const c
end Helpers
end Parity3Module
section Parity4Module
namespace Helpers
open PEqualNP.CircuitLowerBounds
def vl {k : ℕ} (gs : List Gate) (u : Fin k->Bool) (j : ℕ) : Bool:=
 (AA gs (List.ofFn u)).getD j false
theorem Ad {k : ℕ} (gs : List Gate) (u : Fin k->Bool) (j : ℕ) (h : j<k) :
  vl gs u j=u ⟨j,h⟩:=by
 unfold vl
 rw [Ar gs _ j (by simpa using h)]
 exact CJ k u false ⟨j,h⟩
theorem Ai {k : ℕ} (gs : List Gate) (hcl : AO k gs) (u : Fin k->Bool) (p : ℕ)
  (g : Gate) (hp : gs[p]? =some g) :
  vl gs u (k+p)=g.op.eval (g.inputs.map (vl gs u)):=by
 have hlt:=(hcl p g hp).lt
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hp
 have hwl : (AA pre (List.ofFn u)).length=k+pre.length:=by
  rw [AW];simp
 have e : AA (pre ++g :: post) (List.ofFn u)
   =AA post (AA pre (List.ofFn u) ++
    [g.op.eval (g.inputs.map fun i=>(AA pre (List.ofFn u)).getD i false)]):=by
  rw [Aj];rfl
 have full : ∀j,j<k+pre.length->
   (AA (pre ++g :: post) (List.ofFn u)).getD j false
    =(AA pre (List.ofFn u)).getD j false:=by
  intro j hj
  rw [e,Ar _ _ j (by simp [hwl];omega),AT _ _ _ _ (by omega)]
 have top : (AA (pre ++g :: post) (List.ofFn u)).getD (k+pre.length) false
   =g.op.eval (g.inputs.map fun i=>(AA pre (List.ofFn u)).getD i false):=by
  rw [e,Ar _ _ _ (by simp [hwl]),Af _ _ _ _ hwl]
 show (AA (pre ++g :: post) (List.ofFn u)).getD (k+pre.length) false
  =g.op.eval (g.inputs.map fun j=>(AA (pre ++g :: post) (List.ofFn u)).getD j false)
 rw [top]
 congr 1
 apply List.map_congr_left
 intro a ha
 exact (full a (hlt a ha)).symm
theorem JA {k : ℕ} (gs : List Gate) (hcl : AO k gs) (u u' : Fin k->Bool) (p : ℕ)
  (g : Gate) (hp : gs[p]? =some g) (h : ∀a∈g.inputs,vl gs u a=vl gs u' a) :
  vl gs u (k+p)=vl gs u' (k+p):=by
 rw [Ai gs hcl u p g hp,Ai gs hcl u' p g hp]
 congr 1
 exact List.map_congr_left h
theorem HH {k : ℕ} (gs : List Gate) (hcl : AO k gs) (u : Fin k->Bool) (p : ℕ) (g : Gate)
  (hp : gs[p]? =some g) (hop : g.op=GateOp.and\/g.op=GateOp.or) (w : ℕ)
  (hw : w∈g.inputs) (hv : vl gs u w=Ab g) : vl gs u (k+p)=Ab g:=by
 rw [Ai gs hcl u p g hp]
 rcases hop with h | h
 ·
  have hf : Ab g=false:=by simp [Ab,h]
  rw [hf] at hv⊢
  rw [h]
  show (g.inputs.map (vl gs u)).all id=false
  rw [List.all_eq_false]
  exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
 ·
  have hf : Ab g=true:=by simp [Ab,h]
  rw [hf] at hv⊢
  rw [h]
  show (g.inputs.map (vl gs u)).any id=true
  rw [List.any_eq_true]
  exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
theorem HM {k : ℕ} (gs : List Gate) (hcl : AO k gs) (u u' : Fin k->Bool)
  (B : ℕ->Prop) (L : ℕ) (hin : ∀j,j<k-> ¬ B j->vl gs u j=vl gs u' j)
  (Aa : ∀p g,gs[p]? =some g->k+p<L-> ¬ B (k+p)->(∃a∈g.inputs,B a)->
   (∀j,j<k+p-> ¬ B j->vl gs u j=vl gs u' j)->vl gs u (k+p)=vl gs u' (k+p)) :
  ∀j,j<L-> ¬ B j->vl gs u j=vl gs u' j:=by
 intro j
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  intro hjL hB
  by_cases hjk : j<k
  · exact hin j hjk hB
  ·
   obtain ⟨p,rfl⟩ : ∃p,j=k+p:=⟨j-k,by omega⟩
   cases hp : gs[p]? with
   | none=>
    have AM : gs.length<=p:=List.getElem?_eq_none_iff.1 hp
    have h1 : ∀v : Fin k->Bool,vl gs v (k+p)=false:=by
     intro v
     unfold vl
     exact List.getD_eq_default _ _ (by rw [AW];simp;omega)
    rw [h1,h1]
   | some g=>
    by_cases hr : ∃a∈g.inputs,B a
    · exact Aa p g hp hjL hB hr (fun j' hj' hB' =>ih j' hj' (by omega) hB')
    ·
     exact JA gs hcl u u' p g hp (fun a ha=>
      ih a ((hcl p g hp).lt a ha) (by have:=(hcl p g hp).lt a ha;omega)
       (fun hBa=>hr ⟨a,ha,hBa⟩))
theorem Dx {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? =some g)
  (h' : gs[q]? =some g') (e : p=q) : g=g' :=by
 subst e
 rw [h] at h'
 exact Option.some.inj h'
theorem HG {m : ℕ} {g : Gate} (hg : Bq m g) (a b w : ℕ) (ha : a∈g.inputs)
  (hb : b∈g.inputs) (hab : a≠b) (hw : w∈g.inputs) : w=a\/w=b:=by
 rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩<;>rw [hin] at ha hb hw<;>
  simp at ha hb hw<;>omega
theorem Fl (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
  (hcl : AO k (pre ++g :: post)) (o : ℕ) (S : Stat)
  (hS : ∀y : Fin k->Bool,S.Valid (k+(elim k pre (AX k,[])).2.length)/\
   S.val (AA (elim k pre (AX k,[])).2 (List.ofFn y))
    =vl (pre ++g :: post) y (k+pre.length))
  (hnc : ∃y y' : Fin k->Bool,vl (pre ++g :: post) y o≠vl (pre ++g :: post) y' o) :
  ∃gs' o',AO k gs' /\gs'.length+1<=(pre ++g :: post).length/\
   ∀y : Fin k->Bool,vl gs' y o' =vl (pre ++g :: post) y o:=by
 have hok : ∀g' ∈pre ++g :: post,Ok g' :=fun g' hg' =>(Bs _ _ hcl g' hg').1
 have GG : ∀g' ∈pre,Ok g' :=fun g' h=>hok g' (List.mem_append_left _ h)
 have HZ : ∀g' ∈post,Ok g' :=
  fun g' h=>hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have inv1 : ∀y : Fin k->Bool,Inv k (List.ofFn y) (AA pre (List.ofFn y))
   (elim k pre (AX k,[])):=
  fun y=>Bm k _ (by simp) pre _ _ GG (FO k y)
 have hwl : ∀y : Fin k->Bool,(AA pre (List.ofFn y)).length=k+pre.length:=by
  intro y;rw [AW];simp
 have Jj : ∀y : Fin k->Bool,AA (pre ++g :: post) (List.ofFn y)
   =AA post (AA pre (List.ofFn y) ++
    [g.op.eval (g.inputs.map fun a=>(AA pre (List.ofFn y)).getD a false)]):=by
  intro y;rw [Aj];rfl
 have hgv : ∀y : Fin k->Bool,vl (pre ++g :: post) y (k+pre.length)
   =g.op.eval (g.inputs.map fun a=>(AA pre (List.ofFn y)).getD a false):=by
  intro y
  show (AA (pre ++g :: post) (List.ofFn y)).getD (k+pre.length) false=_
  rw [Jj,Ar _ _ _ (by simp [hwl y]),Af _ _ _ _ (hwl y)]
 have inv2 : ∀y : Fin k->Bool,Inv k (List.ofFn y)
   (AA pre (List.ofFn y) ++
    [g.op.eval (g.inputs.map fun a=>(AA pre (List.ofFn y)).getD a false)])
   ((elim k pre (AX k,[])).1 ++[S],(elim k pre (AX k,[])).2):=by
  intro y
  obtain ⟨hl,hi⟩:=inv1 y
  refine ⟨by simp [hl],?_⟩
  intro a
  show (((elim k pre (AX k,[])).1 ++[S]).getD a (Stat.const false)).Valid
    (k+(elim k pre (AX k,[])).2.length)/\
   (((elim k pre (AX k,[])).1 ++[S]).getD a (Stat.const false)).val
    (AA (elim k pre (AX k,[])).2 (List.ofFn y))=_
  by_cases hal : a=(elim k pre (AX k,[])).1.length
  ·
   rw [hal,Ag,hl,Ag]
   exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
  ·
   rw [AT _ _ _ _ hal,AT _ _ _ _ (by omega)]
   exact hi a
 have inv3 : ∀y : Fin k->Bool,Inv k (List.ofFn y)
   (AA (pre ++g :: post) (List.ofFn y))
   (elim k post ((elim k pre (AX k,[])).1 ++[S],(elim k pre (AX k,[])).2)):=by
  intro y
  rw [Jj]
  exact Bm k _ (by simp) post _ _ HZ (inv2 y)
 have hc1 : AO k (elim k pre (AX k,[])).2:=
  CN k (List.ofFn fun _ : Fin k=>false) (by simp) pre _ _ GG (FO k _)
   (by intro p g' hp;simp at hp)
 have hc3 : AO k
   (elim k post ((elim k pre (AX k,[])).1 ++[S],(elim k pre (AX k,[])).2)).2:=
  CN k (List.ofFn fun _ : Fin k=>false) (by simp) post _ _ HZ (inv2 _) hc1
 have AM : (elim k post ((elim k pre (AX k,[])).1 ++[S],
   (elim k pre (AX k,[])).2)).2.length+1<=(pre ++g :: post).length:=by
  have h1 : (elim k post ((elim k pre (AX k,[])).1 ++[S],
    (elim k pre (AX k,[])).2)).2.length
    <=(elim k pre (AX k,[])).2.length+post.length:=Co k post _
  have h2 : (elim k pre (AX k,[])).2.length<=0+pre.length:=
   Co k pre (AX k,[])
  simp only [List.length_append,List.length_cons]
  omega
 have Ae : ∀y : Fin k->Bool,
   ((elim k post ((elim k pre (AX k,[])).1 ++[S],
    (elim k pre (AX k,[])).2)).1.getD o (Stat.const false)).val
    (AA (elim k post ((elim k pre (AX k,[])).1 ++[S],
     (elim k pre (AX k,[])).2)).2 (List.ofFn y))
   =vl (pre ++g :: post) y o:=fun y=>((inv3 y).2 o).2
 cases hst : (elim k post ((elim k pre (AX k,[])).1 ++[S],
   (elim k pre (AX k,[])).2)).1.getD o (Stat.const false) with
 | const c=>
  exfalso
  obtain ⟨y,y',hne⟩:=hnc
  apply hne
  rw [←Ae y,←Ae y',hst]
  rfl
 | wire j=>
  refine ⟨_,j,hc3,AM,?_⟩
  intro y
  have h:=Ae y
  rw [hst] at h
  exact h
theorem Es (k : ℕ) (gs : List Gate) (hcl : AO k gs) (o p j : ℕ) (hp : p<gs.length)
  (hj : j<k+p) (heq : ∀y : Fin k->Bool,vl gs y (k+p)=vl gs y j)
  (hnc : ∃y y' : Fin k->Bool,vl gs y o≠vl gs y' o) :
  ∃gs' o',AO k gs' /\gs'.length+1<=gs.length/\
   ∀y : Fin k->Bool,vl gs' y o' =vl gs y o:=by
 obtain ⟨g,hg⟩ : ∃g,gs[p]? =some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hg
 apply Fl k pre g post hcl o ((elim k pre (AX k,[])).1.getD j (Stat.const false))
  ?_ hnc
 intro y
 have GG : ∀g' ∈pre,Ok g' :=
  fun g' h=>(Bs _ _ hcl g' (List.mem_append_left _ h)).1
 have inv1:=Bm k (List.ofFn y) (by simp) pre _ _ GG (FO k y)
 refine ⟨(inv1.2 j).1,?_⟩
 rw [(inv1.2 j).2,heq y]
 show (AA pre (List.ofFn y)).getD j false
  =(AA (pre ++g :: post) (List.ofFn y)).getD j false
 rw [Aj,Ar (g :: post) (AA pre (List.ofFn y)) j
  (by rw [AW];simp;omega)]
theorem Go (k : ℕ) (gs : List Gate) (hcl : AO k gs) (o p : ℕ) (c : Bool)
  (hp : p<gs.length) (heq : ∀y : Fin k->Bool,vl gs y (k+p)=c)
  (hnc : ∃y y' : Fin k->Bool,vl gs y o≠vl gs y' o) :
  ∃gs' o',AO k gs' /\gs'.length+1<=gs.length/\
   ∀y : Fin k->Bool,vl gs' y o' =vl gs y o:=by
 obtain ⟨g,hg⟩ : ∃g,gs[p]? =some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hg
 exact Fl k pre g post hcl o (Stat.const c) (fun y=>⟨trivial,(heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n+1)) (b : Bool) (y : Fin n->Bool) : Fin (n+1)->Bool:=
 Fin.insertNth i b y
def Gk (n : ℕ) (gs : List Gate) (i : Fin (n+1)) (b : Bool) : List Gate:=
 (elim n gs (Ao n i b,[])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n+1)) (b : Bool) (a : ℕ) : Prop:=
 ∃c,stF n gs i b a=Stat.const c
theorem Hd (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1)) (b : Bool)
  (y : Fin n->Bool) :
  Inv n (List.ofFn y) (AA gs (List.ofFn (ins i b y))) (elim n gs (Ao n i b,[])):=
 Bm n _ (by simp) gs _ _ (fun g hg=>(Bs _ gs hcl g hg).1) (Is n i b y)
theorem EL (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1))
  (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j=Stat.const c) (y : Fin n->Bool) :
  vl gs (ins i b y) j=c:=by
 have h1:=((Hd n gs hcl i b y).2 j).2
 rw [show (elim n gs (Ao n i b,[])).1.getD j (Stat.const false)=Stat.const c from h] at h1
 exact h1.symm
theorem Gm (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1))
  (b : Bool) (j q : ℕ) (h : stF n gs i b j=Stat.wire q) (y : Fin n->Bool) :
  vl gs (ins i b y) j=vl (Gk n gs i b) y q:=by
 have h1:=((Hd n gs hcl i b y).2 j).2
 rw [show (elim n gs (Ao n i b,[])).1.getD j (Stat.const false)=Stat.wire q from h] at h1
 exact h1.symm
theorem Ja (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1)) (b : Bool)
  (p : ℕ) (g : Gate) (hp : gs[p]? =some g) :
  ∃t,stF n gs i b (n+1+p)
   =(AL g.op (n+t) (g.inputs.map (stF n gs i b))).2:=by
 have hlt:=(hcl p g hp).lt
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hp
 have hL : (Ao n i b,([] : List Gate)).1.length=n+1:=BZ n i b
 refine ⟨(elim n pre (Ao n i b,[])).2.length,?_⟩
 have e1 : stF n (pre ++g :: post) i b (n+1+pre.length)
   =(AG n (elim n pre (Ao n i b,[])) g).1.getD (n+1+pre.length)
    (Stat.const false):=
  Ba n pre g post _ _ _ (by rw [hL])
 have e2 : (AG n (elim n pre (Ao n i b,[])) g).1.getD (n+1+pre.length)
    (Stat.const false)
   =(AL g.op (n+(elim n pre (Ao n i b,[])).2.length)
     (g.inputs.map fun a=>(elim n pre (Ao n i b,[])).1.getD a (Stat.const false))).2:=
  Af _ _ _ _ (by rw [BS,hL])
 have e3 : (g.inputs.map fun a=>(elim n pre (Ao n i b,[])).1.getD a (Stat.const false))
   =g.inputs.map (stF n (pre ++g :: post) i b):=
  List.map_congr_left (fun a ha=>
   (Bb n pre g post _ a _ (by rw [hL];exact hlt a ha)).symm)
 rw [e1,e2,e3]
theorem Fi (op : GateOp) (t : ℕ) (ins : List Stat)
  (hop : op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (AM : ins.length<=2)
  (h : ∀s∈ins,∃c,s=Stat.const c) : ∃c,(AL op t ins).2=Stat.const c:=by
 rcases hop with rfl | rfl | rfl
 ·
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
  · exact ⟨_,rfl⟩
  ·
   obtain ⟨c,rfl⟩:=h a (by simp)
   exact ⟨_,rfl⟩
  ·
   obtain ⟨c,rfl⟩:=h a (by simp)
   obtain ⟨c',rfl⟩:=h d (by simp)
   exact ⟨_,rfl⟩
  · simp at AM
 ·
  rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
  · exact ⟨_,rfl⟩
  ·
   obtain ⟨c,rfl⟩:=h a (by simp)
   exact ⟨_,rfl⟩
  ·
   obtain ⟨c,rfl⟩:=h a (by simp)
   obtain ⟨c',rfl⟩:=h d (by simp)
   exact ⟨_,rfl⟩
  · simp at AM
 ·
  rcases ins with _ | ⟨a,l⟩
  · exact ⟨_,rfl⟩
  ·
   obtain ⟨c,rfl⟩:=h a (by simp)
   exact ⟨_,rfl⟩
theorem Ef (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1))
  (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? =some g)
  (h : ∀a∈g.inputs,IsC n gs i b a) : IsC n gs i b (n+1+p):=by
 obtain ⟨t,ht⟩:=Ja n gs hcl i b p g hp
 have hn:=(hcl p g hp).nok
 obtain ⟨c,hc⟩:=Fi g.op (n+t) (g.inputs.map (stF n gs i b)) hn.1.1
  (by simpa using hn.1.2) (by
   intro s hs
   obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hs
   exact h a ha)
 exact ⟨c,by rw [ht];exact hc⟩
theorem Ep (n : ℕ) (gs : List Gate) (hcl : AO (n+1) gs) (i : Fin (n+1))
  (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? =some g) (a : ℕ) (ha : a∈g.inputs)
  (hc : stF n gs i b a=Stat.const (Ab g)) : IsC n gs i b (n+1+p):=by
 have hL : (Ao n i b,([] : List Gate)).1.length=n+1:=BZ n i b
 have h:=FX n gs (Ao n i b,[]) p g hp ((hcl p g hp).nok) a ha
  (by rw [hL];exact (hcl p g hp).lt a ha) hc
 rw [hL] at h
 exact h
section Parity4Cases1
variable {n : ℕ} {gs : List Gate} {o : ℕ}
end Parity4Cases1
end Helpers
end Parity4Module
section PermInputsModule
namespace Helpers.PermInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wmap (n m : ℕ) (π : Fin n->Fin m) (w : ℕ) : ℕ:=
 if h : w<n then (π ⟨w,h⟩ : ℕ) else w-n+m
def DM (n m : ℕ) (π : Fin n->Fin m) (g : Gate) : Gate:=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def relabel (n m : ℕ) (π : Fin n->Fin m) (C : Circuit) : Circuit:=
 ⟨C.gates.map (DM n m π),wmap n m π C.output⟩
def step (w : List Bool) (g : Gate) : List Bool:=
 w ++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def Rel (n m : ℕ) (π : Fin n->Fin m) (W W' : List Bool) : Prop:=
 n<=W.length/\W'.length+n=W.length+m/\
  ∀w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
theorem Iw (n m : ℕ) (π : Fin n->Fin m) (W W' : List Bool) (g : Gate)
  (h : Rel n m π W W') : Rel n m π (step W g) (step W' (DM n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv : (DM n m π g).op.eval
   ((DM n m π g).inputs.map fun i=>W'.getD i false)
   =g.op.eval (g.inputs.map fun i=>W.getD i false):=by
  simp only [DM,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 ·
  have hlt : wmap n m π w<W'.length:=by
   unfold wmap
   split
   · have:=(π ⟨w,by assumption⟩).2;omega
   · omega
  rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
  exact h3 w
 ·
  have he : wmap n m π w=W'.length:=by
   unfold wmap
   split
   · omega
   · omega
  rw [he,hw,Ag,Ag]
 ·
  have hge : W'.length+1<=wmap n m π w:=by
   unfold wmap
   split
   · omega
   · omega
  rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
theorem Iu (n m : ℕ) (π : Fin n->Fin m) (gs : List Gate) :
  ∀W W' : List Bool,Rel n m π W W' ->
   Rel n m π (gs.foldl step W) ((gs.map (DM n m π)).foldl step W'):=by
 induction gs with
 | nil=>intro W W' h;exact h
 | cons g gs ih=>
  intro W W' h
  exact ih _ _ (Iw n m π W W' g h)
theorem Iv (n m : ℕ) (π : Fin n->Fin m) (x : Fin m->Bool) :
  Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 ·
  rename_i hw
  rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
  simp
 ·
  rename_i hw
  rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp;omega)]
theorem relabel_size {n m : ℕ} (π : Fin n->Fin m) (h : (Fin n->Bool)->Bool) (s : ℕ)
  (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x=>h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨relabel n m π C,?_,?_,?_⟩
 ·
  intro g hg
  obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1,by simpa [DM] using (ok g0 hg0).2⟩
 · simpa [relabel,Circuit.size] using hsz
 ·
  intro x
  show _=h (x ∘ π)
  rw [←hev (x ∘ π)]
  have:=(Iu n m π C.gates _ _ (Iv n m π x)).2.2 C.output
  exact this
theorem CL (n : ℕ) (p : Fin (n+1)) (x : Fin (n+1)->Bool) (b : Bool) :
  (Fin.snoc (fun j : Fin n=>x (Equiv.swap p (Fin.last n) j.castSucc)) b :
    Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
   =Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj : j=p
 ·
  subst hj
  rw [Equiv.swap_apply_left,Fin.snoc_last,Function.update_self]
 ·
  have hl : Equiv.swap p (Fin.last n) j≠Fin.last n:=by
   intro e
   apply hj
   have:=congrArg (Equiv.swap p (Fin.last n)) e
   rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
  obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
  rw [←ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,Function.update_of_ne hj]
theorem gate_elim_at (n : ℕ) (f : (Fin (n+1)->Bool)->Bool) (p : Fin (n+1)) (s : ℕ)
  (Ay : ∃x : Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
  (hnc : ∀b : Bool,∃x y : Fin (n+1)->Bool,
   f (Function.update x p b)≠f (Function.update y p b))
  (h : HasCircuitSize (n+1) f s) :
  ∃(b : Bool) (s' : ℕ),s' +2<=s/\
   HasCircuitSize (n+1) (fun x=>f (Function.update x p b)) s' :=by
 set σ : Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg : HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=relabel_size (⇑σ) f s h
 have hss : ∀x : Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
  rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have Ey : ∃x : Fin (n+1)->Bool,
   (fun x=>f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
    ≠(fun x=>f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=Ay
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Function.update_comp_equiv,hsl,hss]
  have : (x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by
   simp [hσ,Equiv.swap_apply_right]
  rw [this]
  exact hx0
 have Ds : ∀b : Bool,∃y y' : Fin n->Bool,
   (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
  intro b
  obtain ⟨x,y,hxy⟩:=hnc b
  refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only
  rw [CL,CL]
  exact hxy
 obtain ⟨b,s',hs,h'⟩:=FY n _ s Ey Ds hg
 refine ⟨b,s',hs,?_⟩
 have h'' :=relabel_size (fun j : Fin n=>σ j.castSucc) _ s' h'
 have e : (fun x : Fin (n+1)->Bool=>
   (fun y : Fin n->Bool=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
    (x ∘ fun j : Fin n=>σ j.castSucc))
   =fun x=>f (Function.update x p b):=by
  funext x
  simp only
  exact congrArg f (CL n p x b)
 rw [e] at h''
 exact h''
end Helpers.PermInputs
end PermInputsModule
section ForestElimModule
namespace Helpers.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.PermInputs
theorem one_gate_at (n : ℕ) (f : (Fin (n+1)->Bool)->Bool) (p : Fin (n+1)) (b : Bool)
  (s : ℕ)
  (Ay : ∃x : Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
  (hnc : ∃x y : Fin (n+1)->Bool,
   f (Function.update x p b)≠f (Function.update y p b))
  (h : HasCircuitSize (n+1) f (s+1)) :
  HasCircuitSize (n+1) (fun x=>f (Function.update x p b)) s:=by
 set σ : Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg : HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) (s+1):=relabel_size (⇑σ) f _ h
 have hss : ∀x : Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
  intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
  rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have Ey : ∃x : Fin (n+1)->Bool,
   (fun x=>f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
    ≠(fun x=>f (x ∘ σ)) x:=by
  obtain ⟨x0,hx0⟩:=Ay
  refine ⟨x0 ∘ σ,?_⟩
  simp only
  rw [Function.update_comp_equiv,hsl,hss]
  have : (x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by
   simp [hσ,Equiv.swap_apply_right]
  rw [this]
  exact hx0
 have Ds : ∃y y' : Fin n->Bool,
   (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
  obtain ⟨x,y,hxy⟩:=hnc
  refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only
  rw [CL,CL]
  exact hxy
 have h' :=PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Hn n _ b s Ey Ds hg
 have h'' :=relabel_size (fun j : Fin n=>σ j.castSucc) _ s h'
 have e : (fun x : Fin (n+1)->Bool=>
   (fun y : Fin n->Bool=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
    (x ∘ fun j : Fin n=>σ j.castSucc))
   =fun x=>f (Function.update x p b):=by
  funext x
  simp only
  exact congrArg f (CL n p x b)
 rw [e] at h''
 exact h''
end Helpers.Forest
end ForestElimModule
section ReadersModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.PermInputs
def Dep {m : ℕ} (f : (Fin m->Bool)->Bool) (p : Fin m) : Prop:=
 ∃x : Fin m->Bool,f (Function.update x p (!x p))≠f x
abbrev set2 {m : ℕ} (x : Fin m->Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
  Fin m->Bool:=
 Function.update (Function.update x p a) q b
def PairFunnel {m : ℕ} (f : (Fin m->Bool)->Bool) (p q : Fin m) : Prop:=
 ∃a b : Bool,∀x : Fin m->Bool,
  f (set2 x p (!a) q b)=f (set2 x p a q (!b))/\
  f (set2 x p a q (!b))=f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m->Bool)->Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop:=
 ∃s' : ℕ,s' +k<=s/\HasCircuitSize m (fun x=>f (Function.update x y b)) s'
def Pays {m : ℕ} (f : (Fin m->Bool)->Bool) (y : Fin m) (s : ℕ) : Prop:=
 (Drop f y false 3 s/\Drop f y true 3 s)\/(Drop f y false 4 s/\Drop f y true 2 s)\/
  (Drop f y false 2 s/\Drop f y true 4 s)
structure Least (m : ℕ) (f : (Fin m->Bool)->Bool) (gs : List Gate) (o : ℕ) : Prop where
 hcl : AO m gs
 hev : ∀x : Fin m->Bool,vl gs x o=f x
 Cx : ∀(gs' : List Gate) (o' : ℕ),AO m gs' ->(∀x : Fin m->Bool,vl gs' x o' =f x)->
  gs.length<=gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop:= ∃g,gs[p]? =some g/\w∈g.inputs
theorem Drop.mono {m : ℕ} {f : (Fin m->Bool)->Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
  (h : Drop f y b k s) (hk : k' <=k) (hs : s<=s') : Drop f y b k' s' :=by
 obtain ⟨t,ht,hc⟩:=h
 exact ⟨t,by omega,hc⟩
theorem GB (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : AO k gs) :
  HasCircuitSize k (fun y=>vl gs y o) gs.length:=by
 refine ⟨⟨gs,o⟩,?_,le_refl _,fun y=>rfl⟩
 intro g hg
 exact (Bs k gs hcl g hg).1
theorem Bn {k : ℕ} {gs : List Gate} (hcl : AO k gs) {q w : ℕ} (h : Reads gs q w) :
  w<k+q:=by
 obtain ⟨g,hg,hw⟩:=h
 exact (hcl q g hg).lt w hw
theorem Dl {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q<gs.length:=by
 obtain ⟨g,hg,_⟩:=h
 exact (List.getElem?_eq_some_iff.1 hg).1
theorem Av {k : ℕ} (gs : List Gate) (u : Fin k->Bool) (w : ℕ) (h : k+gs.length<=w) :
  vl gs u w=false:=by
 unfold vl
 exact List.getD_eq_default _ _ (by rw [AW];simp;omega)
theorem Cm {k : ℕ} (gs : List Gate) (hcl : AO k gs) (u : Fin k->Bool) (q : ℕ) (g : Gate)
  (hq : gs[q]? =some g) (j : ℕ) (hop : g.op=GateOp.not) (hin : g.inputs=[j]) :
  vl gs u (k+q)= !vl gs u j:=by
 rw [Ai gs hcl u q g hq,hop,hin]
 rfl
theorem Fz (m : ℕ) (f : (Fin m->Bool)->Bool) (s : ℕ)
  (hnc : ∃x y : Fin m->Bool,f x≠f y) (h : HasCircuitSize m f s) :
  ∃(gs : List Gate) (o : ℕ),Least m f gs o/\gs.length<=s:=by
 classical
 have hc:=Hy m f s hnc h
 have hex : ∃t,GR m f t:=⟨s,hc⟩
 obtain ⟨gs,o,hcl,hsz,hev⟩:=Nat.find_spec hex
 have hfs : Nat.find hex<=s:=Nat.find_min' hex hc
 refine ⟨gs,o,⟨hcl,hev,?_⟩,by omega⟩
 intro gs' o' hc' he'
 have:=Nat.find_min' hex ⟨gs',o',hc',le_refl _,he'⟩
 omega
theorem Hk (k : ℕ) (gs : List Gate) (hcl : AO k gs) (o p : ℕ) (hp : p<gs.length)
  (ho : o≠k+p) (hno : ∀q,¬ Reads gs q (k+p))
  (hnc : ∃y y' : Fin k->Bool,vl gs y o≠vl gs y' o) :
  ∃gs' o',AO k gs' /\gs'.length+1<=gs.length/\
   ∀y : Fin k->Bool,vl gs' y o' =vl gs y o:=by
 obtain ⟨g,hg⟩ : ∃g,gs[p]? =some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
 have Ge : 0<k+p:=by
  rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩<;>omega
 let g0 : Gate:=⟨GateOp.and,[0,0]⟩
 let gs' :=gs.set p g0
 have AM : gs'.length=gs.length:=by simp [gs']
 have II : gs'[p]? =some g0:=by simp [gs',hp]
 have HQ : ∀r,r≠p->gs'[r]? =gs[r]? :=by
  intro r hr
  simp [gs',Ne.symm hr]
 have Bk : AO k gs' :=by
  intro r g' hr'
  by_cases hrp : r=p
  ·
   subst hrp
   rw [II] at hr'
   cases hr'
   exact Or.inr ⟨Or.inl rfl,0,0,Ge,Ge,rfl⟩
  ·
   rw [HQ r hrp] at hr'
   exact hcl r g' hr'
 have Eu : ∀y : Fin k->Bool,∀w,w≠k+p->vl gs' y w=vl gs y w:=by
  intro y w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
   intro hw
   by_cases hwk : w<k
   · rw [Ad gs' y w hwk,Ad gs y w hwk]
   ·
    obtain ⟨r,rfl⟩ : ∃r,w=k+r:=⟨w-k,by omega⟩
    have hrp : r≠p:=fun e=>hw (by rw [e])
    cases hr : gs[r]? with
    | none=>
     have hl : gs.length<=r:=List.getElem?_eq_none_iff.1 hr
     rw [Av gs' y _ (by omega),Av gs y _ (by omega)]
    | some g' =>
     have hr' : gs'[r]? =some g' :=by rw [HQ r hrp];exact hr
     rw [Ai gs' Bk y r g' hr',Ai gs hcl y r g' hr]
     congr 1
     apply List.map_congr_left
     intro a ha
     have hlt:=(hcl r g' hr).lt a ha
     exact ih a hlt (fun e=>hno r ⟨g',hr,e ▸ ha⟩)
 have KP : ∀y : Fin k->Bool,vl gs' y (k+p)=vl gs' y 0:=by
  intro y
  rw [Ai gs' Bk y p g0 II]
  simp [g0,GateOp.eval]
 have Ds : ∃y y' : Fin k->Bool,vl gs' y o≠vl gs' y' o:=by
  obtain ⟨y,y',h⟩:=hnc
  exact ⟨y,y',by rw [Eu y o ho,Eu y' o ho];exact h⟩
 obtain ⟨gs'',o'',hc'',hl'',he''⟩:=
  Es k gs' Bk o p 0 (by omega) Ge KP Ds
 exact ⟨gs'',o'',hc'',by omega,fun y=>by rw [he'' y,Eu y o ho]⟩
section ReadersCases1
variable {m : ℕ} {f : (Fin m->Bool)->Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃x y : Fin m->Bool,f x≠f y) :
  ∃y y' : Fin m->Bool,vl gs y o≠vl gs y' o:=by
 obtain ⟨x,y,h⟩:=hnc
 exact ⟨x,y,by rw [L.hev,L.hev];exact h⟩
theorem Least.no_const (L : Least m f gs o) (hnc : ∃x y : Fin m->Bool,f x≠f y) (p : ℕ)
  (hp : p<gs.length) (c : Bool) : ¬ ∀u : Fin m->Bool,vl gs u (m+p)=c:=by
 intro Cl
 obtain ⟨gs',o',hc',hl',he'⟩:=Go m gs L.hcl o p c hp Cl (L.ncv hnc)
 have:=L.Cx gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
 omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃x y : Fin m->Bool,f x≠f y) (p : ℕ)
  (hp : p<gs.length) (j : ℕ) (hj : j<m+p) :
  ¬ ∀u : Fin m->Bool,vl gs u (m+p)=vl gs u j:=by
 intro Cl
 obtain ⟨gs',o',hc',hl',he'⟩:=Es m gs L.hcl o p j hp hj Cl (L.ncv hnc)
 have:=L.Cx gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
 omega
theorem Least.live (L : Least m f gs o) (hnc : ∃x y : Fin m->Bool,f x≠f y) (p : ℕ)
  (hp : p<gs.length) (ho : o≠m+p) : ∃q,p<q/\Reads gs q (m+p):=by
 by_contra hno
 have hno' : ∀q,¬ Reads gs q (m+p):=by
  intro q hq
  by_cases hpq : p<q
  · exact hno ⟨q,hpq,hq⟩
  ·
   have:=Bn L.hcl hq
   omega
 obtain ⟨gs',o',hc',hl',he'⟩:=Hk m gs L.hcl o p hp ho hno' (L.ncv hnc)
 have:=L.Cx gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
 omega
end ReadersCases1
theorem Hf {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Fin (n+1)->Bool) :
  Function.update x i b=ins i b (Fin.removeNth i x):=
 (Fin.insertNth_removeNth i b x).symm
theorem Cg {n : ℕ} {f : (Fin (n+1)->Bool)->Bool} {gs : List Gate} {o : ℕ}
  (hcl : AO (n+1) gs) (hev : ∀x : Fin (n+1)->Bool,vl gs x o=f x)
  (i : Fin (n+1)) (b c : Bool) (h : stF n gs i b o=Stat.const c) (x : Fin (n+1)->Bool) :
  f (Function.update x i b)=c:=by
 rw [Hf,←hev]
 exact EL n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n+1)->Bool)->Bool) (gs : List Gate) (o : ℕ)
  (hcl : AO (n+1) gs) (hev : ∀x : Fin (n+1)->Bool,vl gs x o=f x)
  (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (S : Finset ℕ) (hS : ∀p∈S,RC n gs i b p) : Drop f i b S.card gs.length:=by
 have hL : (Ao n i b,([] : List Gate)).1.length=n+1:=BZ n i b
 have GC:=Do n (Ao n i b,[]) gs (Bs _ gs hcl) S (by
  intro p hp
  obtain ⟨g,hg,a,ha,c,hc⟩:=hS p hp
  refine ⟨g,hg,a,ha,?_,c,hc⟩
  rw [hL]
  exact (hcl p g hg).lt a ha)
 simp only [List.length_nil,zero_add] at GC
 cases hst : stF n gs i b o with
 | const c=>
  exfalso
  obtain ⟨x,y,hxy⟩:=hnc
  exact hxy ((Cg hcl hev i b c hst x).trans (Cg hcl hev i b c hst y).symm)
 | wire j=>
  have hc : AO n (Gk n gs i b):=
   CN n (List.ofFn fun _ : Fin n=>false) (by simp) gs _ _
    (fun g hg=>(Bs _ gs hcl g hg).1) (Is n i b _) (by intro p g hp;simp at hp)
  have h2:=relabel_size (Fin.succAbove i) _ _ (GB n (Gk n gs i b) j hc)
  have e : (fun x : Fin (n+1)->Bool=>f (Function.update x i b))
    =fun x=>vl (Gk n gs i b) (x ∘ Fin.succAbove i) j:=by
   funext x
   rw [Hf,←hev,Gm n gs hcl i b o j hst]
   rfl
  refine ⟨(Gk n gs i b).length,GC,?_⟩
  rw [e]
  exact h2
section ReadersCases2
variable {n : ℕ} {f : (Fin (n+1)->Bool)->Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (S : Finset ℕ) (hS : ∀p∈S,RC n gs i b p) : Drop f i b S.card gs.length:=
 PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p1 p2 : ℕ) (h12 : p1≠p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
  Drop f i b 2 gs.length:=by
 have:=L.save i b hnc {p1,p2} (by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl<;>assumption)
 rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p1 p2 p3 : ℕ) (h12 : p1≠p2) (h13 : p1≠p3) (h23 : p2≠p3)
  (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
  Drop f i b 3 gs.length:=by
 have:=L.save i b hnc {p1,p2,p3} (by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl<;>assumption)
 rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this
theorem Least.save4 (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p1 p2 p3 p4 : ℕ) (h12 : p1≠p2) (h13 : p1≠p3) (h14 : p1≠p4)
  (h23 : p2≠p3) (h24 : p2≠p4) (h34 : p3≠p4)
  (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
  Drop f i b 4 gs.length:=by
 have:=L.save i b hnc {p1,p2,p3,p4} (by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl<;>assumption)
 have Fo : ({p1,p2,p3,p4} : Finset ℕ).card=4:=by
  rw [Finset.card_insert_of_notMem (by simp [h12,h13,h14]),
   Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
 rwa [Fo] at this
theorem Ax {gs : List Gate} {q : ℕ} {i : Fin (n+1)} (b : Bool) (h : Reads gs q i) :
  RC n gs i b q:=by
 obtain ⟨g,hg,hin⟩:=h
 exact ⟨g,hg,i,hin,b,FU n gs i b⟩
theorem Bh {gs : List Gate} {q w : ℕ} {i : Fin (n+1)} {b : Bool} (h : Reads gs q w)
  (hc : IsC n gs i b w) : RC n gs i b q:=by
 obtain ⟨g,hg,hin⟩:=h
 obtain ⟨c,hc⟩:=hc
 exact ⟨g,hg,w,hin,c,hc⟩
theorem Least.next (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p : ℕ) (hp : p<gs.length) (hc : IsC n gs i b (n+1+p)) :
  ∃q,p<q/\Reads gs q (n+1+p)/\RC n gs i b q:=by
 have Ct : ∃x y : Fin (n+1)->Bool,f x≠f y:=by
  obtain ⟨x,y,h⟩:=hnc
  exact ⟨_,_,h⟩
 have ho : o≠n+1+p:=by
  intro e
  obtain ⟨c,hc'⟩:=hc
  obtain ⟨x,y,hxy⟩:=hnc
  rw [←e] at hc'
  exact hxy ((Cg L.hcl L.hev i b c hc' x).trans (Cg L.hcl L.hev i b c hc' y).symm)
 obtain ⟨q,hpq,hr⟩:=L.live Ct p hp ho
 exact ⟨q,hpq,hr,Bh hr hc⟩
end ReadersCases2
end Helpers.Readers
end ReadersModule
section ReadersPatModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
theorem Et {k : ℕ} (gs : List Gate) (hcl : AO k gs) (q : ℕ) (g : Gate)
  (hq : gs[q]? =some g) (a : ℕ) (ha : a∈g.inputs) :
  (g.op=GateOp.not/\g.inputs=[a]/\ ∀u : Fin k->Bool,vl gs u (k+q)= !vl gs u a)\/
  ∃w,(g.inputs=[a,w]\/g.inputs=[w,a])/\
   ((g.op=GateOp.and/\ ∀u : Fin k->Bool,vl gs u (k+q)=(vl gs u a&&vl gs u w))\/
    (g.op=GateOp.or/\ ∀u : Fin k->Bool,vl gs u (k+q)=(vl gs u a||vl gs u w))):=by
 rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
 ·
  left
  have e : a=j:=by rw [hin] at ha;simpa using ha
  subst e
  exact ⟨hop,hin,fun u=>Cm gs hcl u q g hq a hop hin⟩
 ·
  right
  have e : a=j\/a=j' :=by rw [hin] at ha;simpa using ha
  rcases e with e | e
  ·
   subst e
   refine ⟨j',Or.inl hin,?_⟩
   rcases hop with hop | hop
   · exact Or.inl ⟨hop,fun u=>by rw [Ai gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
   · exact Or.inr ⟨hop,fun u=>by rw [Ai gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
  ·
   subst e
   refine ⟨j,Or.inr hin,?_⟩
   rcases hop with hop | hop
   · refine Or.inl ⟨hop,fun u=> ?_⟩
     rw [Ai gs hcl u q g hq,hop,hin]
     simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,
      Bool.and_true]
     exact Bool.and_comm _ _
   · refine Or.inr ⟨hop,fun u=> ?_⟩
     rw [Ai gs hcl u q g hq,hop,hin]
     simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
      Bool.or_false]
     exact Bool.or_comm _ _
section ReadersPatCases1
variable {m : ℕ} {f : (Fin m->Bool)->Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃x y : Fin m->Bool,f x≠f y) (p q a : ℕ)
  (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m+p)) : False:=by
 obtain ⟨gp,hgp,hap⟩:=hpa
 obtain ⟨gq,hgq,haq⟩:=hqa
 obtain ⟨gq',Lf,hpq⟩:=hqp
 have e : gq' =gq:=by rw [hgq] at Lf;exact (Option.some.inj Lf).symm
 subst e
 have hlt_a : a<m+p:=(L.hcl p gp hgp).lt a hap
 have Jq : m+p<m+q:=(L.hcl q gq' hgq).lt _ hpq
 have Fr : q<gs.length:=(List.getElem?_eq_some_iff.1 hgq).1
 rcases Et gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
 ·
  rw [hin] at hpq
  simp at hpq
  omega
 ·
  have hw : w=m+p:=by
   rcases hin with hin | hin<;>rw [hin] at hpq<;>simp at hpq<;>omega
  subst hw
  rcases Et gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
  ·
   rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
   ·
    exact L.no_const hnc q Fr false (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>rfl)
   ·
    exact L.no_const hnc q Fr true (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>rfl)
  ·
   rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩<;>rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
   ·
    exact L.no_alias hnc q Fr (m+p) Jq (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>cases vl gs u w'<;>rfl)
   ·
    exact L.no_alias hnc q Fr a (by omega) (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>cases vl gs u w'<;>rfl)
   ·
    exact L.no_alias hnc q Fr a (by omega) (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>cases vl gs u w'<;>rfl)
   ·
    exact L.no_alias hnc q Fr (m+p) Jq (fun u=>by
     rw [hq u,hp u];cases vl gs u a<;>cases vl gs u w'<;>rfl)
end ReadersPatCases1
section ReadersPatCases2
variable {n : ℕ} {f : (Fin (n+1)->Bool)->Bool} {gs : List Gate} {o : ℕ}
theorem CW (hcl : AO (n+1) gs) (i : Fin (n+1)) (p : ℕ) (gp : Gate)
  (hgp : gs[p]? =some gp) (hip : (i : ℕ)∈gp.inputs) (b : Bool)
  (h : gp.op=GateOp.not\/b=Ab gp) : IsC n gs i b (n+1+p):=by
 rcases h with h | rfl
 ·
  apply Ef n gs hcl i b p gp hgp
  intro a ha
  rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
  ·
   rw [hin] at ha hip
   simp at ha hip
   rw [ha,←hip]
   exact ⟨b,FU n gs i b⟩
  · rcases hop with hop | hop<;>rw [hop] at h<;>cases h
 · exact Ep n gs hcl i _ p gp hgp i hip (FU n gs i _)
theorem Least.third (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p q : ℕ) (hpq : p≠q) (hp : Reads gs p i) (hq : Reads gs q i)
  (hc : IsC n gs i b (n+1+p)) : Drop f i b 3 gs.length:=by
 have Ct : ∃x y : Fin (n+1)->Bool,f x≠f y:=by
  obtain ⟨x,y,h⟩:=hnc
  exact ⟨_,_,h⟩
 obtain ⟨J,hJp,hJr,hJrc⟩:=L.next i b hnc p (Dl hp) hc
 have hJq : J≠q:=by
  rintro rfl
  exact L.no_tri Ct p J i hp hq hJr
 exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (Ax b hp) (Ax b hq) hJrc
theorem Least.fourth (L : Least (n+1) f gs o) (i : Fin (n+1)) (b : Bool)
  (hnc : ∃x y : Fin (n+1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
  (p q : ℕ) (hpq : p≠q) (hp : Reads gs p i) (hq : Reads gs q i)
  (hcp : IsC n gs i b (n+1+p)) (hcq : IsC n gs i b (n+1+q)) :
  Drop f i b 4 gs.length:=by
 have Ct : ∃x y : Fin (n+1)->Bool,f x≠f y:=by
  obtain ⟨x,y,h⟩:=hnc
  exact ⟨_,_,h⟩
 obtain ⟨J1,h1p,h1r,h1rc⟩:=L.next i b hnc p (Dl hp) hcp
 obtain ⟨J2,h2q,h2r,h2rc⟩:=L.next i b hnc q (Dl hq) hcq
 have h1q : J1≠q:=by
  rintro rfl
  exact L.no_tri Ct p J1 i hp hq h1r
 have h2p : J2≠p:=by
  rintro rfl
  exact L.no_tri Ct q J2 i hq hp h2r
 by_cases h12 : J1=J2
 ·
  have h2r' : Reads gs J1 (n+1+q):=by rw [h12];exact h2r
  have h2q' : q<J1:=by rw [h12];exact h2q
  obtain ⟨gJ,hgJ,BY⟩:=h1r
  obtain ⟨gJ',hgJ',hinq⟩:=h2r'
  have e : gJ' =gJ:=Dx hgJ' hgJ rfl
  subst e
  have hcJ : IsC n gs i b (n+1+J1):=Ef n gs L.hcl i b J1 gJ' hgJ (fun a ha=>by
   rcases HG (L.hcl J1 gJ' hgJ) (n+1+p) (n+1+q) a BY hinq (by omega) ha
    with e | e
   · rw [e];exact hcp
   · rw [e];exact hcq)
  obtain ⟨K,hKJ,_,hKrc⟩:=L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
  exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
   (Ax b hp) (Ax b hq) h1rc hKrc
 ·
  exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
   (Ax b hp) (Ax b hq) h1rc h2rc
theorem Least.two_readers (L : Least (n+1) f gs o) (i : Fin (n+1))
  (hnc : ∀b : Bool,∃x y : Fin (n+1)->Bool,
   f (Function.update x i b)≠f (Function.update y i b))
  (p q : ℕ) (hpq : p≠q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length:=by
 obtain ⟨gp,hgp,hip⟩:=hp
 obtain ⟨gq,hgq,hiq⟩:=hq
 have hp : Reads gs p i:=⟨gp,hgp,hip⟩
 have hq : Reads gs q i:=⟨gq,hgq,hiq⟩
 have cp:=CW L.hcl i p gp hgp hip
 have cq:=CW L.hcl i q gq hgq hiq
 by_cases hnp : gp.op=GateOp.not
 ·
  exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
   L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
 by_cases hnq : gq.op=GateOp.not
 ·
  exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
   L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
 by_cases hfb : Ab gp=Ab gq
 ·
  cases hc : Ab gp
  ·
   exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
    (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [←hfb,hc]))),
    L.save2 i true (hnc true) p q hpq (Ax true hp) (Ax true hq)⟩)
  ·
   exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (Ax false hp)
    (Ax false hq),L.fourth i true (hnc true) p q hpq hp hq
    (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [←hfb,hc])))⟩)
 ·
  have key : ∀b,Drop f i b 3 gs.length:=by
   intro b
   by_cases hb : b=Ab gp
   · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
   ·
    have hb' : b=Ab gq:=by
     revert hb hfb
     cases b<;>cases Ab gp<;>cases Ab gq<;>simp
    exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
  exact Or.inl ⟨key false,key true⟩
theorem Least.Ek (L : Least (n+1) f gs o) (i : Fin (n+1))
  (hnc : ∀b : Bool,∃x y : Fin (n+1)->Bool,
   f (Function.update x i b)≠f (Function.update y i b))
  (r : ℕ) (g : Gate) (hr : gs[r]? =some g) (hop : g.op=GateOp.not)
  (hin : (i : ℕ)∈g.inputs) (p q : ℕ) (hpq : p≠q) (hp : Reads gs p (n+1+r))
  (hq : Reads gs q (n+1+r)) : Drop f i false 3 gs.length/\Drop f i true 3 gs.length:=by
 have key : ∀b,Drop f i b 3 gs.length:=by
  intro b
  have hc:=CW L.hcl i r g hr hin b (Or.inl hop)
  have hpr:=Bn L.hcl hp
  have hqr:=Bn L.hcl hq
  exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (Ax b ⟨g,hr,hin⟩)
   (Bh hp hc) (Bh hq hc)
 exact ⟨key false,key true⟩
end ReadersPatCases2
end Helpers.Readers
end ReadersPatModule
section ReadersFunnelModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
theorem LA {m : ℕ} (x : Fin m->Bool) {p q : Fin m} (h : p≠q) (a b : Bool) :
  set2 x p a q b p=a:=by
 simp [set2,Function.update_of_ne h]
theorem LB {m : ℕ} (x : Fin m->Bool) (p q : Fin m) (a b : Bool) :
  set2 x p a q b q=b:=by
 simp [set2]
theorem Ix {m : ℕ} (x : Fin m->Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i≠p)
  (hq : i≠q) : set2 x p a q b i=x i:=by
 simp [set2,Function.update_of_ne hp,Function.update_of_ne hq]
section ReadersFunnelCases1
variable {n : ℕ} {f : (Fin (n+1)->Bool)->Bool} {gs : List Gate} {o : ℕ}
end ReadersFunnelCases1
end Helpers.Readers
end ReadersFunnelModule
section ReadersExportModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
end Helpers.Readers
end ReadersExportModule
section EdgeFnPlanModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
def rd (N p a w : ℕ) : ℕ:=if w<N+p then w else if w=N+p then a else w-1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate:=
 gs.take p ++(gs.drop (p+1)).map fun g=>⟨g.op,g.inputs.map (rd N p a)⟩
def EM (N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) (j : ℕ) : Prop:=
 ∃g,gs[j]? =some g/\(g.op=GateOp.not\/
  (g.op=GateOp.or/\ ∀x : Fin N->Bool,vl gs x (N+j)=true->F x=true))
def BK (N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) (t : ℕ) : Prop:=
 t<=gs.length/\ ∀j,gs.length<=j+t->j<gs.length->EM N F gs j
def GT : Prop:=
 ∀(N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
  Least N F gs o->(∃x y : Fin N->Bool,F x≠F y)->
  gs[p]? =some g->g.op=GateOp.or->(g.inputs=[l,h]\/g.inputs=[h,l])->
  (∀x : Fin N->Bool,vl gs x h=true->F x=true)->
  Least N F (rdel N p l gs ++[⟨GateOp.or,[rd N p l o,h]⟩]) (N+(gs.length-1))/\
  (¬ EM N F gs p-> ∀t,BK N F gs t->
   BK N F (rdel N p l gs ++[⟨GateOp.or,[rd N p l o,h]⟩]) (t+1))
def Fk : Prop:=
 ∀(N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
  Least N F gs o->(∃x y : Fin N->Bool,F x≠F y)->p<p' ->
  gs[p]? =some g->g.op=GateOp.and->(g.inputs=[l,h]\/g.inputs=[h,l])->
  gs[p']? =some g' ->g'.op=GateOp.and->(g'.inputs=[q,h]\/g'.inputs=[h,q])->
  (∀x : Fin N->Bool,vl gs x h=false->F x=true)->
  ∃(gs' : List Gate) (o' : ℕ),Least N F gs' o' /\
   ∀t,BK N F gs t->BK N F gs' (t+2)
def GS : Prop:=
 ∀(N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
  AO N gs->(∀x : Fin N->Bool,vl gs x o=F x)->(∃x y : Fin N->Bool,F x≠F y)->
  (∀x : Fin N->Bool,vl gs x h=false->F x=true)->
  (∀t∈T,Reads gs t h\/ ∃(r : ℕ) (g : Gate),gs[r]? =some g/\
   (g.op=GateOp.or\/g.op=GateOp.not)/\Reads gs r h/\Reads gs t (N+r))->
  ∃(gs' : List Gate) (o' : ℕ),AO N gs' /\(∀x : Fin N->Bool,vl gs' x o' =F x)/\
   gs'.length+T.card<=gs.length+2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N->Bool) : Fin N->Bool:=
 fun i=>if i∈D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N->Bool)->Bool) (D : Finset (Fin N)) : Prop where
 nc : ∀y∈D,∀b : Bool,∃x x' : Fin N->Bool,
  F (Function.update x y b)≠F (Function.update x' y b)
 nf : ∀y∈D,∀y' ∈D,y≠y' -> ¬ PairFunnel F y y'
 win : ∀y∈D,∀x : Fin N->Bool,F (zeroOn D x)=false->
  ∃x' : Fin N->Bool,(∀i,i∉D->x' i=x i)/\x' y=false/\F x' =false/\
   F (Function.update x' y true)=true
 mono : ∀x : Fin N->Bool,F (zeroOn D x)=true->F x=true
 zero : F (fun _=>false)=false
def HI (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop:=
 l=(y : ℕ)\/ ∃pn,l=N+pn/\gs[pn]? =some ⟨GateOp.not,[(y : ℕ)]⟩
def Jf {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop:=
 ∀y∈D,y∉(AK gs (AF N)).getD h ∅
def Br {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop:=
 (∀y∈D,∀p q : ℕ,Reads gs p (y : ℕ)->Reads gs q (y : ℕ)->p=q)/\
 (∀y∈D,∀pn : ℕ,gs[pn]? =some ⟨GateOp.not,[(y : ℕ)]⟩->
  ∀p q : ℕ,Reads gs p (N+pn)->Reads gs q (N+pn)->p=q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
  (l h : ℕ) : Prop:=
 gs[p]? =some g/\(g.op=GateOp.and\/g.op=GateOp.or)/\
  (g.inputs=[l,h]\/g.inputs=[h,l])/\y∈D/\HI N gs y l/\Jf D gs h
def Fj : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (D : Finset (Fin (n+1))) (gs : List Gate)
  (o : ℕ),DeepHyp F D->D.Nonempty->Least (n+1) F gs o->Br D gs->
  ∃(p : ℕ) (g : Gate) (y : Fin (n+1)) (l h : ℕ),Front D gs p g y l h/\o≠n+1+p
def Fx : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (D : Finset (Fin (n+1))) (gs : List Gate)
  (o p : ℕ) (g : Gate) (y : Fin (n+1)) (l h : ℕ),
  DeepHyp F D->Least (n+1) F gs o->Br D gs->Front D gs p g y l h->
  (g.op=GateOp.or-> ∀x : Fin (n+1)->Bool,vl gs x h=true->F x=true)/\
  (g.op=GateOp.and->
   (∀x : Fin (n+1)->Bool,vl gs x h=false->F x=true)/\n+1<=h)
def HL : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (D : Finset (Fin (n+1))) (gs : List Gate)
  (o p : ℕ) (g : Gate) (y : Fin (n+1)) (l h : ℕ),
  DeepHyp F D->Least (n+1) F gs o->Br D gs->Front D gs p g y l h->
  g.op=GateOp.and->(∃r,r≠p/\Reads gs r h)->
  ∃(r : ℕ) (g' : Gate) (q : ℕ),r≠p/\gs[r]? =some g' /\g'.op=GateOp.and/\
   (g'.inputs=[q,h]\/g'.inputs=[h,q])/\
   ∀t,Reads gs t h->t=p\/t=r
def HJ : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
  (y : Fin (n+1)),
  Least (n+1) F gs o->
  (∀b : Bool,∃x x' : Fin (n+1)->Bool,
   F (Function.update x y b)≠F (Function.update x' y b))->
  Dep F y->gs[p]? =some g->g.op=GateOp.and->
  (g.inputs=[l,n+1+ph]\/g.inputs=[n+1+ph,l])->HI (n+1) gs y l->
  ph<gs.length->(∀t,Reads gs t (n+1+ph)->t=p)->
  o≠n+1+p->o≠n+1+ph->
  (l=(y : ℕ)->Drop F y false 3 gs.length)/\
  (l≠(y : ℕ)->Drop F y true 4 gs.length)
def HK : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (D : Finset (Fin (n+1))) (s : ℕ),
  DeepHyp F D->D.Nonempty->HasCircuitSize (n+1) F s->
  ∃(gs : List Gate) (o : ℕ),Least (n+1) F gs o/\gs.length<=s/\
   (¬ Br D gs\/
    ∃(p : ℕ) (g : Gate) (y : Fin (n+1)) (l h : ℕ),Front D gs p g y l h/\
     g.op=GateOp.and/\n+1<=h/\o≠n+1+p/\ ∀t,Reads gs t h->t=p)
def Hx : Prop:=
 ∀(n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (D : Finset (Fin (n+1))) (s : ℕ),
  DeepHyp F D->D.Nonempty->HasCircuitSize (n+1) F s->
  ∃y∈D,
   (∃s' : ℕ,s' +3<=s/\
    HasCircuitSize (n+1) (fun x=>F (Function.update x y false)) s')\/
   (∃s' : ℕ,s' +4<=s/\
    HasCircuitSize (n+1) (fun x=>F (Function.update x y true)) s')
end EdgeFn
end EdgeFnPlanModule
section EdgeFnModelModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem CB (N p a : ℕ) (gs : List Gate) (hp : p<gs.length) :
  (rdel N p a gs).length+1=gs.length:=by
 simp [rdel];omega
theorem Df (N p a : ℕ) (gs : List Gate) (hp : p<gs.length) (j : ℕ) (hj : j<p) :
  (rdel N p a gs)[j]? =gs[j]? :=by
 unfold rdel
 rw [List.getElem?_append_left (by simp;omega),List.getElem?_take_of_lt hj]
theorem De (N p a : ℕ) (gs : List Gate) (hp : p<gs.length) (j : ℕ) (hj : p<=j) :
  (rdel N p a gs)[j]? =
   (gs[j+1]?).map fun g=>(⟨g.op,g.inputs.map (rd N p a)⟩ : Gate):=by
 unfold rdel
 rw [List.getElem?_append_right (by simp;omega)]
 simp only [List.length_take,List.getElem?_map,List.getElem?_drop]
 congr 2
 omega
theorem Bo {N : ℕ} (gs gs' : List Gate) (x : Fin N->Bool) (w : ℕ)
  (hw : w<N+gs.length) : vl (gs ++gs') x w=vl gs x w:=by
 unfold vl
 rw [Aj,Ar _ _ w (by rw [AW];simp;omega)]
theorem rd_lt (N p a w : ℕ) (hw : w<N+p) : rd N p a w=w:=by
 simp [rd,hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N+p)=a:=by
 simp [rd]
theorem KD (N p a w : ℕ) (hw : N+p<w) : rd N p a w=w-1:=by
 unfold rd
 split_ifs<;>omega
theorem CX (N p a : ℕ) (gs : List Gate) (hcl : AO N gs) (hp : p<gs.length)
  (ha : a<N+p) : AO N (rdel N p a gs):=by
 intro j g hj
 by_cases hjp : j<p
 ·
  rw [Df N p a gs hp j hjp] at hj
  exact hcl j g hj
 ·
  rw [De N p a gs hp j (by omega)] at hj
  obtain ⟨g0,hg0,rfl⟩:=Option.map_eq_some_iff.1 hj
  have hc:=hcl (j+1) g0 hg0
  have Gu : ∀i,i<N+(j+1)->rd N p a i<N+j:=by
   intro i hi
   unfold rd
   split_ifs<;>omega
  rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
  · exact Or.inl ⟨h1,rd N p a i,Gu i hi,by simp [h2]⟩
  · exact Or.inr ⟨h1,rd N p a i,rd N p a k,Gu i hi,Gu k hk,by simp [h2]⟩
theorem As (N p a : ℕ) (gs : List Gate) (hcl : AO N gs) (hp : p<gs.length)
  (ha : a<N+p) (x : Fin N->Bool) :
  ∀w : ℕ,w<N+p->vl (rdel N p a gs) x w=vl gs x w:=by
 have Bk :=CX N p a gs hcl hp ha
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  intro hw
  by_cases hwN : w<N
  · rw [Ad _ x w hwN,Ad _ x w hwN]
  ·
   obtain ⟨j,rfl⟩ : ∃j,w=N+j:=⟨w-N,by omega⟩
   have hj : j<p:=by omega
   obtain ⟨g,hg⟩ : ∃g,gs[j]? =some g:=⟨gs[j],List.getElem?_eq_getElem (by omega)⟩
   have hg' : (rdel N p a gs)[j]? =some g:=by rw [Df N p a gs hp j hj,hg]
   rw [Ai _ Bk x j g hg',Ai _ hcl x j g hg]
   congr 1
   apply List.map_congr_left
   intro i hi
   exact ih i ((hcl j g hg).lt i hi) (by have:=(hcl j g hg).lt i hi;omega)
theorem EK (N p a : ℕ) (gs : List Gate) (hcl : AO N gs) (hp : p<gs.length)
  (ha : a<N+p) (x : Fin N->Bool) (hx : vl gs x (N+p)=vl gs x a) :
  ∀w : ℕ,vl (rdel N p a gs) x (rd N p a w)=vl gs x w:=by
 have Bk :=CX N p a gs hcl hp ha
 have AM:=CB N p a gs hp
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  rcases lt_trichotomy w (N+p) with hw | rfl | hw
  ·
   rw [rd_lt N p a w hw]
   exact As N p a gs hcl hp ha x w hw
  ·
   rw [rd_eq,hx]
   exact As N p a gs hcl hp ha x a ha
  ·
   rw [KD N p a w hw]
   obtain ⟨j,rfl⟩ : ∃j,w=N+(j+1):=⟨w-N-1,by omega⟩
   have e : N+(j+1)-1=N+j:=by omega
   rw [e]
   by_cases hjl : j+1<gs.length
   ·
    obtain ⟨g,hg⟩ : ∃g,gs[j+1]? =some g:=⟨gs[j+1],List.getElem?_eq_getElem hjl⟩
    have hg' : (rdel N p a gs)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
     rw [De N p a gs hp j (by omega),hg];rfl
    rw [Ai _ Bk x j _ hg',Ai _ hcl x (j+1) g hg]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact ih i ((hcl (j+1) g hg).lt i hi)
   · rw [Av _ x _ (by omega),Av _ x _ (by omega)]
theorem BK.zero (N : ℕ) (F : (Fin N->Bool)->Bool) (gs : List Gate) : BK N F gs 0:=
 ⟨Nat.zero_le _,fun j h1 h2=>absurd h2 (by omega)⟩
theorem BK.mono {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {t t' : ℕ}
  (h : BK N F gs t) (ht : t' <=t) : BK N F gs t' :=
 ⟨le_trans ht h.1,fun j h1 h2=>h.2 j (by omega) h2⟩
theorem BK.le {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {t : ℕ}
 (h : BK N F gs t) : t<=gs.length:=h.1
theorem BK.lt_of_not {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {t p : ℕ}
  (h : BK N F gs t) (hp : p<gs.length) (hn : ¬ EM N F gs p) : p+t<gs.length:=by
 by_contra hc
 exact hn (h.2 p (by omega) hp)
theorem CF (N : ℕ) (F : (Fin N->Bool)->Bool) (gs new : List Gate) (p a t : ℕ)
  (S : (Fin N->Bool)->Prop) (hcl : AO N gs) (hp : p<gs.length) (ha : a<N+p)
  (ht : BK N F gs t) (hpt : p+t<gs.length)
  (hS : ∀x,S x->vl gs x (N+p)=vl gs x a) (hF : ∀x,¬ S x->F x=true)
  (CD : ∀i,i<new.length->EM N F (rdel N p a gs ++new) (gs.length-1+i)) :
  BK N F (rdel N p a gs ++new) (t+new.length):=by
 have AM:=CB N p a gs hp
 have hl' : (rdel N p a gs ++new).length=gs.length-1+new.length:=by
  simp;omega
 refine ⟨by rw [hl'];omega,?_⟩
 intro j h1 h2
 rw [hl'] at h1 h2
 by_cases hj : gs.length-1<=j
 ·
  have:=CD (j-(gs.length-1)) (by omega)
  rwa [show gs.length-1+(j-(gs.length-1))=j by omega] at this
 ·
  have hok:=ht.2 (j+1) (by omega) (by omega)
  obtain ⟨g,hg,hop⟩:=hok
  have hj' : (rdel N p a gs ++new)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
   rw [List.getElem?_append_left (by omega),De N p a gs hp j (by omega),hg];rfl
  refine ⟨_,hj',?_⟩
  rcases hop with hop | ⟨hop,EA⟩
  · exact Or.inl hop
  ·
   refine Or.inr ⟨hop,fun x hx=> ?_⟩
   by_cases hSx : S x
   ·
    apply EA x
    rw [←EK N p a gs hcl hp ha x (hS x hSx) (N+(j+1)),
     KD N p a _ (by omega),show N+(j+1)-1=N+j by omega,
     ←Bo (rdel N p a gs) new x (N+j) (by omega)]
    exact hx
   · exact hF x hSx
theorem Gj {N : ℕ} {F : (Fin N->Bool)->Bool} {gs gs0 : List Gate} {o o0 : ℕ}
  (h0 : Least N F gs0 o0) (hcl : AO N gs) (hev : ∀x,vl gs x o=F x)
  (hle : gs.length<=gs0.length) : Least N F gs o:=
 ⟨hcl,hev,fun gs' o' hc he=>le_trans hle (h0.Cx gs' o' hc he)⟩
end EdgeFn
end EdgeFnModelModule
section EdgeFnExtModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem Er {N : ℕ} {F : (Fin N->Bool)->Bool} {D : Finset (Fin N)}
  (hD : DeepHyp F D) (hne : D.Nonempty) : ∃x y : Fin N->Bool,F x≠F y:=by
 obtain ⟨y,hy⟩:=hne
 obtain ⟨x,x',h⟩:=hD.nc y hy false
 exact ⟨_,_,h⟩
theorem GW {N : ℕ} {F : (Fin N->Bool)->Bool} {D : Finset (Fin N)}
  (hD : DeepHyp F D) {y : Fin N} (hy : y∈D) : Dep F y:=by
 have h0 : F (zeroOn D (fun _=>false))=false:=by
  have : zeroOn D (fun _ : Fin N=>false)=fun _=>false:=by
   funext i;simp [zeroOn]
  rw [this];exact hD.zero
 obtain ⟨x',-,hx'y,hF,hF'⟩:=hD.win y hy _ h0
 refine ⟨x',?_⟩
 rw [hx'y,hF,show (!false)=true from rfl,hF']
 simp
theorem Fu {N : ℕ} {F : (Fin N->Bool)->Bool} {gs gs' : List Gate} {o o' : ℕ}
  (L : Least N F gs o) (L' : Least N F gs' o') : gs.length=gs'.length:=
 le_antisymm (L.Cx gs' o' L'.hcl L'.hev) (L'.Cx gs o L.hcl L.hev)
theorem LD {N : ℕ} (gs : List Gate) (hcl : AO N gs) (x : Fin N->Bool) (p l h : ℕ)
  (g : Gate) (hg : gs[p]? =some g) (hin : g.inputs=[l,h]\/g.inputs=[h,l]) :
  (g.op=GateOp.or->vl gs x (N+p)=(vl gs x l||vl gs x h))/\
  (g.op=GateOp.and->vl gs x (N+p)=(vl gs x l&&vl gs x h)):=by
 rw [Ai gs hcl x p g hg]
 constructor<;>intro hop<;>rw [hop]<;>
  rcases hin with e | e<;>rw [e]<;>simp [GateOp.eval,Bool.or_comm,Bool.and_comm]
theorem Fg {n : ℕ} {F : (Fin (n+1)->Bool)->Bool} {D : Finset (Fin (n+1))}
  {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n+1)} {l h : ℕ}
  (hD : DeepHyp F D) (L : Least (n+1) F gs o) (hf : Front D gs p g y l h)
  (hop : g.op=GateOp.or) : ¬ EM (n+1) F gs p:=by
 obtain ⟨hg,-,hin,hy,GF,-⟩:=hf
 rintro ⟨g',hg',Fb | ⟨-,EA⟩⟩
 · rw [hg] at hg';cases hg';rw [hop] at Fb;cases Fb
 ·
  rw [hg] at hg';cases hg'
  have key : ∀b : Bool,(∀x : Fin (n+1)->Bool,x y=b->vl gs x l=true)->False:=by
   intro b hb
   obtain ⟨x,x',hne⟩:=hD.nc y hy b
   have : ∀z : Fin (n+1)->Bool,F (Function.update z y b)=true:=by
    intro z
    apply EA
    rw [(LD gs L.hcl _ p l h g hg hin).1 hop,hb _ (by simp)]
    rfl
   exact hne (by rw [this,this])
  rcases GF with rfl | ⟨pn,rfl,hpn⟩
  ·
   apply key true
   intro x hx
   rw [Ad gs x y y.isLt]
   simpa using hx
  ·
   apply key false
   intro x hx
   rw [Cm gs L.hcl x pn _ hpn y rfl rfl,Ad gs x y y.isLt]
   simpa using hx
theorem Jc (hLift : GT) (hX : Fk) (hFront : Fj) (hWin : Fx)
  (hTwo : HL) : HK:=by
 classical
 intro n F D s hD hne hs
 have hnc:=Er hD hne
 obtain ⟨gs0,o0,L0,hl0⟩:=Fz (n+1) F s hnc hs
 let P : ℕ->Prop:=fun t=> ∃(gs : List Gate) (o : ℕ),Least (n+1) F gs o/\
  BK (n+1) F gs t
 have hP0 : P 0:=⟨gs0,o0,L0,BK.zero _ _ _⟩
 have EQ : ∀t,P t->t<=gs0.length:=by
  rintro t ⟨gs,o,L,ht⟩
  exact (Fu L L0) ▸ ht.le
 set M:=Nat.findGreatest P gs0.length with hM
 obtain ⟨gs,o,L,ht⟩ : P M:=Nat.findGreatest_spec (Nat.zero_le _) hP0
 have Lp : ∀t,P t->t<=M:=fun t h=>Nat.le_findGreatest (EQ t h) h
 refine ⟨gs,o,L,by rw [Fu L L0];exact hl0,?_⟩
 by_contra hstop
 push Not at hstop
 obtain ⟨EF,Kq⟩:=hstop
 obtain ⟨p,g,y,l,h,hf,hop⟩:=hFront n F D gs o hD hne L EF
 have hw:=hWin n F D gs o p g y l h hD L EF hf
 obtain ⟨hg,hor,hin,-,-,-⟩:=id hf
 rcases hor with Dm | hor
 ·
  obtain ⟨EA,hhN⟩:=hw.2 Dm
  obtain ⟨t,htr,htp⟩:=Kq p g y l h hf Dm hhN hop
  obtain ⟨r,g',q,hrp,hg',Ji,Gc,-⟩:=
   hTwo n F D gs o p g y l h hD L EF hf Dm ⟨t,htp,htr⟩
  obtain ⟨gs',o',L',ht'⟩ : P (M+2):=by
   rcases lt_or_gt_of_ne hrp with hlt | hlt
   ·
    obtain ⟨gs',o',L',ht'⟩:=
     hX (n+1) F gs o r p q l h g' g L hnc hlt hg' Ji Gc hg Dm hin EA
    exact ⟨gs',o',L',ht' M ht⟩
   ·
    obtain ⟨gs',o',L',ht'⟩:=
     hX (n+1) F gs o p r l q h g g' L hnc hlt hg Dm hin hg' Ji Gc EA
    exact ⟨gs',o',L',ht' M ht⟩
  have:=Lp _ ⟨gs',o',L',ht'⟩
  omega
 ·
  have EA:=hw.1 hor
  obtain ⟨L',ht'⟩:=hLift (n+1) F gs o p l h g L hnc hg hor hin EA
  have:=Lp _ ⟨_,_,L',ht' (Fg hD L hf hor) M ht⟩
  omega
theorem LC (hAnd : HJ) (hExt : HK) : Hx:=by
 intro n F D s hD hne hs
 have hnc:=Er hD hne
 obtain ⟨gs,o,L,hls,KQ⟩:=hExt n F D s hD hne hs
 rcases KQ with EF | ⟨p,g,y,l,h,hf,Dm,hhN,hop,Lu⟩
 ·
  simp only [Br,not_and_or] at EF
  push Not at EF
  rcases EF with ⟨y,hy,p,q,hp,hq,hpq⟩ | ⟨y,hy,pn,hpn,p,q,hp,hq,hpq⟩
  ·
   refine ⟨y,hy,?_⟩
   rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
    ⟨h3,-⟩ | ⟨h4,-⟩ | ⟨-,h4⟩
   · exact Or.inl (h3.mono le_rfl hls)
   · exact Or.inl (h4.mono (by omega) hls)
   · exact Or.inr (h4.mono le_rfl hls)
  ·
   refine ⟨y,hy,Or.inl ?_⟩
   exact (L.Ek y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
    le_rfl hls
 ·
  obtain ⟨hg,-,hin,hy,GF,HP⟩:=hf
  refine ⟨y,hy,?_⟩
  have hrd : Reads gs p h:=⟨g,hg,by rcases hin with e | e<;>rw [e]<;>simp⟩
  have hhlt:=Bn L.hcl hrd
  have Fc:=Dl hrd
  have Ay:=GW hD hy
  have hoh : o≠h:=by
   rintro rfl
   obtain ⟨x,hx⟩:=Ay
   apply hx
   rw [←L.hev,←L.hev]
   exact (BA (Function.update x y (!x y)) x gs _ _ _
    (BR _ _)).2.2 o (by
     intro k hk
     have : k≠y:=fun e=>HP y hy (e ▸ hk)
     simp [Function.update_of_ne this])
  obtain ⟨ph,rfl⟩ : ∃ph,h=n+1+ph:=⟨h-(n+1),by omega⟩
  have hA:=hAnd n F gs o p ph l g y L (hD.nc y hy) Ay hg Dm hin GF (by omega)
   Lu hop hoh
  by_cases hl : l=(y : ℕ)
  · exact Or.inl ((hA.1 hl).mono le_rfl hls)
  · exact Or.inr ((hA.2 hl).mono le_rfl hls)
end EdgeFn
end EdgeFnExtModule
section TableSearchModule
namespace Helpers.TableSearch
open PEqualNP.CircuitLowerBounds
def cands (M : ℕ) (S : List ℕ) : List ℕ:=
 M :: 0 :: ((0 :: S).map (fun a=>M^^^a) ++(0 :: S) ++
  ((0 :: S).flatMap fun a=>(0 :: S).map fun b=>a &&&b) ++
  ((0 :: S).flatMap fun a=>(0 :: S).map fun b=>a |||b))
def nub : List ℕ->List ℕ
 | []=>[]
 | a :: l=>if (nub l).contains a then nub l else a :: nub l
def next (M : ℕ) (S : List ℕ) : List ℕ:=
 nub ((cands M S).filter fun t=> !(S.contains t))
end Helpers.TableSearch
end TableSearchModule
section ExchangeDraftModule
namespace Exchange
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end Exchange
end ExchangeDraftModule
section ExchangeElimModule
namespace Exchange
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
theorem GX (n : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  ∃t : List Gate,(elim n gs acc).2=acc.2 ++t:=by
 induction gs with
 | nil=>intro acc;exact ⟨[],by simp [elim]⟩
 | cons g gs ih=>
  intro acc
  obtain ⟨t,ht⟩:=ih (AG n acc g)
  refine ⟨(AL g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList ++t,?_⟩
  have h3 : elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
  rw [h3,ht]
  simp [AG]
theorem Do (n k : ℕ) (gs : List Gate) : ∀acc : List Stat × List Gate,
  (∀g∈gs,NOk g)->k<acc.1.length->
  (∃c,acc.1.getD k (Stat.const false)=Stat.const c)->
  (elim n gs acc).2.length+gs.countP (fun g=>g.inputs.contains k)
   <=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _;simp [elim]
 | cons g gs ih=>
  intro acc hok hk hc
  have h3 : elim n (g :: gs) acc=elim n gs (AG n acc g):=rfl
  rw [h3,List.length_cons,List.countP_cons]
  have h1:=ih (AG n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
   (by simp [AG];omega)
   (by
    obtain ⟨c,hc⟩:=hc
    refine ⟨c,?_⟩
    simp only [AG]
    rw [AT _ _ _ _ (by omega)];exact hc)
  by_cases hkg : k∈g.inputs
  ·
   obtain ⟨c,hc⟩:=hc
   have BW:=hok g List.mem_cons_self
   have EE : (AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
    apply CY
    · exact BW.1.1
    · simpa using BW.1.2
    · intro h;simpa using BW.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
   have h2 : (AG n acc g).2.length=acc.2.length:=by
    show (acc.2 ++(AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
    rw [EE];simp
   have hct : g.inputs.contains k=true:=by simpa using hkg
   simp only [hct,↓reduceIte]
   omega
  ·
   have h2 : (AG n acc g).2.length<=acc.2.length+1:=by
    simp only [AG,List.length_append]
    have:=BT (AL g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
    omega
   have hct : g.inputs.contains k=false:=by simpa using hkg
   simp only [hct,Bool.false_eq_true,↓reduceIte]
   omega
def Be (m h : ℕ) : List Stat:=
 (List.range m).map fun i=>if i=h then Stat.const true else Stat.wire i
theorem DR (m h i : ℕ) :
  (Be m h).getD i (Stat.const false)=
   if i<m then (if i=h then Stat.const true else Stat.wire i) else Stat.const false:=by
 unfold Be
 by_cases hi : i<m
 · simp [hi]
 · rw [List.getD_eq_default _ _ (by simp;omega)];simp [hi]
theorem Ft (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length=n)
  (hh : (AA pre y).getD h false=true) :
  Inv n y (AA pre y) (Be (n+pre.length) h,pre):=by
 have lw : (AA pre y).length=n+pre.length:=by rw [AW,hy]
 refine ⟨by simp [Be,lw],?_⟩
 intro i
 rw [DR]
 by_cases hi : i<n+pre.length
 ·
  by_cases hih : i=h
  · subst hih;simp only [hi,ite_true];exact ⟨trivial,hh.symm⟩
  · simp only [hi,hih,ite_true,ite_false];exact ⟨hi,rfl⟩
 ·
  simp only [hi,ite_false]
  exact ⟨trivial,by rw [List.getD_eq_default _ _ (by omega)];rfl⟩
end Exchange
end ExchangeElimModule
section EdgeFnExchModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem DC (m h : ℕ) : (Exchange.Be m h).length=m:=by
 simp [Exchange.Be]
theorem Eg (N k : ℕ) (gs : List Gate) (hcl : AO N gs) :
  AO N (gs.take k):=by
 intro p g hp
 rw [List.getElem?_take] at hp
 by_cases hpk : p<k
 · rw [if_pos hpk] at hp;exact hcl p g hp
 · rw [if_neg hpk] at hp;cases hp
theorem Dv (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
  (hok : ∀g∈post,NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? =some g)
  (hop : g.op=GateOp.or\/g.op=GateOp.not) (hh : h∈g.inputs) (hlt : h<acc.1.length)
  (hst : acc.1.getD h (Stat.const false)=Stat.const true) :
  ∃c,(elim N post acc).1.getD (acc.1.length+q) (Stat.const false)=Stat.const c:=by
 obtain ⟨pre,post',rfl,rfl⟩:=Ca post q g hq
 rw [Ba N pre g post' acc _ _ (le_refl _)]
 have Dr : NOk g:=hok g (by simp)
 have hl : (elim N pre acc).1.length=acc.1.length+pre.length:=BS N pre acc
 simp only [AG]
 rw [Af _ _ _ _ hl]
 apply Dh _ _ _ Dr.1.1 (by simpa using Dr.1.2)
  (fun h' =>by simpa using Dr.2 h') true
 · intro h';rcases hop with h2 | h2<;>rw [h2] at h'<;>cases h'
 · intro _;rfl
 ·
  refine List.mem_map.2 ⟨h,hh,?_⟩
  rw [Bg N h _ pre acc hlt];exact hst
theorem Iy : GS:=by
 intro N F gs o h T hcl hev hnc Am hT
 have hyl : ∀x : Fin N->Bool,(List.ofFn x).length=N:=by simp
 have Js : ¬ ∀x : Fin N->Bool,F x=true:=by
  intro hT'
  obtain ⟨x,y,hxy⟩:=hnc
  exact hxy (by rw [hT' x,hT' y])
 have hex : ∃x0 : Fin N->Bool,vl gs x0 h=true:=by
  by_contra hne
  push Not at hne
  exact Js fun x=>Am x (by simpa using hne x)
 obtain ⟨x0,hx0⟩:=hex
 have hhs : h<N+gs.length:=by
  by_contra hlt
  rw [Av gs x0 h (by omega)] at hx0
  cases hx0
 set k:=h+1-N with hk
 have hks : k<=gs.length:=by omega
 have hhk : h<N+k:=by omega
 set pre:=gs.take k with Ie
 set post:=gs.drop k with Hb
 have EZ : pre.length=k:=by simp [Ie];omega
 have hlpost : post.length=gs.length-k:=by simp [Hb]
 have BW : ∀g∈gs,NOk g:=Bs N gs hcl
 have ED : ∀g∈post,NOk g:=fun g hg=>BW g (List.mem_of_mem_drop hg)
 have IB : AO N pre:=Eg N k gs hcl
 have hwg : ∀y : List Bool,AA gs y=AA post (AA pre y):=by
  intro y
  rw [←Aj,Ie,Hb,List.take_append_drop]
 have hwh : ∀x : Fin N->Bool,vl gs x h=(AA pre (List.ofFn x)).getD h false:=by
  intro x
  show (AA gs (List.ofFn x)).getD h false=_
  rw [hwg,Ar _ _ _ (by rw [AW,hyl,EZ];exact hhk)]
 set acc0 : List Stat × List Gate:=(Exchange.Be (N+pre.length) h,pre) with Cq
 have hl0 : acc0.1.length=N+k:=by
  rw [Cq,DC,EZ]
 set acc:=elim N post acc0 with Cc
 have Bp : ∀x : Fin N->Bool,vl gs x h=true->
   Inv N (List.ofFn x) (AA gs (List.ofFn x)) acc:=by
  intro x hx
  rw [hwg,Cc]
  exact Bm N _ (hyl x) post _ _ (fun g hg=>(ED g hg).1)
   (Exchange.Ft N h pre _ (hyl x) (by rw [←hwh];exact hx))
 obtain ⟨tl,htl⟩:=Exchange.GX N post acc0
 rw [←Cc] at htl
 have hLk : acc.2.length=k+tl.length:=by rw [htl];simp [Cq,EZ]
 have KV : AO N acc.2:=
  CN N (List.ofFn x0) (hyl x0) post _ _ (fun g hg=>(ED g hg).1)
   (Exchange.Ft N h pre _ (hyl x0) (by rw [←hwh];exact hx0)) IB
 have Jy : acc0.1.getD h (Stat.const false)=Stat.const true:=by
  rw [Cq,Exchange.DR];simp [EZ,hhk]
 have hsth : acc.1.getD h (Stat.const false)=Stat.const true:=by
  rw [Cc,Bg N h _ post acc0 (by omega)];exact Jy
 have hTk : ∀t∈T,k<=t:=by
  intro t ht
  rcases hT t ht with hr | ⟨r,g,_,_,hrh,htr⟩
  · have:=Bn hcl hr;omega
  · have:=Bn hcl hrh;have:=Bn hcl htr;omega
 have GC:=Helpers.Do N acc0 post ED (T.image fun t=>t-k) (by
  intro p hp
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.1 hp
  have htk:=hTk t ht
  have hpt : post[t-k]? =gs[t]? :=by
   rw [Hb,List.getElem?_drop];congr 1;omega
  rcases hT t ht with ⟨g,hg,hhg⟩ | ⟨r,g',hg',hop,hrh,⟨g,hg,hrg⟩⟩
  ·
   refine ⟨g,by rw [hpt];exact hg,h,hhg,?_,true,?_⟩
   · have:=(hcl t g hg).lt h hhg;omega
   · rw [←Cc];exact hsth
  ·
   refine ⟨g,by rw [hpt];exact hg,N+r,hrg,?_,?_⟩
   · have:=(hcl t g hg).lt _ hrg;omega
   ·
    have hrk : k<=r:=by have:=Bn hcl hrh;omega
    obtain ⟨g'',Lc,Lg⟩:=hrh
    rw [hg'] at Lc
    cases Lc
    have hpr : post[r-k]? =some g' :=by
     rw [Hb,List.getElem?_drop]
     have e : k+(r-k)=r:=by omega
     rw [e];exact hg'
    obtain ⟨c,hc⟩:=Dv N post acc0 ED h (r-k) g' hpr hop Lg
     (by omega) Jy
    refine ⟨c,?_⟩
    have e : acc0.1.length+(r-k)=N+r:=by omega
    rw [e] at hc;exact hc)
 have Fo : (T.image fun t=>t-k).card=T.card:=by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have:=hTk a ha;have:=hTk b hb
  simp only at hab;omega
 rw [Fo,←Cc] at GC
 have hsize : acc.2.length+T.card<=gs.length:=by
  have : acc0.2.length=k:=by simp [Cq,EZ]
  omega
 have hwhA : ∀x : Fin N->Bool,(AA acc.2 (List.ofFn x)).getD h false=vl gs x h:=by
  intro x
  rw [htl,Aj,hwh,Ar _ _ _ (by
   rw [AW,hyl];simp [Cq,EZ];exact hhk)]
 have Ae : ∀x : Fin N->Bool,vl gs x h=true->
   (acc.1.getD o (Stat.const false)).val (AA acc.2 (List.ofFn x))=F x:=by
  intro x hx
  rw [((Bp x hx).2 o).2,←hev x];rfl
 have HE : (acc.1.getD o (Stat.const false)).Valid (N+acc.2.length):=
  ((Bp x0 hx0).2 o).1
 cases hst : acc.1.getD o (Stat.const false) with
 | const c=>
  cases c with
  | true=>
   exfalso
   apply Js
   intro x
   by_cases hx : vl gs x h=true
   · rw [←Ae x hx,hst];rfl
   · exact Am x (by simpa using hx)
  | false=>
   refine ⟨pre ++[⟨GateOp.not,[h]⟩],N+k,?_,?_,?_⟩
   ·
    intro p g hp
    by_cases hlt : p<pre.length
    · rw [List.getElem?_append_left hlt] at hp;exact IB p g hp
    ·
     rw [List.getElem?_append_right (by omega)] at hp
     have hp0 : p-pre.length=0:=by
      by_contra hne
      rw [List.getElem?_singleton,if_neg hne] at hp;cases hp
     rw [hp0,List.getElem?_singleton,if_pos rfl] at hp
     cases hp
     have hpl : p=k:=by omega
     rw [hpl]
     exact Or.inl ⟨rfl,h,by omega,rfl⟩
   ·
    intro x
    show (AA (pre ++[⟨GateOp.not,[h]⟩]) (List.ofFn x)).getD (N+k) false=_
    rw [Aj]
    have hl : (AA pre (List.ofFn x)).length=N+k:=by
     rw [AW,hyl,EZ]
    show ((AA pre (List.ofFn x)) ++[GateOp.not.eval
     ([h].map fun i=>(AA pre (List.ofFn x)).getD i false)]).getD (N+k) false=_
    rw [Af _ _ _ _ hl]
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.headD_cons]
    rw [←hwh]
    by_cases hx : vl gs x h=true
    · rw [hx,←Ae x hx,hst];rfl
    · rw [Am x (by simpa using hx)];simpa using hx
   ·
    simp only [List.length_append,List.length_cons,List.length_nil,EZ]
    omega
 | wire j=>
  rw [hst] at HE
  have hj : j<N+acc.2.length:=HE
  set L:=acc.2.length with hL
  refine ⟨acc.2 ++[⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N+L]⟩],N+L+1,?_,?_,?_⟩
  ·
   intro p g hp
   by_cases hlt : p<L
   · rw [List.getElem?_append_left hlt] at hp;exact KV p g hp
   ·
    rw [List.getElem?_append_right (by omega)] at hp
    by_cases h0 : p-L=0
    ·
     rw [h0] at hp
     simp only [List.getElem?_cons_zero,Option.some.injEq] at hp
     subst hp
     have hpl : p=L:=by omega
     rw [hpl]
     exact Or.inl ⟨rfl,h,by omega,rfl⟩
    ·
     by_cases h1 : p-L=1
     ·
      rw [h1] at hp
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,
       Option.some.injEq] at hp
      subst hp
      have hpl : p=L+1:=by omega
      rw [hpl]
      exact Or.inr ⟨Or.inr rfl,j,N+L,by omega,by omega,rfl⟩
     ·
      obtain ⟨d,hd⟩ : ∃d,p-L=d+2:=⟨p-L-2,by omega⟩
      rw [hd] at hp
      simp at hp
  ·
   intro x
   show (AA (acc.2 ++[⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N+L]⟩])
    (List.ofFn x)).getD (N+L+1) false=_
   rw [Aj]
   set W:=AA acc.2 (List.ofFn x) with hW
   have hl : W.length=N+L:=by rw [hW,AW,hyl]
   set W' :=W ++[GateOp.not.eval ([h].map fun i=>W.getD i false)] with hW'
   have hl' : W'.length=N+L+1:=by simp [hW',hl]
   show (W' ++[GateOp.or.eval ([j,N+L].map fun i=>W'.getD i false)]).getD
    (N+L+1) false=_
   rw [Af _ _ _ _ hl']
   have e1 : W'.getD j false=W.getD j false:=List.getD_append _ _ _ _ (by omega)
   have e2 : W'.getD (N+L) false= !(W.getD h false):=by
    rw [hW',Af _ _ _ _ hl];simp [GateOp.eval]
   simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
    id,Bool.or_false,e1,e2]
   rw [hW,hwhA]
   by_cases hx : vl gs x h=true
   · rw [hx,←Ae x hx,hst];simp [Stat.val]
   ·
    have hx' : vl gs x h=false:=by simpa using hx
    rw [Am x hx',hx'];simp
  ·
   simp only [List.length_append,List.length_cons,List.length_nil]
   omega
end EdgeFn
end EdgeFnExchModule
section EdgeFnLiftModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem GO {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {o : ℕ}
  (hev : ∀x,vl gs x o=F x) (hnc : ∃x y : Fin N->Bool,F x≠F y) :
  o<N+gs.length:=by
 by_contra hc
 obtain ⟨x,y,hxy⟩:=hnc
 apply hxy
 rw [←hev x,←hev y,Av _ x o (by omega),Av _ y o (by omega)]
theorem Iz : GT:=by
 intro N F gs o p l h g hle hnc hg hop hin EA
 have hcl:=hle.hcl
 have hp : p<gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have AM:=CB N p l gs hp
 have ho:=GO hle.hev hnc
 have hlh : l<N+p/\h<N+p:=by
  rcases hcl p g hg with ⟨h1,_⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [hop] at h1;cases h1
  · rcases hin with e | e<;>rw [e] at h2<;>simp at h2<;>omega
 obtain ⟨hl,hh⟩:=hlh
 have hS : ∀x : Fin N->Bool,vl gs x h=false->vl gs x (N+p)=vl gs x l:=by
  intro x hx
  rw [Ai _ hcl x p g hg,hop]
  rcases hin with e | e<;>rw [e]<;>simp [hx,GateOp.eval]
 have hro : rd N p l o<N+(gs.length-1):=by
  unfold rd;split_ifs<;>omega
 set gs2:=rdel N p l gs ++[⟨GateOp.or,[rd N p l o,h]⟩] with Hr
 have Bk :=CX N p l gs hcl hp hl
 have JL : AO N gs2:=by
  intro j g' hj
  by_cases hj' : j<(rdel N p l gs).length
  ·
   rw [Hr,List.getElem?_append_left hj'] at hj
   exact Bk j g' hj
  ·
   rw [Hr,List.getElem?_append_right (by omega)] at hj
   obtain ⟨e1,e2⟩:=List.getElem?_eq_some_iff.1 hj
   simp at e1
   have ej : j=(rdel N p l gs).length:=by omega
   subst ej
   simp at e2
   subst e2
   exact Or.inr ⟨Or.inr rfl,rd N p l o,h,by omega,by omega,rfl⟩
 have HS : (gs2)[gs.length-1]? =some ⟨GateOp.or,[rd N p l o,h]⟩:=by
  rw [Hr,List.getElem?_append_right (by omega)]
  rw [show gs.length-1-(rdel N p l gs).length=0 by omega];rfl
 have Ae : ∀x : Fin N->Bool,vl gs2 x (N+(gs.length-1))=F x:=by
  intro x
  rw [Ai _ JL x _ _ HS]
  have e1 : vl gs2 x (rd N p l o)=vl (rdel N p l gs) x (rd N p l o):=
   Bo _ _ x _ (by omega)
  have e2 : vl gs2 x h=vl gs x h:=by
   rw [Bo _ _ x _ (by omega),As N p l gs hcl hp hl x h hh]
  simp only [List.map,GateOp.eval,e1,e2]
  cases hx : vl gs x h
  · rw [EK N p l gs hcl hp hl x (hS x hx) o,hle.hev x];simp
  · rw [EA x hx];simp
 refine ⟨Gj hle JL Ae (by simp [Hr];omega),?_⟩
 intro hnt t ht
 have hpt:=ht.lt_of_not hp hnt
 have:=CF N F gs [⟨GateOp.or,[rd N p l o,h]⟩] p l t
  (fun x : Fin N->Bool=>vl gs x h=false) hcl hp hl ht hpt hS
  (fun x hx=>EA x (by simpa using hx)) ?_
 · simpa using this
 ·
  intro i hi
  simp at hi
  subst hi
  refine ⟨_,by simpa using HS,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
  rw [←Ae x];simpa using hx
end EdgeFn
end EdgeFnLiftModule
section EdgeFnXMoveModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem FP {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {j : ℕ} {g : Gate}
  (hg : gs[j]? =some g) (hop : g.op=GateOp.and) : ¬ EM N F gs j:=by
 rintro ⟨g0,hg0,h | ⟨h,_⟩⟩<;>
 ·
  rw [hg] at hg0
  cases hg0
  rw [hop] at h
  cases h
theorem Cj {N : ℕ} (gs : List Gate) (hcl : AO N gs) (x : Fin N->Bool) (p l h : ℕ)
  (g : Gate) (hg : gs[p]? =some g) (hop : g.op=GateOp.and)
  (hin : g.inputs=[l,h]\/g.inputs=[h,l]) (hx : vl gs x h=true) :
  vl gs x (N+p)=vl gs x l:=by
 rw [Ai gs hcl x p g hg,hop]
 rcases hin with hi | hi<;>rw [hi]<;>simp [GateOp.eval,hx]
theorem Hv : Fk:=by
 intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' Fb Gc EA
 have hcl:=hL.hcl
 have Eh : p' <gs.length:=(List.getElem?_eq_some_iff.1 hg').1
 have hl : l<N+p:=(hcl p g hg).lt l (by rcases hin with hi | hi<;>simp [hi])
 have hh : h<N+p:=(hcl p g hg).lt h (by rcases hin with hi | hi<;>simp [hi])
 have hq : q<N+p' :=(hcl p' g' hg').lt q (by rcases Gc with hi | hi<;>simp [hi])
 have ho : o<N+gs.length:=by
  by_contra hc
  obtain ⟨x,y,hxy⟩:=hnc
  apply hxy
  rw [←hL.hev x,←hL.hev y,Av _ x o (by omega),Av _ y o (by omega)]
 have IA:=CX N p' q gs hcl Eh hq
 have Jp:=CB N p' q gs Eh
 have hp1 : p<(rdel N p' q gs).length:=by omega
 have hg1 : (rdel N p' q gs)[p]? =some g:=by rw [Df N p' q gs Eh p hpp,hg]
 have JL:=CX N p l (rdel N p' q gs) IA hp1 hl
 have IU:=CB N p l (rdel N p' q gs) hp1
 have ho2 : rd N p l (rd N p' q o)<N+(rdel N p l (rdel N p' q gs)).length:=by
  unfold rd
  split_ifs<;>omega
 have hh2 : h<N+(rdel N p l (rdel N p' q gs)).length:=by omega
 have Ld : ∀x : Fin N->Bool,vl gs x h=true->
   vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o))=F x/\
   vl (rdel N p l (rdel N p' q gs)) x h=true:=by
  intro x hx
  have hx1:=Cj gs hcl x p' q h g' hg' Fb Gc hx
  have hx2 : vl (rdel N p' q gs) x (N+p)=vl (rdel N p' q gs) x l:=by
   rw [As N p' q gs hcl Eh hq x (N+p) (by omega),
    As N p' q gs hcl Eh hq x l (by omega)]
   exact Cj gs hcl x p l h g hg hop hin hx
  refine ⟨?_,?_⟩
  · rw [EK N p l _ IA hp1 hl x hx2,EK N p' q gs hcl Eh hq x hx1,hL.hev x]
  ·
   rw [As N p l _ IA hp1 hl x h hh,
    As N p' q gs hcl Eh hq x h (by omega),hx]
 set gs2:=rdel N p l (rdel N p' q gs) with Hr
 set o2:=rd N p l (rd N p' q o) with ho2def
 set new : List Gate:=[⟨GateOp.not,[h]⟩,⟨GateOp.or,[o2,N+gs2.length]⟩] with CD
 have Jl : (gs2 ++new)[gs2.length]? =some ⟨GateOp.not,[h]⟩:=by simp [CD]
 have Jm : (gs2 ++new)[gs2.length+1]? =some ⟨GateOp.or,[o2,N+gs2.length]⟩:=by
  simp [CD]
 have KU : AO N (gs2 ++new):=by
  intro j g0 hj
  by_cases hj2 : j<gs2.length
  ·
   rw [List.getElem?_append_left hj2] at hj
   exact JL j g0 hj
  ·
   rw [List.getElem?_append_right (by omega)] at hj
   have hjl : j-gs2.length<2:=by
    have:=(List.getElem?_eq_some_iff.1 hj).1
    simpa [CD] using this
   rcases (by omega : j-gs2.length=0\/j-gs2.length=1) with e | e
   ·
    rw [e] at hj
    simp [CD] at hj
    subst hj
    exact Or.inl ⟨rfl,h,by omega,rfl⟩
   ·
    rw [e] at hj
    simp [CD] at hj
    subst hj
    exact Or.inr ⟨Or.inr rfl,o2,N+gs2.length,by omega,by omega,rfl⟩
 have KB : ∀x : Fin N->Bool,vl (gs2 ++new) x (N+(gs2.length+1))=F x:=by
  intro x
  have h0 : vl (gs2 ++new) x (N+gs2.length)= !vl gs2 x h:=by
   rw [Ai _ KU x _ _ Jl]
   simp [GateOp.eval,Bo gs2 new x h hh2]
  rw [Ai _ KU x _ _ Jm]
  simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
   Bool.or_false]
  rw [h0,Bo gs2 new x o2 ho2]
  by_cases hx : vl gs x h=true
  ·
   obtain ⟨e1,e2⟩:=Ld x hx
   rw [e1,e2]
   simp
  ·
   have hF:=EA x (by simpa using hx)
   have e2 : vl gs2 x h=vl gs x h:=by
    rw [Hr,As N p l _ IA hp1 hl x h hh,
     As N p' q gs hcl Eh hq x h (by omega)]
   rw [hF,e2]
   simp [hx]
 have Lm : (gs2 ++new).length=gs.length:=by simp [CD];omega
 refine ⟨gs2 ++new,N+(gs2.length+1),
  Gj hL KU KB (le_of_eq Lm),?_⟩
 intro t ht
 have hpt' : p' +t<gs.length:=ht.lt_of_not Eh (FP hg' Fb)
 have hF : ∀x : Fin N->Bool,¬ (vl gs x h=true)->F x=true:=
  fun x hx=>EA x (by simpa using hx)
 have ht1 : BK N F (rdel N p' q gs) t:=by
  have:=CF N F gs [] p' q t (fun x=>vl gs x h=true) hcl Eh hq ht hpt'
   (fun x hx=>Cj gs hcl x p' q h g' hg' Fb Gc hx) hF
   (fun i hi=>absurd hi (by simp))
  simpa using this
 have hS2 : ∀x : Fin N->Bool,vl gs x h=true->
   vl (rdel N p' q gs) x (N+p)=vl (rdel N p' q gs) x l:=by
  intro x hx
  rw [As N p' q gs hcl Eh hq x (N+p) (by omega),
   As N p' q gs hcl Eh hq x l (by omega)]
  exact Cj gs hcl x p l h g hg hop hin hx
 have Kk : gs2.length=(rdel N p' q gs).length-1:=by omega
 have:=CF N F (rdel N p' q gs) new p l t (fun x=>vl gs x h=true) IA hp1 hl
  ht1 (by omega) hS2 hF (by
   intro i hi
   have hi2 : i<2:=by simpa [CD] using hi
   rw [←Kk]
   rcases (by omega : i=0\/i=1) with rfl | rfl
   · exact ⟨_,by simpa using Jl,Or.inl rfl⟩
   ·
    refine ⟨_,Jm,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
    rw [show N+(gs2.length+1)=N+(gs2.length+1) from rfl,KB x] at hx
    exact hx)
 simpa [CD] using this
end EdgeFn
end EdgeFnXMoveModule
section EdgeFnAndModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
def An (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate:=
 gs.set ph ⟨GateOp.not,[(y : ℕ)]⟩
theorem DU (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
  (An gs ph y).length=gs.length:=by
 simp [An]
theorem BM (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r≠ph) :
  (An gs ph y)[r]? =gs[r]? :=by
 simp [An,Ne.symm hr]
theorem DT (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph<gs.length) :
  (An gs ph y)[ph]? =some ⟨GateOp.not,[(y : ℕ)]⟩:=by
 simp [An,hph]
theorem Ck {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : AO N gs)
  (hph : ph<gs.length) : AO N (An gs ph y):=by
 intro r g' hr'
 by_cases hrp : r=ph
 ·
  subst hrp
  rw [DT gs r y hph] at hr'
  cases hr'
  exact Or.inl ⟨rfl,y,by omega,rfl⟩
 ·
  rw [BM gs ph y r hrp] at hr'
  exact hcl r g' hr'
theorem FW {N : ℕ} (gs : List Gate) (hcl : AO N gs) (p ph l : ℕ) (g : Gate)
  (y : Fin N) (hph : ph<gs.length) (hgp : gs[p]? =some g) (hop : g.op=GateOp.and)
  (hin : g.inputs=[l,N+ph]\/g.inputs=[N+ph,l]) (Gs : l≠N+ph)
  (EF : ∀t,Reads gs t (N+ph)->t=p) (x : Fin N->Bool) (hlx : vl gs x l=false) :
  ∀w,w≠N+ph->vl (An gs ph y) x w=vl gs x w:=by
 have Bk :=Ck gs ph y hcl hph
 have AM:=DU gs ph y
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  intro hw
  by_cases hwk : w<N
  · rw [Ad _ x w hwk,Ad gs x w hwk]
  ·
   obtain ⟨r,rfl⟩ : ∃r,w=N+r:=⟨w-N,by omega⟩
   have hrp : r≠ph:=fun e=>hw (by rw [e])
   cases hr : gs[r]? with
   | none=>
    have hl : gs.length<=r:=List.getElem?_eq_none_iff.1 hr
    rw [Av _ x _ (by omega),Av gs x _ (by omega)]
   | some g' =>
    have hr' : (An gs ph y)[r]? =some g' :=by
     rw [BM gs ph y r hrp];exact hr
    rw [Ai _ Bk x r g' hr',Ai gs hcl x r g' hr]
    by_cases MC : r=p
    ·
     subst MC
     rw [hgp] at hr
     cases hr
     have Lo : l<N+r:=(hcl r g hgp).lt l (by rcases hin with h | h<;>simp [h])
     have hl' : vl (An gs ph y) x l=false:=by rw [ih l Lo Gs];exact hlx
     rw [hop]
     rcases hin with h | h<;>rw [h]<;>simp [GateOp.eval,hl',hlx]
    ·
     congr 1
     apply List.map_congr_left
     intro a ha
     have hlt:=(hcl r g' hr).lt a ha
     exact ih a hlt (fun e=>MC (EF r ⟨g',hr,e ▸ ha⟩))
theorem GU {N : ℕ} (x : Fin N->Bool) (y : Fin N) (b : Bool) :
 Function.update x y b y=b:=Function.update_self y b x
theorem GV (n : ℕ) (F : (Fin (n+1)->Bool)->Bool) (gs : List Gate) (o p ph l : ℕ)
  (g : Gate) (y : Fin (n+1)) (L : Least (n+1) F gs o) (b : Bool)
  (hnc : ∃x x' : Fin (n+1)->Bool,
   F (Function.update x y b)≠F (Function.update x' y b))
  (hgp : gs[p]? =some g) (hop : g.op=GateOp.and)
  (hin : g.inputs=[l,n+1+ph]\/g.inputs=[n+1+ph,l]) (Gs : l≠n+1+ph)
  (hph : ph<gs.length) (EF : ∀t,Reads gs t (n+1+ph)->t=p)
  (ho2 : o≠n+1+ph)
  (hlx : ∀x : Fin (n+1)->Bool,x y=b->vl gs x l=false)
  (S : Finset ℕ) (hS : ∀q∈S,RC n (An gs ph y) y b q) :
  Drop F y b S.card gs.length:=by
 have Bk :=Ck gs ph y L.hcl hph
 have hag : ∀x : Fin (n+1)->Bool,
   vl (An gs ph y) (Function.update x y b) o=F (Function.update x y b):=by
  intro x
  rw [FW gs L.hcl p ph l g y hph hgp hop hin Gs EF _
   (hlx _ (GU x y b)) o ho2,L.hev]
 have Ds : ∃x x' : Fin (n+1)->Bool,
   vl (An gs ph y) (Function.update x y b) o
    ≠vl (An gs ph y) (Function.update x' y b) o:=by
  obtain ⟨x,x',h⟩:=hnc
  exact ⟨x,x',by rw [hag,hag];exact h⟩
 obtain ⟨s',hs',hc⟩:=save n (fun x=>vl (An gs ph y) x o) (An gs ph y) o Bk
  (fun _=>rfl) y b Ds S hS
 refine ⟨s',by rw [DU] at hs';exact hs',?_⟩
 have e : (fun x : Fin (n+1)->Bool=>F (Function.update x y b))
   =fun x=>(fun x=>vl (An gs ph y) x o) (Function.update x y b):=by
  funext x
  exact (hag x).symm
 rw [e]
 exact hc
theorem Jb : HJ:=by
 intro n F gs o p ph l g y L hnc _hdep hgp hop hin GF hph EF ho1 ho2
 have Ct : ∃x x' : Fin (n+1)->Bool,F x≠F x' :=by
  obtain ⟨x,x',h⟩:=hnc false
  exact ⟨_,_,h⟩
 have Ez : l∈g.inputs:=by rcases hin with h | h<;>simp [h]
 have HR : n+1+ph∈g.inputs:=by rcases hin with h | h<;>simp [h]
 have hp : p<gs.length:=(List.getElem?_eq_some_iff.1 hgp).1
 have hphp : n+1+ph<n+1+p:=(L.hcl p g hgp).lt _ HR
 have Lo : l<n+1+p:=(L.hcl p g hgp).lt _ Ez
 have Gs : l≠n+1+ph:=by
  intro e
  apply L.no_alias Ct p hp (n+1+ph) hphp
  intro u
  rw [Ai gs L.hcl u p g hgp,hop]
  rcases hin with h | h<;>rw [h,←e]<;>simp [GateOp.eval]
 have Bk :=Ck gs ph y L.hcl hph
 have Kc : (An gs ph y)[p]? =some g:=by
  rw [BM gs ph y p (by omega)];exact hgp
 obtain ⟨S,hpS,hSr⟩:=L.live Ct p hp ho1
 have LJ : Reads (An gs ph y) S (n+1+p):=by
  obtain ⟨g',hg',hm⟩:=hSr
  exact ⟨g',by rw [BM gs ph y S (by omega)];exact hg',hm⟩
 have Ly : Reads (An gs ph y) ph y:=⟨_,DT gs ph y hph,by simp⟩
 have hpR : Reads (An gs ph y) p l:=⟨g,Kc,Ez⟩
 refine ⟨fun hly=> ?_,fun hly=> ?_⟩
 ·
  subst hly
  have hlx : ∀x : Fin (n+1)->Bool,x y=false->vl gs x y=false:=by
   intro x hx
   rw [Ad gs x y y.isLt]
   exact hx
  have hcp : IsC n (An gs ph y) y false (n+1+p):=
   CW Bk y p g Kc Ez false (Or.inr (by simp [Ab,hop]))
  have h3:=GV n F gs o p ph y g y L false (hnc false) hgp hop hin Gs hph EF ho2 hlx
   {ph,p,S} (by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Ax false Ly
    · exact Ax false hpR
    · exact Bh LJ hcp)
  rwa [Finset.card_eq_three.2 ⟨ph,p,S,by omega,by omega,by omega,rfl⟩] at h3
 ·
  rcases GF with e | ⟨pn,rfl,hpn⟩
  · exact absurd e hly
  have hpnp : pn<p:=by omega
  have Lz : pn≠ph:=fun e=>Gs (by rw [e])
  have Kr : (An gs ph y)[pn]? =some ⟨GateOp.not,[(y : ℕ)]⟩:=by
   rw [BM gs ph y pn Lz];exact hpn
  have hlx : ∀x : Fin (n+1)->Bool,x y=true->vl gs x (n+1+pn)=false:=by
   intro x hx
   rw [Cm gs L.hcl x pn _ hpn (y : ℕ) rfl rfl,Ad gs x y y.isLt]
   simp [hx]
  have hpnR : Reads (An gs ph y) pn y:=⟨_,Kr,by simp⟩
  obtain ⟨c,hc⟩:=CW Bk y pn _ Kr (by simp) true (Or.inl rfl)
  have hc0 : c=false:=by
   have h1:=EL n _ Bk y true _ c hc (fun _=>false)
   rw [Cm _ Bk _ pn _ Kr (y : ℕ) rfl rfl,Ad _ _ y y.isLt] at h1
   simp [ins] at h1
   exact h1
  subst hc0
  have hcp : IsC n (An gs ph y) y true (n+1+p):=
   Ep n _ Bk y true p g Kc (n+1+pn) Ez (by simp [hc,Ab,hop])
  have h4:=GV n F gs o p ph (n+1+pn) g y L true (hnc true) hgp hop hin Gs hph
   EF ho2 hlx {ph,pn,p,S} (by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Ax true Ly
    · exact Ax true hpnR
    · exact Bh hpR ⟨false,hc⟩
    · exact Bh LJ hcp)
  have Fo : ({ph,pn,p,S} : Finset ℕ).card=4:=by
   rw [Finset.card_insert_of_notMem (by simp;omega),
    Finset.card_eq_three.2 ⟨pn,p,S,by omega,by omega,by omega,rfl⟩]
  rwa [Fo] at h4
end EdgeFn
end EdgeFnAndModule
section EdgeFnWinModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem Gn {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : Jf D gs h)
  (u u' : Fin N->Bool) (hu : ∀i,i∉D->u i=u' i) : vl gs u h=vl gs u' h:=by
 unfold vl
 exact (BA u u' gs _ _ _ (BR _ _)).2.2 h (fun i hi=>
  hu i (fun hiD=>hD i hiD hi))
theorem FQ {N : ℕ} {F : (Fin N->Bool)->Bool} {gs : List Gate} {o : ℕ}
  (hcl : AO N gs) (hev : ∀x : Fin N->Bool,vl gs x o=F x) (y : Fin N)
  (hnc : ∀b : Bool,∃x x' : Fin N->Bool,
   F (Function.update x y b)≠F (Function.update x' y b))
  (l : ℕ) (hl : HI N gs y l) : o≠l:=by
 intro e
 subst e
 obtain ⟨x,x',hne⟩:=hnc false
 apply hne
 rw [←hev,←hev]
 rcases hl with e | ⟨pn,e,hpn⟩
 ·
  rw [e,Ad _ _ _ y.isLt,Ad _ _ _ y.isLt]
  simp
 ·
  rw [e,Cm gs hcl _ pn _ hpn (y : ℕ) rfl rfl,Cm gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
   Ad _ _ _ y.isLt,Ad _ _ _ y.isLt]
  simp
theorem JB {N : ℕ} {F : (Fin N->Bool)->Bool} {D : Finset (Fin N)} {gs : List Gate}
  {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : AO N gs)
  (hev : ∀x : Fin N->Bool,vl gs x o=F x) (hO : Br D gs)
  (hF : Front D gs p g y l h) : ∀x : Fin N->Bool,vl gs x h=Ab g->F x=true:=by
 obtain ⟨hp,hop,hin,hy,hl,hD⟩:=hF
 intro x hx
 cases hFx : F x with
 | true=>rfl
 | false=>
 exfalso
 have hz : F (zeroOn D x)=false:=by
  cases e : F (zeroOn D x) with
  | false=>rfl
  | true=>rw [H.mono x e] at hFx;cases hFx
 obtain ⟨x',hx'D,_,hF0,hF1⟩:=H.win y hy x hz
 have KO : ∀i,i∉D->x i=Function.update x' y true i:=by
  intro i hi
  have hiy : i≠y:=fun e=>hi (e ▸ hy)
  rw [Function.update_of_ne hiy,hx'D i hi]
 have LL : ∀i,i∉D->x i=x' i:=fun i hi=>(hx'D i hi).symm
 have Ez : l∈g.inputs:=by rcases hin with e | e<;>simp [e]
 have HR : h∈g.inputs:=by rcases hin with e | e<;>simp [e]
 have hc1 : vl gs x' (N+p)=Ab g:=
  HH gs hcl x' p g hp hop h HR (by rw [←Gn hD x x' LL];exact hx)
 have hc2 : vl gs (Function.update x' y true) (N+p)=Ab g:=
  HH gs hcl _ p g hp hop h HR (by rw [←Gn hD x _ KO];exact hx)
 have hol : o≠l:=FQ hcl hev y (H.nc y hy) l hl
 have hoy : o≠(y : ℕ):=FQ hcl hev y (H.nc y hy) y (Or.inl rfl)
 have key:=HM gs hcl x' (Function.update x' y true) (fun j=>j=(y : ℕ)\/j=l)
  (o+1)
  (by
   intro j hj hB
   rw [Ad _ _ _ hj,Ad _ _ _ hj]
   have hne : (⟨j,hj⟩ : Fin N)≠y:=fun e=>hB (Or.inl (by rw [←e]))
   rw [Function.update_of_ne hne])
  (by
   intro q g' hq _ hBq hBa _
   obtain ⟨a,ha,hBa⟩:=hBa
   have Gy : Reads gs q a:=⟨g',hq,ha⟩
   have hqp : q=p:=by
    rcases hl with el | ⟨pn,el,hpn⟩
    ·
     have hay : a=(y : ℕ):=by
      rcases hBa with e | e
      · exact e
      · rw [e,el]
     exact hO.1 y hy q p (hay ▸ Gy) ⟨g,hp,el ▸ Ez⟩
    ·
     rcases hBa with e | e
     ·
      exfalso
      have hq' :=hO.1 y hy q pn (e ▸ Gy) ⟨_,hpn,by simp⟩
      apply hBq
      right
      rw [el,hq']
     ·
      exact hO.2 y hy pn hpn q p (by rw [←el,←e];exact Gy)
       ⟨g,hp,el ▸ Ez⟩
   rw [hqp,hc1,hc2])
  o (by omega) (by rintro (e | e)<;>contradiction)
 rw [hev,hev,hF0,hF1] at key
 cases key
theorem He : Fx:=by
 intro n F D gs o p g y l h H L hO hF
 have core:=JB H L.hcl L.hev hO hF
 refine ⟨fun e x hx=>core x (by simp [Ab,e,hx]),
  fun e=>⟨fun x hx=>core x (by simp [Ab,e,hx]),?_⟩⟩
 by_contra hge
 have hlt : h<n+1:=by omega
 have h0:=core (fun _=>false) (by rw [Ad _ _ _ hlt];simp [Ab,e])
 rw [H.zero] at h0
 cases h0
end EdgeFn
end EdgeFnWinModule
section EdgeFnTwoModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem DS {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
  (hy : y∉(AK gs (AF N)).getD h ∅) (x : Fin N->Bool) (b : Bool) :
  vl gs (Function.update x y b) h=vl gs x h:=by
 have A:=BA (Function.update x y b) x gs _ _ _
  (BR (Function.update x y b) x)
 refine A.2.2 h ?_
 intro i hi
 have hiy : i≠y:=fun e=>hy (e ▸ hi)
 exact Function.update_of_ne hiy b x
theorem Jd : GS->Fx->HL:=by
 intro hEx hWin n F D gs o p g y l h hD L hOne hF Dm hsec
 obtain ⟨hgp,_,hin,hyD,GF,HP⟩:=hF
 have hcl:=L.hcl
 have hnc : ∃x x' : Fin (n+1)->Bool,F x≠F x' :=by
  obtain ⟨x,x',hx⟩:=hD.nc y hyD false
  exact ⟨_,_,hx⟩
 obtain ⟨-,hW⟩:=hWin n F D gs o p g y l h hD L hOne ⟨hgp,Or.inl Dm,hin,hyD,GF,HP⟩
 obtain ⟨Am,hhN⟩:=hW Dm
 have hT : ∀T : Finset ℕ,(∀t∈T,Reads gs t h\/ ∃(r : ℕ) (g : Gate),gs[r]? =some g/\
   (g.op=GateOp.or\/g.op=GateOp.not)/\Reads gs r h/\Reads gs t (n+1+r))->
   T.card<=2:=by
  intro T hTm
  obtain ⟨gs',o',hc',he',AM⟩:=hEx (n+1) F gs o h T hcl L.hev hnc Am hTm
  have:=L.Cx gs' o' hc' he'
  omega
 have Gx : Reads gs p h:=⟨g,hgp,by rcases hin with e | e<;>rw [e]<;>simp⟩
 obtain ⟨r,hrp,hrr⟩:=hsec
 have Cl : ∀t,Reads gs t h->t=p\/t=r:=by
  intro t ht
  by_contra hne
  push_neg at hne
  have:=hT {p,r,t} (by
   intro u hu
   simp only [Finset.mem_insert,Finset.mem_singleton] at hu
   rcases hu with rfl | rfl | rfl
   · exact Or.inl Gx
   · exact Or.inl hrr
   · exact Or.inl ht)
  rw [Finset.card_insert_of_notMem (by simp [hrp.symm,hne.1.symm]),
   Finset.card_insert_of_notMem (by simp [hne.2.symm]),Finset.card_singleton] at this
  omega
 obtain ⟨gr,hgr,hhr⟩:=hrr
 have Jw : r<gs.length:=(List.getElem?_eq_some_iff.1 hgr).1
 have hhlt : h<n+1+r:=Bn hcl ⟨gr,hgr,hhr⟩
 rcases hcl r gr hgr with ⟨ER,j,_,IN⟩ | ⟨hop,j,k,_,_,hjk⟩
 ·
  exfalso
  have hj : j=h:=by rw [IN] at hhr;simp at hhr;exact hhr.symm
  rw [hj] at IN
  by_cases ho : o=n+1+r
  ·
   have h0 : F (zeroOn D (fun _=>false))=false:=by
    have : zeroOn D (fun _ : Fin (n+1)=>false)=fun _=>false:=by
     funext i;simp [zeroOn]
    rw [this];exact hD.zero
   obtain ⟨x',_,hx'y,hFx',hFx''⟩:=hD.win y hyD _ h0
   have e1:=L.hev x'
   have e2:=L.hev (Function.update x' y true)
   rw [ho,Cm gs hcl _ r gr hgr h ER IN] at e1 e2
   rw [DS gs h y (HP y hyD) x' true] at e2
   have : F x' =F (Function.update x' y true):=by rw [←e1,←e2]
   rw [this,hFx''] at hFx'
   exact Bool.noConfusion hFx'
  ·
   obtain ⟨t,hrt,htr⟩:=L.live hnc r Jw ho
   have htp : t≠p:=by
    rintro rfl
    obtain ⟨g2,hg2,Bd⟩:=htr
    have:=Dx hgp hg2 rfl
    subst this
    have hm : n+1+r=l\/n+1+r=h:=by
     rcases hin with e | e<;>rw [e] at Bd<;>simp at Bd<;>omega
    rcases hm with e | e
    ·
     rcases GF with e' | ⟨pn,e',hpn⟩
     · have:=y.isLt;omega
     ·
      have Kv : r=pn:=by omega
      subst Kv
      have:=Dx hgr hpn rfl
      rw [this] at IN
      simp at IN
      have:=y.isLt;omega
    · omega
   have:=hT {p,r,t} (by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl Gx
    · exact Or.inl ⟨gr,hgr,hhr⟩
    · exact Or.inr ⟨r,gr,hgr,Or.inr ER,⟨gr,hgr,hhr⟩,htr⟩)
   rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
    Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
   omega
 ·
  rcases hop with hop | hop
  ·
   refine ⟨r,gr,(if j=h then k else j),hrp,hgr,hop,?_,Cl⟩
   rw [hjk] at hhr⊢
   by_cases hjh : j=h
   · subst hjh;right;simp
   ·
    left
    simp at hhr⊢
    omega
  ·
   exfalso
   by_cases ho : o=n+1+r
   ·
    apply hnc.elim
    intro x hx
    obtain ⟨x',hxx'⟩:=hx
    have key : ∀z : Fin (n+1)->Bool,F z=true:=by
     intro z
     cases hz : vl gs z h
     · exact Am z hz
     ·
      rw [←L.hev z,ho,Ai gs hcl z r gr hgr,hop,hjk]
      rw [hjk] at hhr
      simp at hhr
      rcases hhr with e | e<;>subst e<;>simp [GateOp.eval,hz]
    exact hxx' (by rw [key x,key x'])
   ·
    obtain ⟨t,hrt,htr⟩:=L.live hnc r Jw ho
    have htp : t≠p:=by
     rintro rfl
     obtain ⟨g2,hg2,Bd⟩:=htr
     have:=Dx hgp hg2 rfl
     subst this
     have hm : n+1+r=l\/n+1+r=h:=by
      rcases hin with e | e<;>rw [e] at Bd<;>simp at Bd<;>omega
     rcases hm with e | e
     ·
      rcases GF with e' | ⟨pn,e',hpn⟩
      · have:=y.isLt;omega
      ·
       have Kv : r=pn:=by omega
       subst Kv
       have:=Dx hgr hpn rfl
       rw [this] at hop
       exact GateOp.noConfusion hop
     · omega
    have:=hT {p,r,t} (by
     intro u hu
     simp only [Finset.mem_insert,Finset.mem_singleton] at hu
     rcases hu with rfl | rfl | rfl
     · exact Or.inl Gx
     · exact Or.inl ⟨gr,hgr,hhr⟩
     · exact Or.inr ⟨r,gr,hgr,Or.inl hop,⟨gr,hgr,hhr⟩,htr⟩)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
     Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
    omega
end EdgeFn
end EdgeFnTwoModule
section EdgeFnFrontModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers
open PEqualNP.Outside.L_meta_136588.BridgeModel.Helpers.Readers
theorem Bj {m : ℕ} (gs : List Gate) :
  ∀L : List (Finset (Fin m)),∃T,AK gs L=L ++T:=by
 induction gs with
 | nil=>intro L;exact ⟨[],by simp [AK]⟩
 | cons g gs ih=>
  intro L
  obtain ⟨T,hT⟩:=ih (L ++[BD L g])
  exact ⟨[BD L g] ++T,by
   show AK gs (L ++[BD L g])=_
   rw [hT,List.append_assoc]⟩
theorem EO {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i<m) :
  (AK gs (AF m)).getD i ∅ ={(⟨i,hi⟩ : Fin m)}:=by
 obtain ⟨T,hT⟩:=Bj gs (AF m)
 rw [hT,List.getD_append _ _ _ _ (by simp [AF];exact hi)]
 simp [AF,hi]
theorem Dw {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m+gs.length<=w) :
  (AK gs (AF m)).getD w ∅ = ∅ :=
 List.getD_eq_default _ _ (by rw [Bw];simp [AF];omega)
theorem DP {m : ℕ} (gs : List Gate) (hcl : AO m gs) (p : ℕ) (g : Gate)
  (hp : gs[p]? =some g) (i : Fin m) :
  i∈(AK gs (AF m)).getD (m+p) ∅ ↔
   ∃a∈g.inputs,i∈(AK gs (AF m)).getD a ∅ :=by
 have hlt:=(hcl p g hp).lt
 obtain ⟨pre,post,rfl,rfl⟩:=Ca gs p g hp
 set L0:=AK pre (AF m) with hL0
 have hl0 : L0.length=m+pre.length:=by rw [hL0,Bw];simp [AF]
 have e : AK (pre ++g :: post) (AF m)
   =AK post (L0 ++[BD L0 g]):=by
  rw [DB];rfl
 obtain ⟨T,hT⟩:=Bj post (L0 ++[BD L0 g])
 have full : ∀j,j<m+pre.length->
   (AK (pre ++g :: post) (AF m)).getD j ∅ =L0.getD j ∅ :=by
  intro j hj
  rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0];omega),AT _ _ _ _ (by omega)]
 have top : (AK (pre ++g :: post) (AF m)).getD (m+pre.length) ∅
   =BD L0 g:=by
  rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0]),←hl0,Ag]
 rw [top,CI]
 constructor
 ·
  rintro ⟨a,ha,hia⟩
  exact ⟨a,ha,by rw [full a (hlt a ha)];exact hia⟩
 ·
  rintro ⟨a,ha,hia⟩
  exact ⟨a,ha,by rw [←full a (hlt a ha)];exact hia⟩
section EdgeFnFrontCases1
variable {n : ℕ} {F : (Fin (n+1)->Bool)->Bool} {D : Finset (Fin (n+1))} {gs : List Gate}
 {o : ℕ}
theorem CQ (DH : DeepHyp F D) {y : Fin (n+1)} (hy : y∈D) (c : Bool) :
  ¬ ∀u,F u=xor (u y) c:=by
 intro h
 obtain ⟨x,x',hx⟩:=DH.nc y hy false
 apply hx
 rw [h,h]
 simp
theorem Fm (DH : DeepHyp F D) {y : Fin (n+1)} (hy : y∈D) :
  ∃x x' : Fin (n+1)->Bool,F x≠F x' :=by
 obtain ⟨x,x',hx⟩:=DH.nc y hy false
 exact ⟨_,_,hx⟩
theorem Hl (DH : DeepHyp F D) (L : Least (n+1) F gs o) {y : Fin (n+1)} (hy : y∈D) :
  y∈(AK gs (AF (n+1))).getD o ∅ :=by
 have hz : zeroOn D (fun _ : Fin (n+1)=>false)=fun _=>false:=by
  funext i;simp [zeroOn]
 obtain ⟨x',-,-,hF0,hF1⟩:=DH.win y hy (fun _=>false) (by rw [hz];exact DH.zero)
 by_contra hno
 have hag:=(BA (Function.update x' y true) x' gs _ _ _
  (BR _ _)).2.2 o (by
   intro k hk
   have : k≠y:=fun e=>hno (e ▸ hk)
   simp [Function.update_of_ne this])
 have e : F (Function.update x' y true)=F x' :=by
  rw [←L.hev,←L.hev]
  exact hag
 rw [hF0,hF1] at e
 cases e
theorem CP (L : Least (n+1) F gs o) (Ct : ∃x x' : Fin (n+1)->Bool,F x≠F x')
  (p0 : ℕ) (Cx : ∀r<p0,∀g,gs[r]? =some g->(g.op=GateOp.and\/g.op=GateOp.or)->
   ∀i∈D,i∉(AK gs (AF (n+1))).getD (n+1+r) ∅) :
  ∀w,w<n+1+p0->(∃i∈D,i∈(AK gs (AF (n+1))).getD w ∅)->
   ∃y∈D,∃c : Bool,(∀u,vl gs u w=xor (u y) c)/\
    (w=y\/ ∃pn,pn<p0/\w=n+1+pn/\gs[pn]? =some ⟨GateOp.not,[(y : ℕ)]⟩):=by
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  rintro hw ⟨i,hi,his⟩
  by_cases hwn : w<n+1
  ·
   rw [EO gs w hwn,Finset.mem_singleton] at his
   subst his
   exact ⟨⟨w,hwn⟩,hi,false,fun u=>by rw [Ad gs u w hwn];simp,Or.inl rfl⟩
  ·
   obtain ⟨r,rfl⟩ : ∃r,w=n+1+r:=⟨w-(n+1),by omega⟩
   cases hg : gs[r]? with
   | none=>
    have AM : gs.length<=r:=List.getElem?_eq_none_iff.1 hg
    rw [Dw gs _ (by omega)] at his
    simp at his
   | some g=>
    have hrl : r<gs.length:=(List.getElem?_eq_some_iff.1 hg).1
    rcases L.hcl r g hg with ⟨hop,j,hj,hin⟩ | ⟨hop,_⟩
    ·
     obtain ⟨a,ha,hia⟩:=(DP gs L.hcl r g hg i).1 his
     rw [hin,List.mem_singleton] at ha
     subst ha
     obtain ⟨y,hy,c,hv,hs⟩:=ih a (by omega) (by omega) ⟨i,hi,hia⟩
     rcases hs with e | ⟨pn,hpn,e,Le⟩
     ·
      have hge : g=⟨GateOp.not,[(y : ℕ)]⟩:=by
       cases g
       simp only at hop hin
       rw [hop,hin,e]
      refine ⟨y,hy,!c,fun u=> ?_,Or.inr ⟨r,by omega,rfl,by rw [←hge];exact hg⟩⟩
      rw [Cm gs L.hcl u r g hg a hop hin,hv]
      cases u y<;>cases c<;>rfl
     ·
      exfalso
      have hpl : pn<gs.length:=(List.getElem?_eq_some_iff.1 Le).1
      refine L.no_alias Ct r hrl y (by have:=y.isLt;omega) (fun u=> ?_)
      rw [Cm gs L.hcl u r g hg a hop hin,e,
       Cm gs L.hcl u pn _ Le (y : ℕ) rfl rfl,Ad gs u y y.isLt]
      simp
    · exact absurd his (Cx r (by omega) g hg hop i hi)
theorem Fn (DH : DeepHyp F D) (L : Least (n+1) F gs o) (p : ℕ) (g : Gate)
  (hg : gs[p]? =some g) (hop : g.op=GateOp.and\/g.op=GateOp.or) (l : ℕ)
  (hl : l∈g.inputs) {y : Fin (n+1)} (hy : y∈D) (c : Bool)
  (hv : ∀u,vl gs u l=xor (u y) c) : o≠n+1+p:=by
 intro e
 obtain ⟨x,x',hx⟩:=DH.nc y hy (xor (Ab g) c)
 have hc : ∀z : Fin (n+1)->Bool,F (Function.update z y (xor (Ab g) c))=Ab g:=by
  intro z
  rw [←L.hev,e]
  refine HH gs L.hcl _ p g hg hop l hl ?_
  rw [hv]
  simp
 exact hx (by rw [hc,hc])
theorem Hm (DH : DeepHyp F D) (L : Least (n+1) F gs o) (OR : Br D gs) (p : ℕ)
  (g : Gate) (hg : gs[p]? =some g) (hop : g.op=GateOp.and\/g.op=GateOp.or) (j k : ℕ)
  (hin : g.inputs=[j,k]) (hj : j<n+1+p) (hk : k<n+1+p)
  (yj : Fin (n+1)) (hyj : yj∈D) (cj : Bool) (hvj : ∀u,vl gs u j=xor (u yj) cj)
  (hsj : j=yj\/ ∃pn,pn<p/\j=n+1+pn/\gs[pn]? =some ⟨GateOp.not,[(yj : ℕ)]⟩)
  (yk : Fin (n+1)) (hyk : yk∈D) (ck : Bool) (hvk : ∀u,vl gs u k=xor (u yk) ck)
  (hsk : k=yk\/ ∃pn,pn<p/\k=n+1+pn/\gs[pn]? =some ⟨GateOp.not,[(yk : ℕ)]⟩) :
  False:=by
 have Ct:=Fm DH hyj
 have htl : p<gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hRj : Reads gs p j:=⟨g,hg,by rw [hin];simp⟩
 have hRk : Reads gs p k:=⟨g,hg,by rw [hin];simp⟩
 have Ha : ∀(w : ℕ) (v : Fin (n+1)),v∈D->Reads gs p w->
   (w=v\/ ∃pn,pn<p/\w=n+1+pn/\gs[pn]? =some ⟨GateOp.not,[(v : ℕ)]⟩)->
   ∀p' a,(a=(v : ℕ)\/a=w)->Reads gs p' a->n+1+p' ≠w->p' =p:=by
  intro w v hv hw hs p' a ha hr hne
  rcases hs with e | ⟨r,_,er,hg'⟩
  ·
   have ha' : a=v:=by
    rcases ha with ha | ha
    · exact ha
    · rw [ha,e]
   rw [ha'] at hr
   exact OR.1 v hv p' p hr (by rw [←e];exact hw)
  ·
   have hrv : Reads gs r v:=⟨_,hg',by simp⟩
   rcases ha with ha | ha
   ·
    rw [ha] at hr
    have:=OR.1 v hv p' r hr hrv
    exact (hne (by rw [this,er])).elim
   ·
    rw [ha,er] at hr
    rw [er] at hw
    exact OR.2 v hv r hg' p' p hr hw
 have hvjk : yj≠yk:=by
  intro e
  have hjk : j≠k:=by
   intro e'
   subst e'
   exact L.no_alias Ct p htl j hj (fun u=>by
    rw [Ai gs L.hcl u p g hg,hin]
    rcases hop with h | h<;>rw [h]<;>simp [GateOp.eval])
  rcases hsj with ej | ⟨r1,hr1,ej,hg1⟩<;>rcases hsk with ek | ⟨r2,hr2,ek,hg2⟩
  · exact hjk (by rw [ej,ek,e])
  ·
   have:=OR.1 yj hyj p r2 (by rw [←ej];exact hRj) ⟨_,hg2,by rw [←e];simp⟩
   omega
  ·
   have:=OR.1 yk hyk p r1 (by rw [←ek];exact hRk) ⟨_,hg1,by rw [e];simp⟩
   omega
  ·
   have:=OR.1 yj hyj r1 r2 ⟨_,hg1,by simp⟩ ⟨_,hg2,by rw [←e];simp⟩
   exact hjk (by rw [ej,ek,this])
 have KC : ∀u u' : Fin (n+1)->Bool,(∀i,i≠yj->i≠yk->u i=u' i)->
   vl gs u (n+1+p)=vl gs u' (n+1+p)->F u=F u' :=by
  intro u u' KO hgv
  rw [←L.hev,←L.hev]
  refine HM gs L.hcl u u' (fun a=>a=(yj : ℕ)\/a=(yk : ℕ)\/a=j\/a=k) (o+1)
   ?_ ?_ o (by omega) ?_
  ·
   intro a ha hBa
   have JK : ¬ (a=(yj : ℕ)\/a=(yk : ℕ)\/a=j\/a=k):=hBa
   rw [Ad gs u a ha,Ad gs u' a ha]
   apply KO
   ·
    intro e
    exact JK (Or.inl (congrArg Fin.val e))
   ·
    intro e
    exact JK (Or.inr (Or.inl (congrArg Fin.val e)))
  ·
   intro p' g' hp' _ hB' hr _
   have JJ : ¬ (n+1+p' =(yj : ℕ)\/n+1+p' =(yk : ℕ)\/n+1+p' =j\/
     n+1+p' =k):=hB'
   obtain ⟨a,ha,hBa⟩:=hr
   have JK : a=(yj : ℕ)\/a=(yk : ℕ)\/a=j\/a=k:=hBa
   have hR : Reads gs p' a:=⟨g',hp',ha⟩
   have hpt : p' =p:=by
    rcases JK with e | e | e | e
    ·
     exact Ha j yj hyj hRj hsj p' a (Or.inl e) hR
      (fun e' =>JJ (Or.inr (Or.inr (Or.inl e'))))
    ·
     exact Ha k yk hyk hRk hsk p' a (Or.inl e) hR
      (fun e' =>JJ (Or.inr (Or.inr (Or.inr e'))))
    ·
     exact Ha j yj hyj hRj hsj p' a (Or.inr e) hR
      (fun e' =>JJ (Or.inr (Or.inr (Or.inl e'))))
    ·
     exact Ha k yk hyk hRk hsk p' a (Or.inr e) hR
      (fun e' =>JJ (Or.inr (Or.inr (Or.inr e'))))
   rw [hpt]
   exact hgv
  ·
   intro hB
   have hB' : o=(yj : ℕ)\/o=(yk : ℕ)\/o=j\/o=k:=hB
   rcases hB' with e | e | e | e
   ·
    exact CQ DH hyj false (fun x=>by
     rw [←L.hev,e,Ad gs x yj yj.isLt];simp)
   ·
    exact CQ DH hyk false (fun x=>by
     rw [←L.hev,e,Ad gs x yk yk.isLt];simp)
   · exact CQ DH hyj cj (fun x=>by rw [←L.hev,e,hvj])
   · exact CQ DH hyk ck (fun x=>by rw [←L.hev,e,hvk])
 have hag : ∀(x : Fin (n+1)->Bool) (a b a' b' : Bool),∀i,i≠yj->i≠yk->
   set2 x yj a yk b i=set2 x yj a' yk b' i:=by
  intro x a b a' b' i e1 e2
  rw [Ix x yj yk a b i e1 e2,Ix x yj yk a' b' i e1 e2]
 have Ae : ∀(x : Fin (n+1)->Bool) (a b : Bool),
   vl gs (set2 x yj a yk b) (n+1+p)=g.op.eval [xor a cj,xor b ck]:=by
  intro x a b
  rw [Ai gs L.hcl _ p g hg,hin]
  simp only [List.map_cons,List.map_nil]
  rw [hvj,hvk,LA x hvjk,LB x]
 apply DH.nf yj hyj yk hyk hvjk
 rcases hop with hop | hop
 ·
  refine ⟨!cj,!ck,fun x=>⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩<;>
   rw [Ae,Ae,hop]<;>cases cj<;>cases ck<;>rfl
 ·
  refine ⟨cj,ck,fun x=>⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩<;>
   rw [Ae,Ae,hop]<;>cases cj<;>cases ck<;>rfl
end EdgeFnFrontCases1
theorem Hu : Fj:=by
 intro n F D gs o DH hD L OR
 classical
 obtain ⟨y0,hy0⟩:=hD
 have Ct:=Fm DH hy0
 by_cases hex : ∃p g,gs[p]? =some g/\(g.op=GateOp.and\/g.op=GateOp.or)/\
   ∃i∈D,i∈(AK gs (AF (n+1))).getD (n+1+p) ∅
 ·
  obtain ⟨g,hg,hop,i,hi,his⟩:=Nat.find_spec hex
  set p:=Nat.find hex with hpdef
  have Cx : ∀r<p,∀g',gs[r]? =some g' ->(g'.op=GateOp.and\/g'.op=GateOp.or)->
    ∀i∈D,i∉(AK gs (AF (n+1))).getD (n+1+r) ∅ :=
   fun r hr g' hg' Fb i hi his=>Nat.find_min hex hr ⟨g',hg',Fb,i,hi,his⟩
  rcases L.hcl p g hg with ⟨Lv,_⟩ | ⟨_,j,k,hj,hk,hin⟩
  · rcases hop with h | h<;>rw [h] at Lv<;>cases Lv
  obtain ⟨a,ha,hia⟩:=(DP gs L.hcl p g hg i).1 his
  rw [hin] at ha
  have IV : ∀(w : ℕ) (y : Fin (n+1)),
    (w=y\/ ∃pn,pn<p/\w=n+1+pn/\gs[pn]? =some ⟨GateOp.not,[(y : ℕ)]⟩)->
    HI (n+1) gs y w:=by
   rintro w y (e | ⟨pn,_,e,hpn⟩)
   · exact Or.inl e
   · exact Or.inr ⟨pn,e,hpn⟩
  by_cases mj : ∃i∈D,i∈(AK gs (AF (n+1))).getD j ∅<;>
   by_cases mk : ∃i∈D,i∈(AK gs (AF (n+1))).getD k ∅
  ·
   exfalso
   obtain ⟨yj,hyj,cj,hvj,hsj⟩:=CP L Ct p Cx j hj mj
   obtain ⟨yk,hyk,ck,hvk,hsk⟩:=CP L Ct p Cx k hk mk
   exact Hm DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
  ·
   obtain ⟨y,hy,c,hv,hs⟩:=CP L Ct p Cx j hj mj
   refine ⟨p,g,y,j,k,⟨hg,hop,Or.inl hin,hy,IV j y hs,
    fun y' hy' hm=>mk ⟨y',hy',hm⟩⟩,
    Fn DH L p g hg hop j (by rw [hin];simp) hy c hv⟩
  ·
   obtain ⟨y,hy,c,hv,hs⟩:=CP L Ct p Cx k hk mk
   refine ⟨p,g,y,k,j,⟨hg,hop,Or.inr hin,hy,IV k y hs,
    fun y' hy' hm=>mj ⟨y',hy',hm⟩⟩,
    Fn DH L p g hg hop k (by rw [hin];simp) hy c hv⟩
  ·
   exfalso
   simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
   rcases ha with rfl | rfl
   · exact mj ⟨i,hi,hia⟩
   · exact mk ⟨i,hi,hia⟩
 ·
  exfalso
  have Cx : ∀r<gs.length,∀g',gs[r]? =some g' ->
    (g'.op=GateOp.and\/g'.op=GateOp.or)->
    ∀i∈D,i∉(AK gs (AF (n+1))).getD (n+1+r) ∅ :=
   fun r _ g' hg' Fb i hi his=>hex ⟨r,g',hg',Fb,i,hi,his⟩
  by_cases hol : o<n+1+gs.length
  ·
   obtain ⟨y,hy,c,hv,_⟩:=CP L Ct gs.length Cx o hol
    ⟨y0,hy0,Hl DH L hy0⟩
   exact CQ DH hy c (fun u=>by rw [←L.hev,hv])
  ·
   obtain ⟨x,x',hxx⟩:=Ct
   apply hxx
   rw [←L.hev,←L.hev,Av gs x o (by omega),Av gs x' o (by omega)]
end EdgeFn
end EdgeFnFrontModule
namespace EdgeFn
theorem bridgeElimination : Hx:=
 LC Jb (Jc Iz Hv Hu He (Jd Iy He))
end EdgeFn
end BridgeModel

open PEqualNP.MetaComplexity
open BridgeModel.EdgeFn (DeepHyp zeroOn bridgeElimination)
open BridgeModel.Helpers.Readers (PairFunnel)

abbrev Inputs := Fin 10 → Bool

def core (x : Inputs) : Bool :=
  (x 2 && x 5) || (x 2 && x 8) || (x 3 && x 6) || (x 3 && x 7) ||
  (x 5 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)

def target (x : Inputs) : Bool :=
  (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 5) || (x 2 && x 8) ||
  (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 9) || (x 5 && x 6) || (x 5 && x 8) ||
  (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)

def twins : Finset (Fin 10) := {0, 1}

def selected (a : Finset (Fin 10)) : Inputs := fun i => decide (i ∈ a)

def compact : Fin 10 → Fin 7 := ![0, 0, 2, 6, 0, 0, 3, 5, 1, 4]

def stem (x : Inputs) : Bool := core x || (x 4 && x 9)

def rootOn (x : Inputs) : Bool := core x || x 4

def offTwin (w : Fin 10) (x : Inputs) : Bool := core x || (x 4 && (x w || x 9))

def onTwin (w : Fin 10) (x : Inputs) : Bool := rootOn x || x w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma core_lower (s : ℕ) (h : HasCircuitSize 10 core s) : 12 ≤ s := by
  have smaller := BridgeModel.Helpers.PermInputs.relabel_size compact core s h
  have rel : (fun x : Fin 7 → Bool => core (x ∘ compact)) = Cert.f20 :=
    funext (by decide +kernel)
  rw [rel] at smaller
  exact Cert.lb20 s smaller

lemma addInput {F : Inputs → Bool} (v : Fin 10) (lower : ℕ) (positive : 0 < lower)
    (dep : ∃ x, F (Function.update x v (Bool.not (x v))) ≠ F x)
    (nc : ∃ x y, F (Function.update x v false) ≠ F (Function.update y v false))
    (base : ∀ k, HasCircuitSize 10 (fun x => F (Function.update x v false)) k → lower ≤ k)
    (s : ℕ) (h : HasCircuitSize 10 F s) : lower + 1 ≤ s := by
  obtain ⟨C, fan, size, computes⟩ := h
  have fits : HasCircuitSize 10 F ((s - 1) + 1) := ⟨C, fan, by omega, computes⟩
  have bound := base (s - 1) (BridgeModel.Helpers.Forest.one_gate_at 9 F v false (s - 1) dep nc fits)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma stem_lower (s : ℕ) (h : HasCircuitSize 10 stem s) : 13 ≤ s := by
  refine addInput 4 12 (by decide) ⟨selected {9}, by decide⟩
    ⟨selected ∅, selected {2, 5}, by decide⟩ ?_ s h
  intro k hk
  have e : (fun x : Inputs => stem (Function.update x 4 false)) = core := funext (by decide +kernel)
  rw [e] at hk
  exact core_lower k hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma rootOn_lower (s : ℕ) (h : HasCircuitSize 10 rootOn s) : 13 ≤ s := by
  refine addInput 4 12 (by decide) ⟨selected ∅, by decide⟩
    ⟨selected ∅, selected {2, 5}, by decide⟩ ?_ s h
  intro k hk
  have e : (fun x : Inputs => rootOn (Function.update x 4 false)) = core := funext (by decide +kernel)
  rw [e] at hk
  exact core_lower k hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma onTwin_lower (w : Fin 10) (hw : w ∈ twins) (s : ℕ)
    (h : HasCircuitSize 10 (onTwin w) s) : 14 ≤ s := by
  have dep : ∃ x, onTwin w (Function.update x w (Bool.not (x w))) ≠ onTwin w x := by
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨selected ∅, by decide⟩
  have nc : ∃ x y, onTwin w (Function.update x w false) ≠ onTwin w (Function.update y w false) := by
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  have eq : (fun x : Inputs => onTwin w (Function.update x w false)) = rootOn := by
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact funext (by decide +kernel)
  refine addInput w 13 (by decide) dep nc ?_ s h
  intro k hk
  rw [eq] at hk
  exact rootOn_lower k hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma offTwin_lower (w : Fin 10) (hw : w ∈ twins) (s : ℕ)
    (h : HasCircuitSize 10 (offTwin w) s) : 15 ≤ s := by
  have dep : ∃ x, offTwin w (Function.update x w (Bool.not (x w))) ≠ offTwin w x := by
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨selected {4}, by decide⟩
  have nc : ∀ b, ∃ x y, offTwin w (Function.update x w b) ≠ offTwin w (Function.update y w b) := by
    intro b
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> cases b <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  obtain ⟨b, k, save, small⟩ := BridgeModel.Helpers.PermInputs.gate_elim_at 9 (offTwin w) w s dep nc h
  cases b
  · have e : (fun x : Inputs => offTwin w (Function.update x w false)) = stem := by
      simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact funext (by decide +kernel)
    rw [e] at small
    have := stem_lower k small
    omega
  · have e : (fun x : Inputs => offTwin w (Function.update x w true)) = rootOn := by
      simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact funext (by decide +kernel)
    rw [e] at small
    have := rootOn_lower k small
    omega

def window (v w : Fin 10) (x : Inputs) : Inputs :=
  Function.update (Function.update x w (Bool.not (x 4))) v false

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma deep_twins : DeepHyp target twins := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro v hv b
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases b <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  · intro v hv w hw ne
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (ne rfl).elim
    · unfold PairFunnel
      decide +kernel
    · unfold PairFunnel
      decide +kernel
    · exact (ne rfl).elim
  · intro v hv
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have win : ∀ x : Inputs, target (zeroOn twins x) = false →
          (∀ i, i ∉ twins → window 0 1 x i = x i) ∧ window 0 1 x 0 = false ∧
          target (window 0 1 x) = false ∧ target (Function.update (window 0 1 x) 0 true) = true := by
        decide +kernel
      exact fun x hx => ⟨window 0 1 x, win x hx⟩
    · have win : ∀ x : Inputs, target (zeroOn twins x) = false →
          (∀ i, i ∉ twins → window 1 0 x i = x i) ∧ window 1 0 x 1 = false ∧
          target (window 1 0 x) = false ∧ target (Function.update (window 1 0 x) 1 true) = true := by
        decide +kernel
      exact fun x hx => ⟨window 1 0 x, win x hx⟩
  · decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma target_lower (s : ℕ) (hs : HasCircuitSize 10 target s) : 18 ≤ s := by
  obtain ⟨v, hv, drop⟩ := bridgeElimination 9 target twins s deep_twins (by decide) hs
  have eqs : ∃ w ∈ twins,
      (fun x : Inputs => target (Function.update x v false)) = offTwin w ∧
      (fun x : Inputs => target (Function.update x v true)) = onTwin w := by
    simp only [twins, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨1, by decide, funext (by decide +kernel), funext (by decide +kernel)⟩
    · exact ⟨0, by decide, funext (by decide +kernel), funext (by decide +kernel)⟩
  obtain ⟨w, hw, hf, ht⟩ := eqs
  rcases drop with ⟨k, save, small⟩ | ⟨k, save, small⟩
  · rw [hf] at small
    have := offTwin_lower w hw k small
    omega
  · rw [ht] at small
    have := onTwin_lower w hw k small
    omega

end PEqualNP.Outside.L_meta_136588

theorem PEqualNP.Outside.L_meta_136588 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 5) || (x 2 && x 8) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 9) || (x 5 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)) t → 18 ≤ t := by
  exact PEqualNP.Outside.L_meta_136588.target_lower
