import Mathlib
import PEqualNP.Defs

-- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2 lean/PEqualNP/Outside/L_meta_982.lean
-- Accepted lower conjunct 20, with its three used base entries.
namespace PEqualNP.Outside.L_meta_136254.Core
abbrev Bb:=Bool
abbrev Ff:=Fin
abbrev Ll:=List
abbrev Lg:=Ll PEqualNP.CircuitLowerBounds.Gate
abbrev Lb:=Ll Bb
open Function (update update_comp_equiv update_of_ne)
open Nat (land shiftRight shiftLeft testBit_eq_decide_div_mod_eq testBit_shiftLeft exists_eq_add_of_le)
open List (ofFn getD_eq_default getD_eq_getElem mem_cons_of_mem map_congr_left)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma bFT:(false=true)=False:=Bool.false_eq_true
lemma bTA {b:Bb}:(true&&b)=b:=Bool.true_and b
lemma bOT {a b:Bb}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma bAT {a b:Bb}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma bNF:(!false)=true:=Bool.not_false
lemma bNT {b:Bb}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma lAA {α:Type _} (l1 l2 l3:Ll α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma lMC {α β:Type _} {f:α->β} {a:α} {l:Ll α}:(a::l).map f=f a::l.map f:=List.map_cons
lemma lMM {α:Type _} {a b:α} {l:Ll α}:a ∈ b::l ↔ a=b\/a ∈ l:=List.mem_cons
lemma lLC {α:Type _} {a:α} {l:Ll α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:Ll α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma lRC {α:Type _} {a:α} {l:Ll α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma lFC {α β:Type _} {f:α->β->β} {b:β} {a:α} {l:Ll α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma lAL {α:Type _} {p:α->Bb} {l:Ll α}:l.all p=true ↔ ∀ x ∈ l,p x=true:=List.all_eq_true
lemma lAN {α:Type _} {p:α->Bb} {l:Ll α}:l.any p=true ↔ ∃ x ∈ l,p x=true:=List.any_eq_true
lemma nTB {n i:Nat}:(2 ^ n - 1).testBit i=decide (i < n):=by simp [Nat.testBit_two_pow_sub_one]
lemma nEQ {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma nTO {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp [Nat.testBit_or]
lemma nTA {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp [Nat.testBit_and]
lemma nTX {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^ y.testBit i):=by simp [Nat.testBit_xor]
lemma nTS {x k i:Nat}:(x >>> k).testBit i=x.testBit (k+i):=by simp [Nat.testBit_shiftRight]
lemma nLO {x y:Nat}:Nat.lor x y=x|||y:=Nat.lor_eq
lemma nLA {x y:Nat}:land x y=x&&&y:=Nat.land_eq
lemma nXO {x y:Nat}:Nat.xor x y=x^^^y:=Nat.xor_eq
lemma nZT {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma fUN {α:Type _} [DecidableEq α] {β:α->Sort _} {f:∀ a,β a} {a b:α} {v:β a} (h:b≠a):update f a v b=f b:=update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β:α->Sort _} {f:∀ a,β a} {a:α} {v:β a}:update f a v a=v:=Function.update_self a v f
lemma lMA {α β:Type _} {f:α->β} {l1 l2:Ll α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma lLM {α β:Type _} (f:α->β) {l:Ll α}:(l.map f).length=l.length:=List.length_map f
lemma lRR {α:Type _} {l:Ll α}:l.reverse.reverse=l:=List.reverse_reverse l
lemma lANil {α:Type _} {l:Ll α}:l++[]=l:=List.append_nil l
lemma lCA {α:Type _} {a:α} {l1 l2:Ll α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma lPM {α:Type _} {a:α} {l₁ l₂:Ll α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma nAC (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma nAZ {a:Nat}:a+0=a:=Nat.add_zero a
lemma nZL (a:Nat):0<=a:=Nat.zero_le a
lemma bOS {a:Bb}:(a||a)=a:=Bool.or_self a
lemma bOTR {a:Bb}:(a||true)=true:=Bool.or_true a
lemma bTOR {a:Bb}:(true||a)=true:=Bool.true_or a
lemma bATR {a:Bb}:(a&&true)=a:=Bool.and_true a
lemma bBT {a:Bb}:(a ^^ true)=!a:=Bool.bne_true a
lemma n2P (n:Nat):0 < 2 ^ n:=Nat.two_pow_pos n
lemma lMMp {α β γ:Type _} {g:β->γ} {f:α->β} {l:Ll α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma fCD {α β γ:Type _} (f:β->γ) (g:α->β):f ∘ g=fun x=>f (g x):=Function.comp_def f g
lemma lPR {α:Type _} (l:Ll α):l.Perm l:=List.Perm.refl l
lemma lGD {α:Type _} (l:Ll α) (d:α) {i:Nat} (h:l.length<=i):l.getD i d=d:=getD_eq_default l d h
lemma lPC {α:Type _} (x:α) {l1 l2:Ll α} (h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
abbrev BFn (n:ℕ):=(Ff n->Bb)->Bb
def q3 (gs:Lg) (w:Lb):Lb:=
 gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
lemma zd (gs gs':Lg) (w:Lb):
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:Lg):∀ w:Lb,
   ∃ t:Lb,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil=>intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih=>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:Lg) (w:Lb):
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
lemma ve (gs:Lg) (w:Lb) (i:ℕ) (h:i < w.length):
   (q3 gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=y1 gs w
 rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop:=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:Ll α) (S d:α) (j:ℕ) (h:j≠L.length):
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:Ll α) (S d:α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:Ll α) (S d:α) (k:ℕ) (h:L.length=k):
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n:ℕ} (L:Ll (Finset (Ff n))) (g:Gate):Finset (Ff n):=
 (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n:ℕ} (l:Ll ℕ) (F:ℕ->Finset (Ff n)) (i:Ff n):
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil=>simp
 | cons b l ih=>simp [ih]
lemma kf {n:ℕ} (L:Ll (Finset (Ff n))) (g:Gate) (i:Ff n):
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅:=
 q71 _ _ _
def zb {n:ℕ} (gs:Lg) (L:Ll (Finset (Ff n))):Ll (Finset (Ff n)):=
 gs.foldl (fun L g=>L++[yb L g]) L
def qr (n:ℕ):Ll (Finset (Ff n)):=ofFn fun i:Ff n=>{i}
def q207 {n:ℕ} (x y:Ff n->Bb) (L:Ll (Finset (Ff n))) (w w':Lb):Prop:=
 L.length=w.length/\w.length=w'.length/\
   ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n:ℕ} (x y:Ff n->Bb) (gs:Lg):
   ∀ (L:Ll (Finset (Ff n))) (w w':Lb),q207 x y L w w' ->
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
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply map_congr_left
     intro a ha
     exact h3 a (fun i hi=>hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n:ℕ} (x y:Ff n->Bb):
   q207 x y (qr n) (ofFn x) (ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def Cnt {n:ℕ} (t:ℕ) (L:Ll (Finset (Ff n))):Prop:=
 ∀ W:Finset ℕ,(W.biUnion fun j=>L.getD j ∅).card<=t+W.card
lemma q166 {n:ℕ}:Cnt 0 (qr n):=by
 intro W
 refine le_trans Finset.card_biUnion_le ?_
 rw [zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _
 by_cases hjn:j < n
 . simp [qr,hjn]
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q194 {n:ℕ} (t:ℕ) (L:Ll (Finset (Ff n))) (g:Gate) (hg:g.inputs.length<=2)
   (h:Cnt t L):Cnt (t+1) (L++[yb L g]):=by
 intro W
 by_cases hW:L.length ∈ W
 . have ad:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
       ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j=>L.getD j ∅):=by
     intro i hi
     rw [Finset.mem_biUnion] at hi ⊢
     obtain ⟨j,hjW,hij⟩:=hi
     by_cases hjl:j=L.length
     . subst hjl
       rw [z0] at hij
       obtain ⟨a,ha,hia⟩:=(kf L g i).1 hij
       exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
     . rw [q8 _ _ _ _ hjl] at hij
       exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
   have gX:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card - 1)+2:=by
     refine le_trans (Finset.card_union_le _ _) ?_
     rw [Finset.card_erase_of_mem hW]
     exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
   have gl:1<=W.card:=Finset.card_pos.2 ⟨_,hW⟩
   have:=h (W.erase L.length ∪ g.inputs.toFinset)
   have:=Finset.card_le_card ad
   omega
 . have aF:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
       = (W.biUnion fun j=>L.getD j ∅):=by
     apply Finset.biUnion_congr rfl
     intro j hj
     exact q8 _ _ _ _ (fun e=>hW (e ▸ hj))
   rw [aF]
   have:=h W
   omega
lemma q118 {n:ℕ} (gs:Lg):∀ (t:ℕ) (L:Ll (Finset (Ff n))),
   (∀ g ∈ gs,Ok g)->Cnt t L->Cnt (t+gs.length) (zb gs L):=by
 induction gs with
 | nil=>intro t L _ h;exact h
 | cons g gs ih=>
   intro t L hok h
   have:=ih (t+1) (L++[yb L g]) (fun g' hg' => hok g' (mem_cons_of_mem _ hg'))
     (q194 t L g (hok g List.mem_cons_self).2 h)
   rw [lLC,show t+(gs.length+1)=t+1+gs.length by omega]
   exact this
lemma q117 (n:ℕ) (f:(Ff n->Bb)->Bb) (T:Finset (Ff n))
   (au:∀ i ∈ T,∃ x:Ff n->Bb,f (update x i (!x i))≠f x)
   (s:ℕ) (h:HasCircuitSize n f s):T.card<=s+1:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have eE:C.gates.length<=s:=hsz
 set S:=(zb C.gates (qr n)).getD C.output ∅ with hS
 have bb:T ⊆ S:=by
   intro i hiT
   by_contra hi
   obtain ⟨x,hx⟩:=au i hiT
   apply hx
   have eO:=(k6 (update x i (!x i)) x C.gates _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠i:=fun e=>hi (e ▸ hk)
       simp [fUN this])
   rw [← hev,← hev]
   exact eO
 have hc:=q118 C.gates 0 (qr n) ok q166 {C.output}
 simp only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] at hc
 rw [← hS] at hc
 have:=Finset.card_le_card bb
 omega
def vg (g:Gate):Gate:=
 match g.op with
 | GateOp.not=>⟨GateOp.not,g.inputs.take 1⟩
 | _=>g
lemma q107 (g:Gate) (F:ℕ->Bb):
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,ac⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,ac⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),ac⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _=> ?_⟩ <;> simp [vg] <;> omega
lemma jd (gs:Lg):∀ w:Lb,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil=>intro w;rfl
 | cons g gs ih=>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i=>w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bb ℕ
def ze (w:Lb):Stat->Bb
 | Sum.inl c=>c
 | Sum.inr j=>w.getD j false
def qn (m:ℕ):Stat->Prop
 | Sum.inl _=>True
 | Sum.inr j=>j < m
def wr (m:ℕ):Ll Stat->Option Gate × Stat
 | []=>(none,Sum.inl true)
 | Sum.inl c::_=>(none,Sum.inl (!c))
 | Sum.inr j::_=>(some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m:ℕ):Ll Stat->Option Gate × Stat
 | []=>(none,Sum.inl true)
 | [Sum.inl c]=>(none,Sum.inl c)
 | [Sum.inr j]=>(none,Sum.inr j)
 | [Sum.inl c,Sum.inl d]=>(none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j]=>(none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c]=>(none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k]=>(some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _=>(none,Sum.inl false)
def ji (m:ℕ):Ll Stat->Option Gate × Stat
 | []=>(none,Sum.inl false)
 | [Sum.inl c]=>(none,Sum.inl c)
 | [Sum.inr j]=>(none,Sum.inr j)
 | [Sum.inl c,Sum.inl d]=>(none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j]=>(none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c]=>(none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k]=>(some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _=>(none,Sum.inl false)
def qg (op:GateOp) (m:ℕ) (ins:Ll Stat):Option Gate × Stat:=
 match op with
 | GateOp.and=>ko m ins
 | GateOp.or=>ji m ins
 | GateOp.not=>wr m ins
 | _=>(none,Sum.inl false)
def q161 (m:ℕ) (g:Gate):Prop:=
 (g.op=GateOp.not/\∃ j,j < m/\g.inputs=[j]) \/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\∃ j k,j < m/\k < m/\g.inputs=[j,k])
lemma j2 {m:ℕ} {g:Gate} (h:q161 m g):∀ a ∈ g.inputs,a < m:=by
 rcases h with ⟨_,j,hj,aZ⟩ | ⟨_,j,k,hj,hk,aZ⟩
 . intro a ha;simp [aZ] at ha;omega
 . intro a ha;simp [aZ] at ha;rcases ha with rfl | rfl <;> omega
def yq (n:ℕ) (gs:Lg):Prop:=
 ∀ p g,gs[p]?=some g->q161 (n+p) g
lemma q151 (op:GateOp) (m:ℕ) (ins:Ll Stat):
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp [wr] at hg <;> (subst hg;simp [Ok])
 . simp at hg
 . simp at hg
lemma q80 (op:GateOp) (m:ℕ) (ins:Ll Stat)
   (hv:∀ s ∈ ins,qn m s):
   ∀ g ∈ (qg op m ins).1,q161 m g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg
   subst hg
   exact Or.inr ⟨Or.inl rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg
   subst hg
   exact Or.inr ⟨Or.inr rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [wr] at hg
   subst hg
   exact Or.inl ⟨rfl,_,hv (Sum.inr _) (by simp),rfl⟩
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m:ℕ) (ins:Ll Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (ac:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins):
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
   (w:Lb) (ins:Ll Stat) (ac:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s):
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2/\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at ac
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at ac
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n:ℕ) (acc:Ll Stat × Lg) (g:Gate):Ll Stat × Lg:=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList)
def elim (n:ℕ) (gs:Lg) (acc:Ll Stat × Lg):Ll Stat × Lg:=
 gs.foldl (qa n) acc
lemma k4 (n:ℕ) (g:Gate) (gs:Lg) (acc:Ll Stat × Lg):
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n:ℕ) (pre post:Lg) (acc:Ll Stat × Lg):
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil=>intro acc;rfl
 | cons g gs ih=>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k:ℕ) (d:Stat) (gs:Lg):∀ acc:Ll Stat × Lg,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil=>intro acc _;rfl
 | cons g gs ih=>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil=>intro acc h;exact h
 | cons g gs ih=>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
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
lemma zt (n k:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c)->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih=>
   intro acc hok hk hc eK
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have bv:=hok g List.mem_cons_self
     have dq:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact bv.1.1
       . simpa using bv.1.2
       . intro h;simpa using bv.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [dq];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have fI:∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=eK
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       fI
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_=>trivial
 | Sum.inr _,hj=>lt_of_lt_of_le hj h
lemma jg (w t:Lb):∀ s:Stat,qn w.length s->
   ze (w++t) s=ze w s
 | Sum.inl _,_=>rfl
 | Sum.inr _,hj=>List.getD_append _ _ _ _ hj
def Inv (n:ℕ) (y:Lb) (w:Lb) (acc:Ll Stat × Lg):Prop:=
 acc.1.length=w.length/\∀ i:ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false))/\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n:ℕ) (y:Lb) (hy:y.length=n) (gs:Lg):
   ∀ (w:Lb) (acc:Ll Stat × Lg),(∀ g ∈ gs,Ok g)->Inv n y w acc->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=>intro w acc _ h;exact h
 | cons g gs ih=>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with hins
   have co:=hok g List.mem_cons_self
   have hs:=kn g.op co.1 w' ins (by simpa [hins] using co.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have fr:ins.map (ze w')=g.inputs.map fun i=>w.getD i false:=by
     rw [hins,lMMp]
     apply map_congr_left
     intro a _
     exact (hi a).2
   have bE:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false))/\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [bE,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,fr]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
lemma q100 (n:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
   (∀ g ∈ gs,Ok g)->(∀ i,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)))->
   yq n acc.2->yq n (elim n gs acc).2:=by
 induction gs with
 | nil=>intro acc _ _ hc;exact hc
 | cons g gs ih=>
   intro acc hok hv hc
   have ae:=ih (qa n acc g) (fun g' hg' => hok g' (mem_cons_of_mem _ hg'))
   apply ae
   . intro i
     set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with hins
     have co:=hok g List.mem_cons_self
     have hs:=kn g.op co.1 (List.replicate (n+acc.2.length) false) ins
       (by simpa [hins] using co.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         simpa using hv a)
     simp only [List.length_replicate] at hs
     show qn (n+(acc.2++_).length) ((acc.1++[_]).getD i (Sum.inl false))
     rw [lLA,← nAA]
     by_cases hil:i=acc.1.length
     . subst hil;rw [z0];exact hs.1
     . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
   . intro p g' hp
     simp only [qa] at hp
     by_cases av:p < acc.2.length
     . rw [List.getElem?_append_left av] at hp
       exact hc p g' hp
     . rw [List.getElem?_append_right (by omega)] at hp
       set r:=qg g.op (n+acc.2.length)
         (g.inputs.map fun i=>acc.1.getD i (Sum.inl false)) with hr
       cases ho:r.1 with
       | none=>simp [ho] at hp
       | some g0=>
         rw [ho] at hp
         have gN:p - acc.2.length=0:=by
           have:=(List.getElem?_eq_some_iff.1 hp).1
           simp at this;omega
         have be:p=acc.2.length:=by omega
         rw [gN] at hp
         simp at hp
         subst hp
         rw [be]
         exact q80 g.op (n+acc.2.length) _ (by
           intro s hs
           obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
           exact hv a) g0 (by rw [← hr,ho];rfl)
def qd (n:ℕ) (b:Bb):Ll Stat:=
 ofFn (fun i:Ff n=>Sum.inr (i:ℕ))++[Sum.inl b]
lemma kp (n:ℕ) (b:Bb):
   (qd n b).getD n (Sum.inl false)=Sum.inl b:=
 z2 _ _ _ _ (by simp)
lemma q159 (n:ℕ) (b:Bb) (y:Ff n->Bb):
   Inv n (ofFn y) (ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(ofFn (fun i:Ff n=>(Sum.inr (i:ℕ):Stat))).length=n:=by simp
 have l2:(ofFn y).length=n:=by simp
 by_cases aZ:i=n
 . subst aZ
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases av:i < n
   . simp [av,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n:ℕ) (y:Ff n->Bb) (b:Bb):
   ofFn (Fin.snoc y b:Ff (n+1)->Bb)=ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n:ℕ) (gs:Lg):∀ L:Ll (Finset (Ff (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j:ℕ,j≠n->Fin.last n ∉ L.getD j ∅)->
   ∀ j:ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
   intro L ck h
   apply ih (L++[yb L g]) (fun g' hg' => ck g' (mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro aV
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 aV
     exact h a (fun e=>ck g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j:ℕ) (h:j < m):
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n:ℕ):∀ j:ℕ,j≠n->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases av:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,av⟩}:=q74 (n+1) j av
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n:ℕ) (f:(Ff (n+1)->Bb)->Bb) (b:Bb) (s:ℕ)
   (au:∃ x:Ff (n+1)->Bb,f (update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (aG:∃ y y':Ff n->Bb,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s):
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Ff n->Bb=>f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have eE:C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have bv:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have cx:∀ x:Ff (n+1)->Bb,(q3 gs (ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have bn:∀ y:Ff n->Bb,
     Inv n (ofFn y) (q3 gs (ofFn (Fin.snoc y b:Ff (n+1)->Bb))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg=>(bv g hg).1) (q159 n b y)
 have al:∀ y:Ff n->Bb,
     ze (q3 acc.2 (ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((bn y).2 C.output).2,cx]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c=>
   exfalso
   obtain ⟨y,y',ai⟩:=aG
   apply ai
   rw [← al y,← al y',hst];rfl
 | inr j=>
   have ac:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) bv (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have cC:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b:=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:Lg))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=au
       apply hx
       have fT:=jr n gs (qr (n+1)) hread (yi n) C.output cC
       have eO:=(k6 (update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e=>fT (e ▸ hk)
           simp [fUN this])
       rw [← cx,← cx]
       exact eO
   refine ⟨acc.2.length,ac,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=al y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m:ℕ) (ins:Ll Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (ac:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bb)
   (ej:op=GateOp.and->b=false) (fV:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=ej rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=fV rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n:ℕ) (acc:Ll Stat × Lg) (g:Gate) (hg:NOk g) (k:ℕ)
   (hk:k ∈ g.inputs) (c:Bb) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c):
   (qa n acc g).2.length=acc.2.length:=by
 have dq:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [dq];simp
def wl (g:Gate):Bb:=
 match g.op with
 | GateOp.or=>true
 | _=>false
lemma q90 (n:ℕ) (acc:Ll Stat × Lg) (g:Gate) (hg:NOk g) (k:ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)):
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=>by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n:ℕ} (pre post:Lg) (L:Ll (Finset (Ff n))):
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n:ℕ} (gs:Lg):∀ L:Ll (Finset (Ff n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil=>intro L;rfl
 | cons g gs ih=>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n:ℕ) (D:ℕ->Prop) (gs:Lg):
   ∀ L:Ll (Finset (Ff (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j:ℕ,¬ D j->Fin.last n ∉ L.getD j ∅)->
   ∀ j:ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih=>
   intro L ck h
   apply ih (L++[yb L g]) (fun g' hg' => ck g' (mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro aV
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 aV
     exact h a (ck g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n:ℕ) (gs:Lg) (bv:∀ g ∈ gs,NOk g) (o:ℕ)
   (au:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (cC:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c):
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have ba:o≠n:=by
   intro e
   apply cC false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o ba au
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have dJ:NOk g:=bv g hg
 have fl:∀ g' ∈ pre,NOk g':=fun g' h=>bv g' (List.mem_append_left _ h)
 have dv:∀ g' ∈ post,NOk g' :=
   fun g' h=>bv g' (List.mem_append_right _ (mem_cons_of_mem _ h))
 have bf:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g):=
   fun b=>by rw [jz,k4]
 have fA:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have fz:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have gk:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length:=
   fun b=>q29 n pre (qd n b,[])
 have fB:=fun b=>vs n (elim n pre (qd n b,[])) g dJ n hng b (fA b)
 have fC:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,fz b]
 have gw:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [fz b];omega)]
   exact fA b
 have hF:=fun b=>q29 n post (qa n (elim n pre (qd n b,[])) g)
 have ac:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length:=
     zt n n pre (qd n false,[]) fl (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=fB false
   rw [bf,ac]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) dv
     (by rw [fC];omega) ⟨false,gw false⟩ h2
   have:=gk false
   have:=fB false
   rw [bf,ac]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g dJ n hng
   (fA (wl g))
 rw [fz (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) dv
     (by rw [fC];omega) ⟨c,hc⟩ h3
   have:=gk (wl g)
   have:=fB (wl g)
   rw [bf,ac]
   omega
 . exfalso
   have gM:o≠n+1+pre.length:=by
     intro e
     apply cC (wl g) c
     rw [bf,e,wy n _ _ post _ (by rw [fC];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at au
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have gx:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j=>j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [ba,gM]) au
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have gn:j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e=>hj (Or.inl e)
       . exact fun e=>hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [gx];exact gn.2)]
     exact hL j gn.1
lemma q114 (n:ℕ) (f:(Ff (n+1)->Bb)->Bb) (s:ℕ)
   (au:∃ x:Ff (n+1)->Bb,f (update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (aG:∀ b:Bb,∃ y y':Ff n->Bb,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s):
   ∃ (b:Bb) (s' : ℕ),s'+2<=s/\
     HasCircuitSize n (fun y:Ff n->Bb=>f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have eE:C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have bv:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have cx:∀ x:Ff (n+1)->Bb,(q3 gs (ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have bn:∀ (b:Bb) (y:Ff n->Bb),
     Inv n (ofFn y) (q3 gs (ofFn (Fin.snoc y b:Ff (n+1)->Bb)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg=>(bv g hg).1) (q159 n b y)
 have al:∀ (b:Bb) (y:Ff n->Bb),
     ze (q3 (elim n gs (qd n b,[])).2 (ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((bn b y).2 C.output).2,cx]
 have cC:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',ai⟩:=aG b
   apply ai
   rw [← al b y,← al b y',hst];rfl
 have fq:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra fT
   obtain ⟨x,hx⟩:=au
   apply hx
   have eO:=(k6 (update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e=>fT (e ▸ hk)
       simp [fUN this])
   rw [← cx,← cx]
   exact eO
 obtain ⟨b,hb⟩:=q173 n gs bv C.output fq cC
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c=>exact absurd hst (cC b c)
 | inr j=>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=al b y
   rw [hst] at this
   exact this
def wmap (n m:ℕ) (π:Ff n->Ff m) (w:ℕ):ℕ:=
 if h:w < n then (π ⟨w,h⟩:ℕ) else w - n+m
def jt (n m:ℕ) (π:Ff n->Ff m) (g:Gate):Gate:=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m:ℕ) (π:Ff n->Ff m) (C:Circuit):Circuit:=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:Lb) (g:Gate):Lb:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def Rel (n m:ℕ) (π:Ff n->Ff m) (W W':Lb):Prop:=
 n<=W.length/\W'.length+n=W.length+m/\
   ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m:ℕ) (π:Ff n->Ff m) (W W':Lb) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i=>W'.getD i false)
     = g.op.eval (g.inputs.map fun i=>W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have av:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ av,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have bZ:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m:ℕ) (π:Ff n->Ff m) (gs:Lg):
   ∀ W W':Lb,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil=>intro W W' h;exact h
 | cons g gs ih=>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m:ℕ) (π:Ff n->Ff m) (x:Ff m->Bb):
   Rel n m π (ofFn (x ∘ π)) (ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [getD_eq_getElem _ _ (by simp),getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m:ℕ} (π:Ff n->Ff m) (h:(Ff n->Bb)->Bb) (s:ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=>h (x ∘ π)) s:=by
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
lemma ks (n:ℕ) (p:Ff (n+1)) (x:Ff (n+1)->Bb) (b:Bb):
   (Fin.snoc (fun j:Ff n=>x (Equiv.swap p (Fin.last n) j.castSucc)) b:
       Ff (n+1)->Bb) ∘ (Equiv.swap p (Fin.last n))
     = update x p b:=by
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
lemma q70 (n:ℕ) (f:(Ff (n+1)->Bb)->Bb) (p:Ff (n+1)) (b:Bb) (s:ℕ)
   (au:∃ x:Ff (n+1)->Bb,f (update x p (!x p))≠f x)
   (aG:∃ x y:Ff (n+1)->Bb,
     f (update x p b)≠f (update y p b))
   (h:HasCircuitSize (n+1) f s):
   ∃ s' : ℕ,s'+1<=s/\
     HasCircuitSize (n+1) (fun x=>f (update x p b)) s':=by
 set σ:Equiv.Perm (Ff (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h
 have gb:∀ x:Ff (n+1)->Bb,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have eD:σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have cY:∃ x:Ff (n+1)->Bb,
     (fun x=>f (x ∘ σ)) (update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x=>f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=au
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [update_comp_equiv,eD,gb]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have cA:∃ y y':Ff n->Bb,
     (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,ct⟩:=aG
   refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact ct
 obtain ⟨s',hs,h'⟩:=q115 n _ b s cY cA hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Ff n=>σ j.castSucc) _ s' h'
 have e:(fun x:Ff (n+1)->Bb=>
     (fun y:Ff n->Bb=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Ff n=>σ j.castSucc))
     = fun x=>f (update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n:ℕ) (f:(Ff (n+1)->Bb)->Bb) (p:Ff (n+1)) (s:ℕ)
   (au:∃ x:Ff (n+1)->Bb,f (update x p (!x p))≠f x)
   (aG:∀ b:Bb,∃ x y:Ff (n+1)->Bb,
     f (update x p b)≠f (update y p b))
   (h:HasCircuitSize (n+1) f s):
   ∃ (b:Bb) (s' : ℕ),s'+2<=s/\
     HasCircuitSize (n+1) (fun x=>f (update x p b)) s':=by
 set σ:Equiv.Perm (Ff (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h
 have gb:∀ x:Ff (n+1)->Bb,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have eD:σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have cY:∃ x:Ff (n+1)->Bb,
     (fun x=>f (x ∘ σ)) (update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x=>f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=au
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [update_comp_equiv,eD,gb]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have cA:∀ b:Bb,∃ y y':Ff n->Bb,
     (fun x=>f (x ∘ σ)) (Fin.snoc y b)≠(fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,ct⟩:=aG b
   refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact ct
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s cY cA hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Ff n=>σ j.castSucc) _ s' h'
 have e:(fun x:Ff (n+1)->Bb=>
     (fun y:Ff n->Bb=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Ff n=>σ j.castSucc))
     = fun x=>f (update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
def val (gs:Lg) (n:ℕ) (a:ℕ):BFn n:=
 fun x=>(q3 gs (ofFn x)).getD a false
lemma q172 (gs:Lg) (n:ℕ) (i:Ff n):val gs n i=fun x=>x i:=by
 funext x
 unfold val
 rw [ve _ _ _ (by simp)]
 simp
lemma q60 {α:Type} (gs:Ll α) (p:ℕ) (g:α) (hp:gs[p]?=some g):
   ∃ pre post,gs=pre++g::post/\pre.length=p:=by
 have av:p < gs.length:=(List.getElem?_eq_some_iff.1 hp).1
 have af:gs[p]=g:=(List.getElem?_eq_some_iff.1 hp).2
 refine ⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have h1:gs=gs.take p++gs.drop p:=(List.take_append_drop p gs).symm
 have h2:gs.drop p=gs[p]::gs.drop (p+1):=List.drop_eq_getElem_cons av
 exact h1.trans (by rw [h2,af])
lemma q103 (n:ℕ) (gs:Lg) (p:ℕ) (g:Gate) (hp:gs[p]?=some g)
   (av:∀ a ∈ g.inputs,a < n+p) (x:Ff n->Bb):
   val gs n (n+p) x=g.op.eval (g.inputs.map fun a=>val gs n a x):=by
 obtain ⟨pre,post,rfl,ac⟩:=q60 gs p g hp
 unfold val
 have h1:q3 (pre++g::post) (ofFn x)=q3 post
     (q3 pre (ofFn x)++
       [g.op.eval (g.inputs.map fun i=>(q3 pre (ofFn x)).getD i false)]):=by
   rw [zd];rfl
 have hl:(q3 pre (ofFn x)).length=n+p:=by
   rw [qu];simp [ac]
 rw [h1,ve _ _ _ (by simp [hl]),z2 _ _ _ _ hl]
 congr 1
 apply map_congr_left
 intro a ha
 have gW:=av a ha
 have e1:=ve post (q3 pre (ofFn x)++
       [g.op.eval (g.inputs.map fun i=>(q3 pre (ofFn x)).getD i false)]) a
       (by simp [hl];omega)
 rw [e1,List.getD_append _ _ _ _ (by omega)]
def vi (n:ℕ):Ll Stat:=ofFn fun i:Ff n=>Sum.inr (i:ℕ)
lemma q165 (n:ℕ) (y:Ff n->Bb):
   Inv n (ofFn y) (ofFn y) (vi n,[]):=by
 refine ⟨by simp [vi],?_⟩
 intro i
 by_cases av:i < n
 . simp [vi,av,qn,ze,q3]
 . rw [lGD _ _ (by simp [vi];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma q48 (n:ℕ) (f:BFn n) (s:ℕ)
   (aG:∃ y y':Ff n->Bb,f y≠f y') (h:HasCircuitSize n f s):
   ∃ gs o,yq n gs/\gs.length<=s/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have eE:C.gates.length<=s:=hsz
 set acc:=elim n C.gates (vi n,[]) with hacc
 have bn:∀ y:Ff n->Bb,Inv n (ofFn y) (q3 C.gates (ofFn y)) acc:=
   fun y=>j7 n _ (by simp) C.gates _ _ ok (q165 n y)
 have hcl:yq n acc.2:=by
   apply q100 n C.gates (vi n,[]) ok
   . intro i
     by_cases av:i < n
     . simp [vi,av,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
   . intro p g hp;simp at hp
 have ac:acc.2.length<=s:=by
   have:=q29 n C.gates (vi n,[])
   rw [← hacc] at this
   simp only [List.length_nil,zero_add] at this
   omega
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c=>
   exfalso
   obtain ⟨y,y',ai⟩:=aG
   apply ai
   have e1:=((bn y).2 C.output).2
   have e2:=((bn y').2 C.output).2
   rw [hst] at e1 e2
   have h1:(q3 C.gates (ofFn y)).getD C.output false=f y:=hev y
   have h2:(q3 C.gates (ofFn y')).getD C.output false=f y':=hev y'
   rw [← h1,← h2,← e1,← e2];rfl
 | inr j=>
   have hj:j < n+acc.2.length:=by
     obtain ⟨y,_,_⟩:=aG
     have:=((bn y).2 C.output).1
     rw [hst] at this
     exact this
   refine ⟨acc.2,j,hcl,ac,hj,?_⟩
   intro x
   have e1:=((bn x).2 C.output).2
   rw [hst] at e1
   exact e1.trans (hev x)
def qk {α:Type} (b:Bb) (x:α) (xs:Ll α):Ll α:=
 if b then x::xs else xs
lemma wd {α β:Type} (e:α->β) (b:Bb) (x:α) (xs:Ll α):
   (qk b x xs).map e=qk b (e x) (xs.map e):=by cases b <;> simp [qk]
lemma wa {α:Type} (b:Bb) (x a:α) (xs:Ll α):
   a ∈ qk b x xs ↔ (b=true/\a=x)\/a ∈ xs:=by cases b <;> simp [qk]
lemma q36 {α:Type} (b:Bb) (x:α) (xs:Ll α) (h:xs.Nodup) (hx:x ∉ xs):
   (qk b x xs).Nodup:=by
 cases b
 . simpa [qk] using h
 . simpa [qk] using And.intro hx h
def wn (n:ℕ) (gs:Lg) (o a:ℕ):Prop:=
 ∀ P:ℕ->Prop,P o->
   (∀ q g,gs[q]?=some g->P (n+q)->∀ u ∈ g.inputs,P u)->P a
lemma q34 (n:ℕ) (gs:Lg) (o:ℕ):wn n gs o o:=
 fun _ ho _=>ho
lemma q33 {n:ℕ} {gs:Lg} {o q u:ℕ} {g:Gate}
   (hq:gs[q]?=some g) (hr:wn n gs o (n+q)) (hu:u ∈ g.inputs):
   wn n gs o u:=
 fun P ho hs=>hs q g hq (hr P ho hs) u hu
lemma q66 {n:ℕ} {gs:Lg} {o a:ℕ} (h:wn n gs o a):
   a=o\/∃ q g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q):=by
 apply h (fun x=>x=o\/∃ q g,gs[q]?=some g/\x ∈ g.inputs/\wn n gs o (n+q))
 . exact Or.inl rfl
 . intro q g hq hP u hu
   refine Or.inr ⟨q,g,hq,hu,?_⟩
   rcases hP with rfl | ⟨q',g',hq',hin',hr'⟩
   . exact q34 n gs (n+q)
   . exact q33 hq' hr' hin'
def q11 (n:ℕ) (gs:Lg) (o p a:ℕ):Prop:=
 a=o\/∃ q,p<=q/\∃ g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def liveList (gs:Lg) (n o p:ℕ):Ll ℕ:=
 (List.range (n+p)).filter (fun a=>decide (q11 n gs o p a))
lemma qw (gs:Lg) (n o p a:ℕ):
   a ∈ liveList gs n o p ↔ a < n+p/\q11 n gs o p a:=by
 simp [liveList]
lemma vy (gs:Lg) (n o p:ℕ):(liveList gs n o p).Nodup:=
 List.Nodup.filter _ List.nodup_range
abbrev invF {n:ℕ}:BFn n->BFn n:=fun a x=> !a x
abbrev meetF {n:ℕ}:BFn n->BFn n->BFn n:=fun a b x=>a x&&b x
abbrev joinF {n:ℕ}:BFn n->BFn n->BFn n:=fun a b x=>a x||b x
lemma q73 (n:ℕ) (gs:Lg) (o:ℕ) (hcl:yq n gs)
   (p:ℕ) (g:Gate) (hg:gs[p]?=some g) (hr:wn n gs o (n+p)) (a:ℕ):
   a ∈ liveList gs n o (p+1) ↔
     a=n+p\/(a ∈ liveList gs n o p/\(a ∈ g.inputs->q11 n gs o (p+1) a)):=by
 rw [qw,qw]
 constructor
 . rintro ⟨av,hl⟩
   by_cases ha:a=n+p
   . exact Or.inl ha
   . refine Or.inr ⟨⟨by omega,?_⟩,fun _=>hl⟩
     rcases hl with h | ⟨q,hq,g',hg',aZ,hrq⟩
     . exact Or.inl h
     . exact Or.inr ⟨q,by omega,g',hg',aZ,hrq⟩
 . rintro (rfl | ⟨⟨av,hl⟩,himp⟩)
   . refine ⟨by omega,?_⟩
     rcases q66 hr with h | ⟨q,g',hg',aZ,hrq⟩
     . exact Or.inl h
     . refine Or.inr ⟨q,?_,g',hg',aZ,hrq⟩
       have:=j2 (hcl q g' hg') _ aZ
       omega
   . refine ⟨by omega,?_⟩
     rcases hl with h | ⟨q,hq,g',hg',aZ,hrq⟩
     . exact Or.inl h
     . by_cases fX:q=p
       . subst fX
         rw [hg] at hg'
         cases hg'
         exact himp aZ
       . exact Or.inr ⟨q,by omega,g',hg',aZ,hrq⟩
def gfn {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)):BFn n:=
 fun x=>A.any (fun a=>x a)||E.any (fun e=>x e.1&&x e.2)
def j9 {α:Type} [BEq α]:Ll α->Ll α->Ll α
 | [],acc=>acc.reverse
 | a::t,acc=>if acc.contains a then j9 t acc else j9 t (a::acc)
def q206 {α:Type} [BEq α] (l:Ll α):Ll α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀ (l acc:Ll α) (x:α),
   x ∈ j9 l acc ↔ x ∈ l\/x ∈ acc
 | [],acc,x=>by simp [j9]
 | a::t,acc,x=>by
   simp only [j9]
   by_cases h:acc.contains a=true
   . simp only [h,↓reduceIte,ww,lMM]
     have ha:a ∈ acc:=by simpa using h
     constructor
     . rintro (ht | hacc)
       . exact Or.inl (Or.inr ht)
       . exact Or.inr hacc
     . rintro ((rfl | ht) | hacc)
       . exact Or.inr ha
       . exact Or.inl ht
       . exact Or.inr hacc
   . simp only [h,bFT,↓reduceIte,ww,lMM]
     tauto
lemma q23 {α:Type} [DecidableEq α] (l:Ll α) (x:α):
   x ∈ q206 l ↔ x ∈ l:=by
 simpa [q206] using ww l [] x
def fix0A {n:ℕ} (A:Ll (Ff n)) (p:Ff n):Ll (Ff n):=
 A.filter (·!=p)
def fix0E {n:ℕ} (E:Ll (Ff n × Ff n)) (p:Ff n):Ll (Ff n × Ff n):=
 E.filter (fun e=>e.1!=p&&e.2!=p)
def nbrs {n:ℕ} (E:Ll (Ff n × Ff n)) (p:Ff n):Ll (Ff n):=
 E.filterMap (fun e=>if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def fix1A {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n):Ll (Ff n):=
 q206 (A++nbrs E p)
def fix1E {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n):Ll (Ff n × Ff n):=
 let A1:=fix1A A E p
 E.filter (fun e=>e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def Zn {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n):Bb:=
 A.contains p||
   (E.all (fun e=>e.1!=e.2)&&
     E.any (fun e=>(e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def Zt {n k:ℕ} (E:Ll (Ff n × Ff n)) (Eb:Ll (Ff k × Ff k)) (π:Ff n->Ff k):Bb:=
 E.all (fun e=>Eb.any (fun e' => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))&&
 Eb.all (fun e' => E.any (fun e=>(π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma q176 {n:ℕ} (A:Ll (Ff n)) (cN:A.Nodup):
   ∀ s:ℕ,HasCircuitSize n (gfn A []) s->A.length - 1<=s:=by
 intro s h
 have hd:=q117 n (gfn A []) A.toFinset (by
   intro i hi
   have gG:i ∈ A:=List.mem_toFinset.1 hi
   refine ⟨fun _=>false,?_⟩
   have h0:gfn A [] (fun _=>false)=false:=by simp [gfn]
   have h1:gfn A [] (update (fun _=>false) i true)=true:=by
     simp only [gfn,List.any_nil,Bool.or_false,lAN]
     exact ⟨i,gG,by simp⟩
   simpa [h0,h1]) s h
 rw [List.toFinset_card_of_nodup cN] at hd
 omega
lemma q99 {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n))
   (h:(!A.isEmpty||!E.isEmpty)=true):
   ∃ x y:Ff n->Bb,gfn A E x≠gfn A E y:=by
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
lemma q154 {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n)
   (h:Zn A E p=true):
   ∃ x:Ff n->Bb,gfn A E (update x p (!x p))≠gfn A E x:=by
 simp only [Zn,bOT,bAT,List.contains_eq_mem,decide_eq_true_eq,
   lAL,lAN,bne_iff_ne,beq_iff_eq,bNT,
   decide_eq_false_iff_not] at h
 rcases h with hpA | ⟨aA,⟨e,heE,⟨rfl,hqA⟩ | ⟨rfl,hqA⟩⟩⟩
 . refine ⟨fun _=>false,?_⟩
   have h0:gfn A E (fun _=>false)=false:=by simp [gfn]
   have h1:gfn A E (update (fun _=>false) p true)=true:=by
     simp only [gfn,bOT,lAN]
     exact Or.inl ⟨p,hpA,by simp⟩
   simpa [h0,h1]
 . have ai:e.1≠e.2:=aA e heE
   refine ⟨fun i=>decide (i=e.2),?_⟩
   have h0:gfn A E (fun i=>decide (i=e.2))=false:=by
     simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq=>hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact aA e' he' (h1.trans h2.symm)
   have h1:gfn A E (update (fun i=>decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Or.inr ⟨e,heE,?_,?_⟩
     . simp [ai]
     . simp [fUN (Ne.symm ai)]
   rw [h0,h1];decide
 . have ai:e.1≠e.2:=aA e heE
   refine ⟨fun i=>decide (i=e.1),?_⟩
   have h0:gfn A E (fun i=>decide (i=e.1))=false:=by
     simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq=>hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact aA e' he' (h1.trans h2.symm)
   have h1:gfn A E (update (fun i=>decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Or.inr ⟨e,heE,?_,?_⟩
     . simp [fUN ai]
     . simp [Ne.symm ai]
   rw [h0,h1];decide
lemma zo {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n):
   (fun x=>gfn A E (update x p false))=gfn (fix0A A p) (fix0E E p):=by
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix0A,fix0E,bOT,lAN,List.mem_filter,
   bAT,bne_iff_ne]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . by_cases dG:a=p
     . subst dG;simp at hxa
     . exact Or.inl ⟨a,⟨ha,dG⟩,by simpa [fUN dG] using hxa⟩
   . by_cases h1p:e.1=p
     . rw [h1p,fUS] at h1;cases h1
     . by_cases h2p:e.2=p
       . rw [h2p,fUS] at h2;cases h2
       . exact Or.inr ⟨e,⟨he,h1p,h2p⟩,
           by simpa [fUN h1p] using h1,
           by simpa [fUN h2p] using h2⟩
 . rintro (⟨a,⟨ha,dG⟩,hxa⟩ | ⟨e,⟨he,h1p,h2p⟩,h1,h2⟩)
   . exact Or.inl ⟨a,ha,by simpa [fUN dG] using hxa⟩
   . exact Or.inr ⟨e,he,
       by simpa [fUN h1p] using h1,
       by simpa [fUN h2p] using h2⟩
lemma q109 {n:ℕ} (E:Ll (Ff n × Ff n)) (p q:Ff n):
   q ∈ nbrs E p ↔ ∃ e ∈ E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only [nbrs,List.mem_filterMap,beq_iff_eq]
 constructor
 . rintro ⟨e,he,h⟩
   split_ifs at h with h1 h2
   . cases h;exact ⟨e,he,Or.inl ⟨h1,rfl⟩⟩
   . cases h;exact ⟨e,he,Or.inr ⟨h1,h2,rfl⟩⟩
 . rintro ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2,h3⟩⟩
   . exact ⟨e,he,by rw [if_pos h1,h2]⟩
   . exact ⟨e,he,by rw [if_neg h1,if_pos h2,h3]⟩
lemma kx {n:ℕ} (A:Ll (Ff n)) (E:Ll (Ff n × Ff n)) (p:Ff n)
   (hpA: !A.contains p=true) (aA:E.all (fun e=>e.1!=e.2)=true):
   (fun x=>gfn A E (update x p true))=gfn (fix1A A E p) (fix1E A E p):=by
 have eb:p ∉ A:=by simpa [List.contains_eq_mem] using hpA
 have ai:∀ e ∈ E,e.1≠e.2:=by simpa [lAL,bne_iff_ne] using aA
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix1E,bOT,lAN,bAT,List.mem_filter,
   bne_iff_ne,bNT,List.contains_eq_mem,decide_eq_false_iff_not]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . have dG:a≠p:=fun h=>eb (h ▸ ha)
     refine Or.inl ⟨a,?_,by simpa [fUN dG] using hxa⟩
     rw [fix1A,q23];exact List.mem_append_left _ ha
   . by_cases h1p:e.1=p
     . have h2p:e.2≠p:=fun h=>ai e he (h1p.trans h.symm)
       refine Or.inl ⟨e.2,?_,by simpa [fUN h2p] using h2⟩
       rw [fix1A,q23];exact List.mem_append_right _ ((q109 E p e.2).2 ⟨e,he,Or.inl ⟨h1p,rfl⟩⟩)
     . by_cases h2p:e.2=p
       . refine Or.inl ⟨e.1,?_,by simpa [fUN h1p] using h1⟩
         rw [fix1A,q23];exact List.mem_append_right _ ((q109 E p e.1).2 ⟨e,he,Or.inr ⟨h1p,h2p,rfl⟩⟩)
       . have fy:x e.1=true:=by simpa [fUN h1p] using h1
         have eM:x e.2=true:=by simpa [fUN h2p] using h2
         by_cases m1:e.1 ∈ fix1A A E p
         . exact Or.inl ⟨e.1,m1,fy⟩
         . by_cases m2:e.2 ∈ fix1A A E p
           . exact Or.inl ⟨e.2,m2,eM⟩
           . exact Or.inr ⟨e,⟨he,⟨⟨h1p,h2p⟩,m1⟩,m2⟩,fy,eM⟩
 . rintro (⟨a,ha,hxa⟩ | ⟨e,⟨he,⟨⟨h1p,h2p⟩,_⟩,_⟩,fy,eM⟩)
   . rw [fix1A,q23,List.mem_append] at ha
     rcases ha with haA | han
     . have dG:a≠p:=fun h=>eb (h ▸ haA)
       exact Or.inl ⟨a,haA,by simpa [fUN dG] using hxa⟩
     . obtain ⟨e,he,⟨h1,rfl⟩ | ⟨h1,h2,rfl⟩⟩:=(q109 E p a).1 han
       . have h2p:e.2≠p:=fun h=>ai e he (h1.trans h.symm)
         exact Or.inr ⟨e,he,by simp [h1],by simpa [fUN h2p] using hxa⟩
       . exact Or.inr ⟨e,he,by simpa [fUN h1] using hxa,by simp [h2]⟩
   . exact Or.inr ⟨e,he,
       by simpa [fUN h1p] using fy,
       by simpa [fUN h2p] using eM⟩
lemma q190 {n:ℕ} (A:Ll (Ff (n+1))) (E:Ll (Ff (n+1) × Ff (n+1)))
   (p:Ff (n+1)) (A':Ll (Ff (n+1))) (E':Ll (Ff (n+1) × Ff (n+1))) (k:ℕ)
   (au:Zn A E p=true)
   (hA:A'=fix0A A p) (hE:E'=fix0E E p)
   (aG:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,HasCircuitSize (n+1) (gfn A' E') s->k<=s):
   ∀ s,HasCircuitSize (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have aS:(fun x=>gfn A E (update x p false))=gfn A' E':=by
   rw [hA,hE];exact zo A E p
 have cA:∃ x y,gfn A E (update x p false)≠gfn A E (update y p false):=by
   obtain ⟨x,y,ct⟩:=q99 A' E' aG
   exact ⟨x,y,by simpa [congrFun aS] using ct⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p false s (q154 A E p au) cA h
 rw [aS] at h'
 have:=ih s' h'
 omega
lemma q189 {n:ℕ} (A:Ll (Ff (n+1))) (E:Ll (Ff (n+1) × Ff (n+1)))
   (p:Ff (n+1)) (A':Ll (Ff (n+1))) (E':Ll (Ff (n+1) × Ff (n+1))) (k:ℕ)
   (au:Zn A E p=true)
   (hpA: !A.contains p=true) (aA:E.all (fun e=>e.1!=e.2)=true)
   (hA:A'=fix1A A E p) (hE:E'=fix1E A E p)
   (aG:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,HasCircuitSize (n+1) (gfn A' E') s->k<=s):
   ∀ s,HasCircuitSize (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have aS:(fun x=>gfn A E (update x p true))=gfn A' E':=by
   rw [hA,hE];exact kx A E p hpA aA
 have cA:∃ x y,gfn A E (update x p true)≠gfn A E (update y p true):=by
   obtain ⟨x,y,ct⟩:=q99 A' E' aG
   exact ⟨x,y,by simpa [congrFun aS] using ct⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p true s (q154 A E p au) cA h
 rw [aS] at h'
 have:=ih s' h'
 omega
lemma q155 {n:ℕ} (A:Ll (Ff (n+1))) (E:Ll (Ff (n+1) × Ff (n+1)))
   (p:Ff (n+1))
   (A0:Ll (Ff (n+1))) (E0:Ll (Ff (n+1) × Ff (n+1)))
   (A1:Ll (Ff (n+1))) (E1:Ll (Ff (n+1) × Ff (n+1))) (k:ℕ)
   (au:Zn A E p=true)
   (hpA: !A.contains p=true) (aA:E.all (fun e=>e.1!=e.2)=true)
   (hA0:A0=fix0A A p) (hE0:E0=fix0E E p)
   (hA1:A1=fix1A A E p) (hE1:E1=fix1E A E p)
   (hnc0:(!A0.isEmpty||!E0.isEmpty)=true)
   (hnc1:(!A1.isEmpty||!E1.isEmpty)=true)
   (ih0:∀ s,HasCircuitSize (n+1) (gfn A0 E0) s->k<=s)
   (ih1:∀ s,HasCircuitSize (n+1) (gfn A1 E1) s->k<=s):
   ∀ s,HasCircuitSize (n+1) (gfn A E) s->k+2<=s:=by
 intro s h
 have ec:(fun x=>gfn A E (update x p false))=gfn A0 E0:=by
   rw [hA0,hE0];exact zo A E p
 have ed:(fun x=>gfn A E (update x p true))=gfn A1 E1:=by
   rw [hA1,hE1];exact kx A E p hpA aA
 have aG:∀ b:Bb,∃ x y,gfn A E (update x p b)≠gfn A E (update y p b):=by
   intro b
   cases b with
   | false=>
     obtain ⟨x,y,ct⟩:=q99 A0 E0 hnc0
     exact ⟨x,y,by simpa [congrFun ec] using ct⟩
   | true=>
     obtain ⟨x,y,ct⟩:=q99 A1 E1 hnc1
     exact ⟨x,y,by simpa [congrFun ed] using ct⟩
 obtain ⟨b,s',hs',h'⟩:=q141 n (gfn A E) p s (q154 A E p au) aG h
 cases b with
 | false=>rw [ec] at h';have:=ih0 s' h';omega
 | true=>rw [ed] at h';have:=ih1 s' h';omega
lemma q204 {n k:ℕ} (E:Ll (Ff n × Ff n)) (Eb:Ll (Ff k × Ff k))
   (π:Ff n->Ff k) (hiso:Zt E Eb π=true):
   (fun y:Ff k->Bb=>gfn [] E (y ∘ π))=gfn [] Eb:=by
 simp only [Zt,bAT,lAL,lAN,
   bOT,beq_iff_eq] at hiso
 obtain ⟨h1,h2⟩:=hiso
 funext y
 apply Bool.eq_iff_iff.2
 simp only [gfn,List.any_nil,Bool.false_or,lAN,bAT,Function.comp_apply]
 constructor
 . rintro ⟨e,he,hy1,hy2⟩
   obtain ⟨e',he',⟨a,b⟩ | ⟨a,b⟩⟩:=h1 e he
   . exact ⟨e',he',a ▸ hy1,b ▸ hy2⟩
   . exact ⟨e',he',b ▸ hy2,a ▸ hy1⟩
 . rintro ⟨e',he',hy1,hy2⟩
   obtain ⟨e,he,⟨a,b⟩ | ⟨a,b⟩⟩:=h2 e' he'
   . exact ⟨e,he,a.symm ▸ hy1,b.symm ▸ hy2⟩
   . exact ⟨e,he,a.symm ▸ hy2,b.symm ▸ hy1⟩
lemma q191 {n k val:ℕ} (E:Ll (Ff n × Ff n)) (Eb:Ll (Ff k × Ff k))
   (π:Ff n->Ff k) (hiso:Zt E Eb π=true)
   (hb:∀ s:ℕ,HasCircuitSize k (gfn [] Eb) s->val<=s):
   ∀ s:ℕ,HasCircuitSize n (gfn [] E) s->val<=s:=by
 intro s h
 have h':=yn π (gfn [] E) s h
 rw [q204 E Eb π hiso] at h'
 exact hb s h'
lemma q101 {m:ℕ} {g:Gate} (h:q161 m g):NOk g:=by
 rcases h with ⟨hop,j,_,aZ⟩ | ⟨hop,j,k,_,_,aZ⟩
 . exact ⟨⟨by simp [hop],by simp [aZ]⟩,fun _=>by simp [aZ]⟩
 . refine ⟨⟨?_,by simp [aZ]⟩,fun hnot=> ?_⟩
   . rcases hop with h1 | h1 <;> simp [h1]
   . rcases hop with h1 | h1 <;> rw [h1] at hnot <;> cases hnot
lemma ja {n:ℕ} {gs:Lg} (h:yq n gs):∀ g ∈ gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp,rfl⟩:=List.getElem_of_mem hg
 exact q101 (h p gs[p] (List.getElem?_eq_getElem hp))
lemma q157 {n:ℕ} {gs:Lg} (h:yq n gs) (p:ℕ):yq n (gs.take p):=by
 intro q g hq
 have av:q < (gs.take p).length:=(List.getElem?_eq_some_iff.1 hq).1
 have fX:q < p:=by simp at av;omega
 rw [List.getElem?_take_of_lt fX] at hq
 exact h q g hq
def InvR (R:ℕ->Prop) (n:ℕ) (y:Lb) (w:Lb) (acc:Ll Stat × Lg):Prop:=
 acc.1.length=w.length/\
 (∀ i:ℕ,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)))/\
 (∀ i:ℕ,R i->ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false)
lemma q175 (R:ℕ->Prop) (n:ℕ) (y:Lb) (hy:y.length=n) (gs:Lg):
   ∀ (w:Lb) (acc:Ll Stat × Lg),(∀ g ∈ gs,Ok g)->
     (∀ q g,gs[q]?=some g->R (acc.1.length+q)->∀ a ∈ g.inputs,R a)->
     InvR R n y w acc->
     InvR R n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=>intro w acc _ _ h;exact h
 | cons g gs ih=>
   intro w acc hok hR h
   apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (mem_cons_of_mem _ hg'))
   . intro q g' hq hRq a ha
     have ac:(qa n acc g).1.length=acc.1.length+1:=by simp [qa]
     rw [ac] at hRq
     exact hR (q+1) g' (by simpa using hq) (by simpa [nAA,nAC 1 q] using hRq) a ha
   . obtain ⟨hl,hv,he⟩:=h
     set w':=q3 acc.2 y with hw'
     have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
     set ins:=g.inputs.map fun i=>acc.1.getD i (Sum.inl false) with hins
     have co:=hok g List.mem_cons_self
     have hs:=kn g.op co.1 w' ins (by simpa [hins] using co.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         rw [lw'];exact hv a)
     rw [lw'] at hs
     set r:=qg g.op (n+acc.2.length) ins with hr
     have bE:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
       rw [zd]
     obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
     refine ⟨by simp [qa,hl],?_,?_⟩
     . intro i
       show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false))
       rw [lLA,← nAA]
       by_cases hil:i=acc.1.length
       . subst hil;rw [z0];exact hs.1
       . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
     . intro i hi
       show ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
       rw [bE]
       by_cases hil:i=acc.1.length
       . subst hil
         rw [z0,hl,z0,hs.2]
         congr 1
         rw [hins,lMMp]
         apply map_congr_left
         intro a ha
         exact he a (hR 0 g rfl (by simpa using hi) a ha)
       . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
         rw [ht,jg _ _ _ (by rw [lw'];exact hv i)]
         exact he i hi
lemma y7 (n:ℕ) (f:BFn n) (pre post:Lg) (g:Gate) (o:ℕ)
   (hcl:yq n (pre++g::post)) (ho:o < n+(pre++g::post).length)
   (hev:∀ x,val (pre++g::post) n o x=f x)
   (aG:∃ y y':Ff n->Bb,f y≠f y')
   (st:Stat) (hstV:qn (n+pre.length) st)
   (cW:(∀ x,ze (q3 pre (ofFn x)) st=val (pre++g::post) n (n+pre.length) x) \/
            ¬ wn n (pre++g::post) o (n+pre.length)):
   ∃ gs' o',yq n gs'/\gs'.length<=pre.length+post.length/\
     o' < n+gs'.length/\∀ x,val gs' n o' x=f x:=by
 set gs:=pre++g::post with hgs
 set p:=pre.length with hp
 set acc0:Ll Stat × Lg:=(vi (n+p)++[st],pre) with hacc0
 set acc:=elim n post acc0 with hacc
 have bI:∀ g' ∈ post,Ok g':=fun g' hg' =>
   (ja hcl g' (List.mem_append_right _ (mem_cons_of_mem _ hg'))).1
 have dH:yq n pre:=by
   have:pre=gs.take p:=by simp [hgs,hp]
   rw [this];exact q157 hcl p
 have gg:∀ i,qn (n+acc0.2.length) (acc0.1.getD i (Sum.inl false)):=by
   intro i
   simp only [hacc0,hp]
   by_cases hip:i=n+pre.length
   . subst hip;rw [z2 _ _ _ _ (by simp [vi])];exact hstV
   . rw [q8 _ _ _ _ (by simp [vi];omega)]
     by_cases av:i < n+pre.length
     . simp [vi,av,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
 have bY:yq n acc.2:=q100 n post acc0 bI gg dH
 have cK:acc.2.length<=pre.length+post.length:=by
   simpa [hacc,hacc0] using q29 n post acc0
 have bp:∀ x:Ff n->Bb,
     qn (n+acc.2.length) (acc.1.getD o (Sum.inl false))/\
     ze (q3 acc.2 (ofFn x)) (acc.1.getD o (Sum.inl false))=f x:=by
   intro x
   have bf:q3 gs (ofFn x)=q3 post (q3 (pre++[g]) (ofFn x)):=by
     have:gs=(pre++[g])++post:=by simp [hgs]
     rw [this,zd]
   have fN:(q3 (pre++[g]) (ofFn x)).length=n+p+1:=by
     rw [qu];simp [hp];omega
   have cP:∀ i < n+p,(q3 (pre++[g]) (ofFn x)).getD i false=
       (q3 pre (ofFn x)).getD i false:=by
     intro i hi
     rw [zd,ve _ _ _ (by rw [qu];simp;omega)]
   rcases cW with hval_eq | hdead
   . have db:Inv n (ofFn x) (q3 (pre++[g]) (ofFn x)) acc0:=by
       refine ⟨by simp [hacc0,vi,fN],?_⟩
       intro i
       refine ⟨gg i,?_⟩
       simp only [hacc0]
       by_cases hip:i=n+p
       . subst hip
         rw [z2 _ _ _ _ (by simp [vi])]
         have h1:=hval_eq x
         unfold val at h1
         rw [bf,ve _ _ _ (by omega)] at h1
         exact h1
       . rw [q8 _ _ _ _ (by simp [vi];omega)]
         by_cases av:i < n+p
         . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,av,↓reduceDIte,
             Option.getD_some,ze]
           exact (cP i av).symm
         . rw [lGD _ _ (by simp [vi];omega),
               lGD _ _ (by omega)];rfl
     have aS:=j7 n (ofFn x) (by simp) post _ acc0 bI db
     rw [← bf] at aS
     have h1:=aS.2 o
     exact ⟨h1.1,h1.2.trans (hev x)⟩
   . have db:InvR (wn n gs o) n (ofFn x) (q3 (pre++[g]) (ofFn x)) acc0:=by
       refine ⟨by simp [hacc0,vi,fN],gg,?_⟩
       intro i hi
       simp only [hacc0]
       have ai:i≠n+p:=fun e=>hdead (e ▸ hi)
       rw [q8 _ _ _ _ (by simp [vi];omega)]
       by_cases av:i < n+p
       . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,av,↓reduceDIte,
           Option.getD_some,ze]
         exact (cP i av).symm
       . rw [lGD _ _ (by simp [vi];omega),
             lGD _ _ (by omega)];rfl
     have hR:∀ q g',post[q]?=some g'->wn n gs o (acc0.1.length+q)->∀ a ∈ g'.inputs,wn n gs o a:=by
       intro q g' hq hRq a ha
       have ep:gs[p+1+q]?=some g':=by
         have:gs=(pre++[g])++post:=by simp [hgs]
         rw [this,List.getElem?_append_right (by simp [hp])]
         simpa [hp,Nat.add_sub_cancel_left] using hq
       have dk:acc0.1.length=n+p+1:=by simp [hacc0,vi]
       rw [dk] at hRq
       exact q33 ep (by simpa [nAA] using hRq) ha
     have aS:=q175 (wn n gs o) n (ofFn x) (by simp) post _ acc0 bI hR db
     rw [← bf] at aS
     exact ⟨aS.2.1 o,(aS.2.2 o (q34 n gs o)).trans (hev x)⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c=>
   exfalso
   obtain ⟨y,y',ai⟩:=aG
   apply ai
   have e1:=(bp y).2
   have e2:=(bp y').2
   rw [hst] at e1 e2
   exact e1.symm.trans e2
 | inr j=>
   obtain ⟨y,_,_⟩:=aG
   have hj:=(bp y).1
   rw [hst] at hj
   refine ⟨acc.2,j,bY,cK,hj,?_⟩
   intro x
   have e:=(bp x).2
   rw [hst] at e
   exact e
structure Zs (n:ℕ) (f:BFn n) (gs:Lg) (o:ℕ):Prop where
 hcl:yq n gs
 ho:o < n+gs.length
 hev:∀ x,val gs n o x=f x
 hreach:∀ p < gs.length,wn n gs o (n+p)
 hncG:∀ p < gs.length,∀ c:Bb,val gs n (n+p)≠fun _=>c
 hndup:∀ p < gs.length,∀ u < n+p,val gs n (n+p)≠val gs n u
open Classical in
lemma q56 (n:ℕ) (f:BFn n) (s:ℕ)
   (aG:∃ y y':Ff n->Bb,f y≠f y') (h:HasCircuitSize n f s):
   ∃ gs o,Zs n f gs o/\gs.length<=s:=by
 have eK:∃ k,∃ gs o,yq n gs/\gs.length=k/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
   obtain ⟨gs,o,hcl,ac,ho,hev⟩:=q48 n f s aG h
   exact ⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find eK with hk
 obtain ⟨gs,o,hcl,ac,ho,hev⟩:=Nat.find_spec eK
 have am:k<=s:=by
   obtain ⟨gs0,o0,hcl0,dk,ho0,hev0⟩:=q48 n f s aG h
   exact le_trans (Nat.find_min' eK ⟨gs0,o0,hcl0,rfl,ho0,hev0⟩) dk
 have ey:∀ gs' o',yq n gs'->o' < n+gs'.length->(∀ x,val gs' n o' x=f x)->gs.length<=gs'.length:=by
   intro gs' o' bY ho' hev'
   rw [ac]
   exact Nat.find_min' eK ⟨gs',o',bY,rfl,ho',hev'⟩
 refine ⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 . intro p hp
   by_contra aJ
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',bY,cK,ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev aG (Sum.inl false) trivial (Or.inr aJ)
   have:=ey gs' o' bY ho' hev'
   simp at this;omega
 . intro p hp c heqc
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',bY,cK,ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev aG (Sum.inl c) trivial
       (Or.inl fun x=>by rw [heqc];rfl)
   have:=ey gs' o' bY ho' hev'
   simp at this;omega
 . intro p hp u hu hequ
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',bY,cK,ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev aG (Sum.inr u) hu
       (Or.inl fun x=>by
         rw [hequ];unfold val
         rw [zd,ve _ _ _ (by rw [qu];simp;omega)];rfl)
   have:=ey gs' o' bY ho' hev'
   simp at this;omega
def wf (n:ℕ) (v:Ff n):Ll Stat:=
 ofFn fun i:Ff n=>if i=v then Sum.inl false else Sum.inr (i:ℕ)
lemma q139 (n:ℕ) (v:Ff n) (x:Ff n->Bb):
   Inv n (ofFn x) (ofFn (update x v false)) (wf n v,[]):=by
 refine ⟨by simp [wf],?_⟩
 intro i
 by_cases av:i < n
 . by_cases hiv:(⟨i,av⟩:Ff n)=v
   . subst hiv;simp [wf,av,qn,ze]
   . simp [wf,av,hiv,qn,ze,q3,fUN hiv]
 . rw [lGD _ _ (by simp [wf];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma wz (n:ℕ) (f:BFn n) (gs:Lg) (o:ℕ) (v:Ff n) (B:ℕ)
   (hcl:yq n gs) (hev:∀ x,val gs n o x=f x)
   (hnc0:∃ x y:Ff n->Bb,f (update x v false)≠f (update y v false))
   (hlb:∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->B<=s'):
   (∀ c,(elim n gs (wf n v,[])).1.getD o (Sum.inl false)≠Sum.inl c)/\
   B<=(elim n gs (wf n v,[])).2.length:=by
 set acc:=elim n gs (wf n v,[]) with hacc
 have bn:∀ x,Inv n (ofFn x) (q3 gs (ofFn (update x v false))) acc:=
   fun x=>j7 n _ (by simp) gs _ _ (fun g hg=>(ja hcl g hg).1) (q139 n v x)
 have al:∀ x,ze (q3 acc.2 (ofFn x)) (acc.1.getD o (Sum.inl false))
     = f (update x v false):=fun x=>((bn x).2 o).2.trans (hev _)
 have ck:∀ c,acc.1.getD o (Sum.inl false)≠Sum.inl c:=by
   intro c hc
   obtain ⟨x,y,ai⟩:=hnc0
   apply ai
   rw [← al x,← al y,hc];rfl
 refine ⟨ck,?_⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c=>exact absurd hst (ck c)
 | inr j=>
   apply hlb acc.2.length
   refine ⟨⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro x;have:=al x;rw [hst] at this;exact this
lemma k3 (n u w:ℕ) (gs:Lg):∀ acc:Ll Stat × Lg,
   (∀ g ∈ gs,NOk g)->u < acc.1.length->w < acc.1.length->
   (∃ cu,acc.1.getD u (Sum.inl false)=Sum.inl cu)->
   (∃ cw,acc.1.getD w (Sum.inl false)=Sum.inl cw)->
   (∃ g₁ ∈ gs,u ∈ g₁.inputs)->
   (∃ g₂ ∈ gs,w ∈ g₂.inputs)->
   (∀ g ∈ gs,¬ (u ∈ g.inputs/\w ∈ g.inputs))->
   (elim n gs acc).2.length+2<=acc.2.length+gs.length:=by
 induction gs with
 | nil=>intro acc _ _ _ _ _ h1 _ _;obtain ⟨g,hg,_⟩:=h1;simp at hg
 | cons g gs ih=>
   intro acc hok hu hw aK hcw hg1 hg2 bT
   rw [k4,lLC]
   have dJ:NOk g:=hok g List.mem_cons_self
   have eo:∀ g' ∈ gs,NOk g':=fun g' hg' => hok g' (mem_cons_of_mem _ hg')
   by_cases hug:u ∈ g.inputs
   . have fx:w ∉ g.inputs:=fun h=>bT g List.mem_cons_self ⟨hug,h⟩
     obtain ⟨cu,aK⟩:=aK
     have h0:=vs n acc g dJ u hug cu aK
     have en:∃ g' ∈ gs,w ∈ g'.inputs:=by
       obtain ⟨g',hg',hw'⟩:=hg2
       rcases List.mem_cons.1 hg' with rfl | aV
       . exact absurd hw' fx
       . exact ⟨g',aV,hw'⟩
     have h1:=zt n w gs (qa n acc g) eo (by simp [qa];omega)
       (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
       en
     omega
   . by_cases fx:w ∈ g.inputs
     . obtain ⟨cw,hcw⟩:=hcw
       have h0:=vs n acc g dJ w fx cw hcw
       have em:∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | aV
         . exact absurd hu' hug
         . exact ⟨g',aV,hu'⟩
       have h1:=zt n u gs (qa n acc g) eo (by simp [qa];omega)
         (by obtain ⟨cu,aK⟩:=aK;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact aK⟩)
         em
       omega
     . have em:∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | aV
         . exact absurd hu' hug
         . exact ⟨g',aV,hu'⟩
       have en:∃ g' ∈ gs,w ∈ g'.inputs:=by
         obtain ⟨g',hg',hw'⟩:=hg2
         rcases List.mem_cons.1 hg' with rfl | aV
         . exact absurd hw' fx
         . exact ⟨g',aV,hw'⟩
       have h1:=ih (qa n acc g) eo (by simp [qa];omega) (by simp [qa];omega)
         (by obtain ⟨cu,aK⟩:=aK;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact aK⟩)
         (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
         em en (fun g' hg' => bT g' (mem_cons_of_mem _ hg'))
       have h2:(qa n acc g).2.length<=acc.2.length+1:=by
         simp only [qa,lLA]
         have:=y2 (qg g.op (n+acc.2.length)
           (g.inputs.map fun i=>acc.1.getD i (Sum.inl false))).1
         omega
       omega
inductive Zf {α:Type} (inv:α->α) (meet join:α->α->α) (zero one goal:α):
   ℕ->Ll (α × ℕ)->Prop where
 | done (tg:ℕ):Zf inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs->
     Zf inv meet join zero one goal s xs->
     Zf inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Bb):
     ta≠1->ta≠2->(ta=3->save=false)->
     inv a≠zero->inv a≠one->inv a≠a->(∀ x ∈ r,x.1≠inv a)->
     Zf inv meet join zero one goal s
       ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)->
     Zf inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Bb):
     ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false)->
     join a b≠zero->join a b≠one->
     join a b≠a->join a b≠b->(∀ x ∈ r,x.1≠join a b)->
     Zf inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))->
     Zf inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Bb):
     ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false)->
     meet a b≠zero->meet a b≠one->
     meet a b≠a->meet a b≠b->(∀ x ∈ r,x.1≠meet a b)->
     Zf inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))->
     Zf inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma Zf.len_le {α:Type} {inv:α → α} {meet join:α → α → α} {zero one goal:α}
    {s:ℕ} {ws:Ll (α × ℕ)} (h:Zf inv meet join zero one goal s ws):
    ws.length ≤ s+1:=by
  induction h with
  | done _=>simp
  | perm hp _ ih=>simpa only [hp.length_eq] using ih
  | @uNot s a ta r save _ _ _ _ _ _ _ _ ih=>
    cases save <;> simp [qk] at ih ⊢ <;> omega
  | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
    cases ka <;> cases kb <;> simp [qk] at ih ⊢ <;> omega
  | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
    cases ka <;> cases kb <;> simp [qk] at ih ⊢ <;> omega
lemma Zf.map {α β:Type} (e:α->β) (aN:Function.Injective e)
   {inv:α->α} {meet join:α->α->α} {zero one goal:α}
   {inv' : β->β} {meet' join' : β->β->β} {zero' one' goal' : β}
   (h0:e zero=zero') (h1:e one=one') (hg:e goal=goal')
   (hi:∀ a,e (inv a)=inv' (e a))
   (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
   (hj:∀ a b,e (join a b)=join' (e a) (e b))
   {s:ℕ} {ws:Ll (α × ℕ)} (h:Zf inv meet join zero one goal s ws):
   Zf inv' meet' join' zero' one' goal' s (ws.map fun p=>(e p.1,p.2)):=by
 induction h with
 | done tg=>rw [← hg];exact Zf.done tg
 | perm hp _ ih=>exact Zf.perm (hp.map _) ih
 | @uNot s a ta r save h1t h2t h3t dK ck hna aJ _ ih=>
   have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p=>(e p.1,p.2))
       = (inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p=>(e p.1,p.2)):=by
     cases save <;> simp [qk,hi]
   rw [e1] at ih
   refine Zf.uNot save h1t h2t h3t ?_ ?_ ?_ ?_ ih
   . rw [← hi,← h0];exact fun h=>dK (aN h)
   . rw [← hi,← h1];exact fun h=>ck (aN h)
   . rw [← hi];exact fun h=>hna (aN h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hi];exact fun h=>aJ y hy (aN h)
 | @bOr s a ta b tb r ka kb h1t h2t h3t h4t dK ck hna hnb aJ _ ih=>
   have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p=>(e p.1,p.2))
       = (join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p=>(e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hj]
   rw [e1] at ih
   refine Zf.bOr ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hj,← h0];exact fun h=>dK (aN h)
   . rw [← hj,← h1];exact fun h=>ck (aN h)
   . rw [← hj];exact fun h=>hna (aN h)
   . rw [← hj];exact fun h=>hnb (aN h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hj];exact fun h=>aJ y hy (aN h)
 | @bAnd s a ta b tb r ka kb h1t h2t h3t h4t dK ck hna hnb aJ _ ih=>
   have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p=>(e p.1,p.2))
       = (meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p=>(e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hm]
   rw [e1] at ih
   refine Zf.bAnd ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hm,← h0];exact fun h=>dK (aN h)
   . rw [← hm,← h1];exact fun h=>ck (aN h)
   . rw [← hm];exact fun h=>hna (aN h)
   . rw [← hm];exact fun h=>hnb (aN h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hm];exact fun h=>aJ y hy (aN h)
def v3 (n:ℕ) (gs:Lg) (v:Ff n) (p:ℕ):Ll Stat × Lg:=
 elim n (gs.take p) (wf n v,[])
lemma vb (n:ℕ) (gs:Lg) (v:Ff n) (p:ℕ) (hp:p<=gs.length):
   (v3 n gs v p).1.length=n+p:=by
 unfold v3
 rw [q50]
 simp [wf,List.length_take,Nat.min_eq_left hp]
lemma q30 (n:ℕ) (gs:Lg) (v:Ff n) (p:ℕ) (g:Gate) (hg:gs[p]?=some g):
   v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3
 have av:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have bZ:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 rw [List.take_succ_eq_append_getElem av,bZ,jz,k4]
 rfl
lemma zj (n:ℕ) (gs:Lg) (v:Ff n) (p:ℕ):
   elim n (gs.drop p) (v3 n gs v p)=elim n gs (wf n v,[]):=by
 unfold v3
 rw [← jz,List.take_append_drop]
def yf (n:ℕ) (gs:Lg) (f:BFn n) (p a tg:ℕ):Prop:=
 match tg with
 | 0=>True
 | 1=> ∃ v:Ff n,
     (∃ x y,f (update x v false)≠f (update y v false))/\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false/\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2=> ∃ v:Ff n,
     (∃ x y,f (update x v false)≠f (update y v false))/\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl true/\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3=> ∃ v:Ff n,
     (∃ x y,f (update x v false)≠f (update y v false))/\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false/\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+2
 | _=>False
lemma q12 {n:ℕ} {gs:Lg} {f:BFn n} {p a tg:ℕ}
   (h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3=>omega
 | _+4=>exact False.elim h
lemma vv {n:ℕ} {gs:Lg} {f:BFn n} {p a tg:ℕ} {g:Gate}
   (hg:gs[p]?=some g) (ha:a < n+p) (h:yf n gs f p a tg):
   yf n gs f (p+1) a tg:=by
 have av:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have bZ:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 have cm:gs.drop p=g::gs.drop (p+1):=by rw [List.drop_eq_getElem_cons av,bZ]
 have step_aux:∀ v c B,
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl c->
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
     (v3 n gs v (p+1)).1.getD a (Sum.inl false)=Sum.inl c/\
     (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length<=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
   intro v c B af aE
   have aL:=q30 n gs v p g hg
   have ek:=vb n gs v p (by omega)
   constructor
   . rw [aL];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact af
   . have aF:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
       rw [zj,zj]
     have dY:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
       rw [aL];simp only [qa,lLA]
       have:=y2 (qg g.op (n+(v3 n gs v p).2.length)
         (g.inputs.map fun i=>(v3 n gs v p).1.getD i (Sum.inl false))).1
       omega
     have fG:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [cm];simp
     rw [aF];omega
 match tg with
 | 0=>trivial
 | 1=>obtain ⟨v,aG,af,aE⟩:=h;exact ⟨v,aG,step_aux v false 1 af aE⟩
 | 2=>obtain ⟨v,aG,af,aE⟩:=h;exact ⟨v,aG,step_aux v true 1 af aE⟩
 | 3=>obtain ⟨v,aG,af,aE⟩:=h;exact ⟨v,aG,step_aux v false 2 af aE⟩
 | _+4=>exact False.elim h
lemma zr {n:ℕ} {gs:Lg} {o p u:ℕ} {f:BFn n} {v:Ff n} {c:Bb}
   (hm:Zs n f gs o) (hp:p<=gs.length)
   (hlive:u ∈ liveList gs n o p)
   (aG:∃ x y,f (update x v false)≠f (update y v false))
   (hconst:(v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c):
   ∃ g' ∈ gs.drop p,u ∈ g'.inputs:=by
 have ⟨av,hl⟩:=(qw gs n o p u).1 hlive
 rcases hl with rfl | ⟨q,hq,g',hg',aZ,_⟩
 . exfalso
   have ek:=vb n gs v p hp
   have aF:(elim n gs (wf n v,[])).1.getD u (Sum.inl false)=Sum.inl c:=by
     rw [← zj n gs v p,wy n u _ _ _ (by omega)];exact hconst
   have bn:∀ x,Inv n (ofFn x) (q3 gs (ofFn (update x v false))) (elim n gs (wf n v,[])):=
     fun x=>j7 n _ (by simp) gs _ _ (fun g hg=>(ja hm.hcl g hg).1) (q139 n v x)
   obtain ⟨x,y,ai⟩:=aG
   apply ai
   have e1:=((bn x).2 u).2.trans (hm.hev _)
   have e2:=((bn y).2 u).2.trans (hm.hev _)
   rw [aF] at e1 e2
   exact e1.symm.trans e2
 . have gO:q < gs.length:=(List.getElem?_eq_some_iff.1 hg').1
   have fW:gs[q]=g':=(List.getElem?_eq_some_iff.1 hg').2
   refine ⟨g',?_,aZ⟩
   have:g'=(gs.drop p)[q - p]'(by simp;omega):=by
     rw [List.getElem_drop];simp [show p+(q - p)=q by omega,fW]
   rw [this]
   exact List.getElem_mem _
lemma q21 {n:ℕ} {gs:Lg} {o p j:ℕ} {f:BFn n}
   (hm:Zs n f gs o) (hp:p < gs.length)
   (al:∀ x,val gs n (n+p) x=!(val gs n j x)):
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have cD:p+1+r < gs.length:=by simp at hr;omega
 have bZ:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [bZ] at hj hnp
 set q:=p+1+r with hq
 have fm:gs[q]?=some gs[q]:=List.getElem?_eq_getElem cD
 have eR:=hm.hcl q gs[q] fm
 have dF:=q103 n gs q gs[q] fm (j2 eR)
 have ai:j≠n+p:=by
   intro e;have h0:=al (fun _=>false);rw [e] at h0
   cases hv:val gs n (n+p) (fun _=>false) <;> rw [hv] at h0 <;> cases h0
 rcases eR with ⟨_,a,_,aZ⟩ | ⟨hop,a,b,_,_,aZ⟩
 . rw [aZ] at hj hnp;simp at hj hnp;exact ai (hj.trans hnp.symm)
 . rw [aZ] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hncG q cD false
     funext x;rw [dF x,hop,aZ];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm ai
     . rw [← h1,al x];cases val gs n j x <;> rfl
     . rw [← h1,al x];cases val gs n j x <;> rfl
     . exact absurd h1.symm ai
   . apply hm.hncG q cD true
     funext x;rw [dF x,hop,aZ];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm ai
     . rw [← h1,al x];cases val gs n j x <;> rfl
     . rw [← h1,al x];cases val gs n j x <;> rfl
     . exact absurd h1.symm ai
lemma q22 {n:ℕ} {gs:Lg} {o p j k:ℕ} {f:BFn n}
   (hm:Zs n f gs o) (hp:p < gs.length) (hjlt:j < n+p)
   (al:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x)):
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have cD:p+1+r < gs.length:=by simp at hr;omega
 have bZ:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [bZ] at hj hnp
 set q:=p+1+r with hq
 have fm:gs[q]?=some gs[q]:=List.getElem?_eq_getElem cD
 have eR:=hm.hcl q gs[q] fm
 have dF:=q103 n gs q gs[q] fm (j2 eR)
 have ai:j≠n+p:=by omega
 rcases eR with ⟨_,a,_,aZ⟩ | ⟨hop,a,b,_,_,aZ⟩
 . rw [aZ] at hj hnp;simp at hj hnp;omega
 . rw [aZ] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hndup q cD (n+p) (by omega)
     funext x;rw [dF x,hop,aZ];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm ai
     . rw [← h1,al x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,al x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm ai
   . apply hm.hndup q cD j (by omega)
     funext x;rw [dF x,hop,aZ];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm ai
     . rw [← h1,al x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,al x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm ai
lemma q193 {n:ℕ} {gs:Lg} (hcl:yq n gs) (p:ℕ):
   ∀ g ∈ gs.drop p,NOk g:=fun g hg=>ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma q123 (n:ℕ) (f:BFn n) (gs:Lg) (o:ℕ) (hm:Zs n f gs o):
   ∀ d p,p+d=gs.length->
     ∀ tg:ℕ->ℕ,(∀ a ∈ liveList gs n o p,yf n gs f p a (tg a))->
       Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f d
         ((liveList gs n o p).map fun a=>(val gs n a,tg a)):=by
 intro d
 induction d with
 | zero=>
   intro p hp tg _
   have aH:[o].Perm (liveList gs n o p):=by
     refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
     intro a
     rw [qw,List.mem_singleton]
     constructor
     . rintro rfl;exact ⟨by have:=hm.ho;omega,Or.inl rfl⟩
     . rintro ⟨_,h | ⟨q,hq,g',hg',_,_⟩⟩
       . exact h
       . have:=(List.getElem?_eq_some_iff.1 hg').1;omega
   have hf:val gs n o=f:=funext hm.hev
   have h1:([(f,tg o)]).Perm ((liveList gs n o p).map fun a=>(val gs n a,tg a)):=by
     rw [← hf];exact aH.map (fun a=>(val gs n a,tg a))
   exact Zf.perm h1 (Zf.done (tg o))
 | succ d ih=>
   intro p hp tg hok
   have cf:p < gs.length:=by omega
   obtain ⟨g,hg⟩:∃ g,gs[p]?=some g:=⟨gs[p],List.getElem?_eq_getElem cf⟩
   have hr:wn n gs o (n+p):=hm.hreach p cf
   have ae:=q73 n gs o hm.hcl p g hg hr
   have aZ:∀ a ∈ g.inputs,a ∈ liveList gs n o p:=fun a ha=>
     (qw _ _ _ _ _).2 ⟨j2 (hm.hcl p g hg) a ha,Or.inr ⟨p,le_rfl,g,hg,ha,hr⟩⟩
   have bE:∀ a ∈ liveList gs n o p,a≠n+p:=fun a ha=>
     Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
   have dF:=q103 n gs p g hg (j2 (hm.hcl p g hg))
   have cB:=vy gs n o p
   have cm:gs.drop p=g::gs.drop (p+1):=by
     rw [List.drop_eq_getElem_cons cf];have bZ:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2;rw [bZ]
   have dJ:NOk g:=q101 (hm.hcl p g hg)
   have aw:=q193 hm.hcl (p+1)
   have dK:val gs n (n+p)≠fun _=>false:=hm.hncG p cf false
   have ck:val gs n (n+p)≠fun _=>true:=hm.hncG p cf true
   have cN:∀ a ∈ liveList gs n o p,val gs n a≠val gs n (n+p):=fun a ha e=>
     hm.hndup p cf a ((qw _ _ _ _ _).1 ha).1 e.symm
   rcases hm.hcl p g hg with ⟨hop,j,hj,hinp⟩ | ⟨hop,j,k,hj,hk,hinp⟩
   ·
     have bQ:j ∈ liveList gs n o p:=aZ j (by simp [hinp])
     have al:val gs n (n+p)=invF (val gs n j):=by
       funext x;rw [dF x,hop,hinp];simp [GateOp.eval]
     have bl:∀ v c B,
         (∃ x y,f (update x v false)≠f (update y v false))->
         (v3 n gs v p).1.getD j (Sum.inl false)=Sum.inl c->
         (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
         2<=B/\
         (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c)/\
         (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
         (q11 n gs o (p+1) j->3<=B):=by
       intro v c B hncv af aE
       have aL:=q30 n gs v p g hg
       have ek:=vb n gs v p (by omega)
       have eZ:=vb n gs v (p+1) (by omega)
       have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
         rw [aL];exact vs n _ g dJ j (by simp [hinp]) c af
       have bw:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c):=by
         rw [aL];simp only [qa]
         rw [z2 _ _ _ _ ek,hop,hinp]
         simp only [lMC,List.map_nil,af,qg,wr]
       have cn:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
         rw [zj,zj]
       have fG:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [cm];simp
       have cQ:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
         rw [cn,h0];omega
       have bd:n+p ∈ liveList gs n o (p+1):=(ae (n+p)).2 (Or.inl rfl)
       have aI:=zr hm (by omega) bd hncv bw
       have cc:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) aw
         (by omega) ⟨!c,bw⟩ aI
       refine ⟨by omega,bw,cQ,?_⟩
       intro hjlive
       have de:j ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hjlive⟩
       have dW:(v3 n gs v (p+1)).1.getD j (Sum.inl false)=Sum.inl c:=by
         rw [aL];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact af
       have dM:=zr hm (by omega) de hncv dW
       have bT:=q21 hm cf (fun x=>congrFun al x)
       have er:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
         aw (by omega) (by omega) ⟨c,dW⟩ ⟨!c,bw⟩ dM aI bT
       omega
     have gR:tg j≠1:=by
       intro h1;have hw:=hok j bQ;rw [h1] at hw
       obtain ⟨v,hncv,af,aE⟩:=hw
       have:=(bl v false 1 hncv af aE).1;omega
     have gS:tg j≠2:=by
       intro h2;have hw:=hok j bQ;rw [h2] at hw
       obtain ⟨v,hncv,af,aE⟩:=hw
       have:=(bl v true 1 hncv af aE).1;omega
     have gT:tg j=3->decide (q11 n gs o (p+1) j)=false:=by
       intro h3;simp only [decide_eq_false_iff_not];intro hjlive
       have hw:=hok j bQ;rw [h3] at hw
       obtain ⟨v,hncv,af,aE⟩:=hw
       have:=(bl v false 2 hncv af aE).2.2.2 hjlive;omega
     set tg' : ℕ->ℕ:=fun a=>
       if a=n+p then (if tg j=3 then 2 else 0)
       else if a=j then 0
       else tg a
     have dr:∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
       intro a ha
       simp only [tg']
       by_cases hanp:a=n+p
       . subst hanp;simp only [↓reduceIte]
         by_cases h3:tg j=3
         . simp only [h3,↓reduceIte]
           have hw:=hok j bQ;rw [h3] at hw
           obtain ⟨v,hncv,af,aE⟩:=hw
           obtain ⟨_,bw,cQ,_⟩:=bl v false 2 hncv af aE
           exact ⟨v,hncv,bw,by omega⟩
         . simp only [h3,↓reduceIte];trivial
       . simp only [hanp,↓reduceIte]
         by_cases haj:a=j
         . simp only [haj,↓reduceIte];trivial
         . simp only [haj,↓reduceIte]
           have cU:a ∈ liveList gs n o p:=by
             rcases (ae a).1 ha with rfl | ⟨h1,_⟩
             . exact absurd rfl hanp
             . exact h1
           exact vv hg ((qw _ _ _ _ _).1 cU).1 (hok a cU)
     have IH:=ih (p+1) (by omega) tg' dr
     have du:(liveList gs n o p).Perm (j::(liveList gs n o p).erase j):=List.perm_cons_erase bQ
     have aJ:((liveList gs n o p).erase j).Nodup:=cB.erase j
     have cv:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)):=by
       refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ aJ (by simp [cB.mem_erase_iff])⟩
         rw [wa];rintro (⟨_,h⟩ | h)
         . exact bE j bQ h.symm
         . exact bE _ (List.mem_of_mem_erase h) rfl
       . intro a
         rw [ae a,lMM,wa,cB.mem_erase_iff,hinp,List.mem_singleton]
         simp only [decide_eq_true_eq]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Or.inl h
           . by_cases haj:a=j
             . exact Or.inr (Or.inl ⟨haj ▸ h2 haj,haj⟩)
             . exact Or.inr (Or.inr ⟨haj,h1⟩)
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,h2⟩)
           . exact Or.inl h
           . exact Or.inr ⟨bQ,fun _=>h1⟩
           . exact Or.inr ⟨h2,fun h=>absurd h h1⟩
     have aP:((liveList gs n o p).erase j).map (fun a=>(val gs n a,tg' a))=
         ((liveList gs n o p).erase j).map (fun a=>(val gs n a,tg a)):=by
       apply map_congr_left
       intro a ha
       have h1:a≠j:=(cB.mem_erase_iff.1 ha).1
       have h2:a≠n+p:=bE a (List.mem_of_mem_erase ha)
       simp [tg',h1,h2]
     have aO:(qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)).map (fun a=>(val gs n a,tg' a))=
         qk (decide (q11 n gs o (p+1) j)) (val gs n j,0) (((liveList gs n o p).erase j).map fun a=>(val gs n a,tg a)):=by
       rw [wd,aP]
       have df:j≠n+p:=by omega
       simp [tg',df]
     have IH':=Zf.perm (cv.map fun a=>(val gs n a,tg' a)) IH
     rw [lMC,aO,al] at IH'
     have cs:tg' (n+p)=(if tg j=3 then 2 else 0):=by simp [tg']
     rw [cs] at IH'
     refine Zf.perm (du.map fun a=>(val gs n a,tg a)).symm ?_
     refine Zf.uNot (decide (q11 n gs o (p+1) j)) gR gS gT
       (al ▸ dK) (al ▸ ck) (fun e=>cN j bQ (al ▸ e.symm)) ?_ IH'
     intro x hx
     obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
     exact al ▸ cN a (List.mem_of_mem_erase ha)
   ·
     have fM:j≠k:=by
       intro e;subst e
       apply hm.hndup p cf j hj
       funext x;rw [dF x,hinp]
       rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
     have bQ:=aZ j (by simp [hinp])
     have bU:=aZ k (by simp [hinp])
     have gI:k ∈ (liveList gs n o p).erase j:=(cB.mem_erase_iff).2 ⟨fun e=>fM e.symm,bU⟩
     have aJ:((liveList gs n o p).erase j).Nodup:=cB.erase j
     have fS:(((liveList gs n o p).erase j).erase k).Nodup:=aJ.erase k
     have du:(liveList gs n o p).Perm (j::k::((liveList gs n o p).erase j).erase k):=
       (List.perm_cons_erase bQ).trans ((List.perm_cons_erase gI).cons j)
     have ea:∀ a,a ∈ ((liveList gs n o p).erase j).erase k ↔ a≠k/\a≠j/\a ∈ liveList gs n o p:=by
       intro a;rw [aJ.mem_erase_iff,cB.mem_erase_iff]
     have cv:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k
             (((liveList gs n o p).erase j).erase k))):=by
       refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ (q36 _ _ _ fS ?_) ?_⟩
         . rw [wa,wa]
           rintro (⟨_,h⟩ | ⟨_,h⟩ | h)
           . exact bE j bQ h.symm
           . exact bE k bU h.symm
           . exact bE _ ((ea _).1 h).2.2 rfl
         . rw [ea];simp
         . rw [wa,ea]
           rintro (⟨_,h⟩ | h)
           . exact fM h
           . exact h.2.1 rfl
       . intro a
         rw [ae a,lMM,wa,wa,ea a]
         simp only [decide_eq_true_eq,hinp,lMM,List.not_mem_nil,or_false]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Or.inl h
           . by_cases haj:a=j
             . exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj),haj⟩)
             . by_cases hak:a=k
               . exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak),hak⟩))
               . exact Or.inr (Or.inr (Or.inr ⟨hak,haj,h1⟩))
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,h2,h3⟩)
           . exact Or.inl h
           . exact Or.inr ⟨bQ,fun _=>h1⟩
           . exact Or.inr ⟨bU,fun _=>h1⟩
           . exact Or.inr ⟨h3,fun h=>by rcases h with h | h <;> contradiction⟩
     rcases hop with hop | hop
     ·
       have al:val gs n (n+p)=meetF (val gs n j) (val gs n k):=by
         funext x;rw [dF x,hop,hinp];simp [GateOp.eval]
       have ao:∀ (u w_other:ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (hval_u:∀ x,val gs n (n+p) x=(val gs n u x&&val gs n w_other x))
           (v:Ff n) (c:Bb) (B:ℕ),
           (∃ x y,f (update x v false)≠f (update y v false))->
           (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
           (c=false->
             2<=B/\
             (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false/\
             (q11 n gs o (p+1) u->3<=B))/\
           (c=true->q11 n gs o (p+1) u->2<=B):=by
         intro u wo hu hult hvalu v c B hncv af aE
         have aL:=q30 n gs v p g hg
         have ek:=vb n gs v p (by omega)
         have eZ:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [aL];exact vs n _ g dJ u hu c af
         have cn:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have fG:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [cm];simp
         have cQ:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [cn,h0];omega
         have bD:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
           rw [aL];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact af
         refine ⟨cQ,?_,?_⟩
         . intro hcf;subst hcf
           have cd:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false:=by
             rw [aL];simp only [qa];rw [z2 _ _ _ _ ek,hop,hinp]
             rw [hinp] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,List.map_nil,af,qg]
               cases (v3 n gs v p).1.getD k (Sum.inl false) <;> simp [ko]
             . simp only [lMC,List.map_nil,af,qg]
               cases (v3 n gs v p).1.getD j (Sum.inl false) <;> simp [ko]
           have bd:n+p ∈ liveList gs n o (p+1):=(ae (n+p)).2 (Or.inl rfl)
           have aI:=zr hm (by omega) bd hncv cd
           have cc:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) aw
             (by omega) ⟨false,cd⟩ aI
           refine ⟨by omega,cd,?_⟩
           intro hulive
           have bk:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have bt:=zr hm (by omega) bk hncv bD
           have bT:=q22 hm cf hult hvalu
           have er:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
             aw (by omega) (by omega) ⟨false,bD⟩ ⟨false,cd⟩ bt aI bT
           omega
         . intro hct hulive;subst hct
           have bk:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have bt:=zr hm (by omega) bk hncv bD
           have cc:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) aw
             (by omega) ⟨true,bD⟩ bt
           omega
       have bO:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x):=fun x=>congrFun al x
       have cj:∀ x,val gs n (n+p) x=(val gs n k x&&val gs n j x):=fun x=>by
         rw [bO x,Bool.and_comm]
       have ax:tg j≠1:=by
         intro h1;have hw:=hok j bQ;rw [h1] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(ao j k (by simp [hinp]) hj bO v false 1 hncv af aE).2.1 rfl
         omega
       have aX:tg k≠1:=by
         intro h1;have hw:=hok k bU;rw [h1] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(ao k j (by simp [hinp]) hk cj v false 1 hncv af aE).2.1 rfl
         omega
       have dB:tg j=1\/tg j=2\/tg j=3->decide (q11 n gs o (p+1) j)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hjlive
         rcases h123 with h1 | h2 | h3
         . exact ax h1
         . have hw:=hok j bQ;rw [h2] at hw
           obtain ⟨v,hncv,af,aE⟩:=hw
           have:=(ao j k (by simp [hinp]) hj bO v true 1 hncv af aE).2.2 rfl hjlive;omega
         . have hw:=hok j bQ;rw [h3] at hw
           obtain ⟨v,hncv,af,aE⟩:=hw
           have:=((ao j k (by simp [hinp]) hj bO v false 2 hncv af aE).2.1 rfl).2.2 hjlive;omega
       have dD:tg k=1\/tg k=2\/tg k=3->decide (q11 n gs o (p+1) k)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hklive
         rcases h123 with h1 | h2 | h3
         . exact aX h1
         . have hw:=hok k bU;rw [h2] at hw
           obtain ⟨v,hncv,af,aE⟩:=hw
           have:=(ao k j (by simp [hinp]) hk cj v true 1 hncv af aE).2.2 rfl hklive;omega
         . have hw:=hok k bU;rw [h3] at hw
           obtain ⟨v,hncv,af,aE⟩:=hw
           have:=((ao k j (by simp [hinp]) hk cj v false 2 hncv af aE).2.1 rfl).2.2 hklive;omega
       set tg' : ℕ->ℕ:=fun a=>
         if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
         else if a=j\/a=k then 0
         else tg a
       have dr:∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . subst hanp;simp only [↓reduceIte]
           by_cases h3:tg j=3\/tg k=3
           . simp only [h3,↓reduceIte]
             rcases h3 with hj3 | hk3
             . have hw:=hok j bQ;rw [hj3] at hw
               obtain ⟨v,hncv,af,aE⟩:=hw
               have hh:=ao j k (by simp [hinp]) hj bO v false 2 hncv af aE
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
             . have hw:=hok k bU;rw [hk3] at hw
               obtain ⟨v,hncv,af,aE⟩:=hw
               have hh:=ao k j (by simp [hinp]) hk cj v false 2 hncv af aE
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
           . simp only [h3,↓reduceIte];trivial
         . simp only [hanp,↓reduceIte]
           by_cases hajk:a=j\/a=k
           . simp only [hajk,↓reduceIte];trivial
           . simp only [hajk,↓reduceIte]
             have cU:a ∈ liveList gs n o p:=by
               rcases (ae a).1 ha with rfl | ⟨h1,_⟩
               . exact absurd rfl hanp
               . exact h1
             exact vv hg ((qw _ _ _ _ _).1 cU).1 (hok a cU)
       have IH:=ih (p+1) (by omega) tg' dr
       have aP:(((liveList gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg' a))=
           (((liveList gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg a)):=by
         apply map_congr_left
         intro a ha
         have ⟨h1,h2,h3⟩:=(ea a).1 ha
         have h4:a≠n+p:=bE a h3
         simp [tg',h1,h2,h4]
       have aO:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a=>(val gs n a,tg' a))=
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,0)
               ((((liveList gs n o p).erase j).erase k).map fun a=>(val gs n a,tg a))):=by
         rw [wd,wd,aP]
         have df:j≠n+p:=by omega
         have es:k≠n+p:=by omega
         simp [tg',df,es]
       have IH':=Zf.perm (cv.map fun a=>(val gs n a,tg' a)) IH
       rw [lMC,aO,al] at IH'
       have cs:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=by simp [tg']
       rw [cs] at IH'
       have go:=q12 (hok j bQ)
       have gp:=q12 (hok k bU)
       refine Zf.perm (du.map fun a=>(val gs n a,tg a)).symm ?_
       refine Zf.bAnd (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         ax aX (fun h=>dB (by omega)) (fun h=>dD (by omega))
         (al ▸ dK) (al ▸ ck)
         (fun e=>cN j bQ (al ▸ e.symm)) (fun e=>cN k bU (al ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact al ▸ cN a ((ea a).1 ha).2.2
     ·
       have al:val gs n (n+p)=joinF (val gs n j) (val gs n k):=by
         funext x;rw [dF x,hop,hinp];simp [GateOp.eval]
       have aC:∀ (u:ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (v:Ff n) (c:Bb) (B:ℕ),
           (∃ x y,f (update x v false)≠f (update y v false))->
           (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B->
           (v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c/\
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B/\
           (c=true->2<=B)/\
           (c=false->q11 n gs o (p+1) u->2<=B):=by
         intro u hu hult v c B hncv af aE
         have aL:=q30 n gs v p g hg
         have ek:=vb n gs v p (by omega)
         have eZ:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [aL];exact vs n _ g dJ u hu c af
         have cn:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have fG:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [cm];simp
         have cQ:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1<=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [cn,h0];omega
         have bD:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
           rw [aL];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact af
         refine ⟨bD,cQ,?_,?_⟩
         . intro hct;subst hct
           have dt:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl true:=by
             rw [aL];simp only [qa];rw [z2 _ _ _ _ ek,hop,hinp]
             rw [hinp] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,List.map_nil,af,qg]
               cases (v3 n gs v p).1.getD k (Sum.inl false) <;> simp [ji]
             . simp only [lMC,List.map_nil,af,qg]
               cases (v3 n gs v p).1.getD j (Sum.inl false) <;> simp [ji]
           have bd:n+p ∈ liveList gs n o (p+1):=(ae (n+p)).2 (Or.inl rfl)
           have aI:=zr hm (by omega) bd hncv dt
           have cc:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) aw
             (by omega) ⟨true,dt⟩ aI
           omega
         . intro hcf hulive;subst hcf
           have bk:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have bt:=zr hm (by omega) bk hncv bD
           have cc:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) aw
             (by omega) ⟨false,bD⟩ bt
           omega
       have bS:tg j≠2:=by
         intro h2;have hw:=hok j bQ;rw [h2] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(aC j (by simp [hinp]) hj v true 1 hncv af aE).2.2.1 rfl;omega
       have ge:tg k≠2:=by
         intro h2;have hw:=hok k bU;rw [h2] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(aC k (by simp [hinp]) hk v true 1 hncv af aE).2.2.1 rfl;omega
       have ax:tg j=1->decide (q11 n gs o (p+1) j)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hjlive
         have hw:=hok j bQ;rw [h1] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(aC j (by simp [hinp]) hj v false 1 hncv af aE).2.2.2 rfl hjlive;omega
       have aX:tg k=1->decide (q11 n gs o (p+1) k)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hklive
         have hw:=hok k bU;rw [h1] at hw
         obtain ⟨v,hncv,af,aE⟩:=hw
         have:=(aC k (by simp [hinp]) hk v false 1 hncv af aE).2.2.2 rfl hklive;omega
       set tg' : ℕ->ℕ:=fun a=>
         if a=n+p then 0
         else if a=j then (if tg j=3 then 1 else 0)
         else if a=k then (if tg k=3 then 1 else 0)
         else tg a
       have dr:∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . simp [hanp,yf]
         . simp only [hanp,↓reduceIte]
           by_cases haj:a=j
           . rw [haj];simp only [↓reduceIte]
             by_cases hj3:tg j=3
             . simp only [hj3,↓reduceIte]
               have hw:=hok j bQ;rw [hj3] at hw
               obtain ⟨v,hncv,af,aE⟩:=hw
               have hh:=aC j (by simp [hinp]) hj v false 2 hncv af aE
               exact ⟨v,hncv,hh.1,by omega⟩
             . simp only [hj3,↓reduceIte];trivial
           . simp only [haj,↓reduceIte]
             by_cases hak:a=k
             . rw [hak];simp only [↓reduceIte]
               by_cases hk3:tg k=3
               . simp only [hk3,↓reduceIte]
                 have hw:=hok k bU;rw [hk3] at hw
                 obtain ⟨v,hncv,af,aE⟩:=hw
                 have hh:=aC k (by simp [hinp]) hk v false 2 hncv af aE
                 exact ⟨v,hncv,hh.1,by omega⟩
               . simp only [hk3,↓reduceIte];trivial
             . simp only [hak,↓reduceIte]
               have cU:a ∈ liveList gs n o p:=by
                 rcases (ae a).1 ha with rfl | ⟨h1,_⟩
                 . exact absurd rfl hanp
                 . exact h1
               exact vv hg ((qw _ _ _ _ _).1 cU).1 (hok a cU)
       have IH:=ih (p+1) (by omega) tg' dr
       have aP:(((liveList gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg' a))=
           (((liveList gs n o p).erase j).erase k).map (fun a=>(val gs n a,tg a)):=by
         apply map_congr_left
         intro a ha
         have ⟨h1,h2,h3⟩:=(ea a).1 ha
         have h4:a≠n+p:=bE a h3
         simp [tg',h1,h2,h4]
       have aO:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a=>(val gs n a,tg' a))=
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,if tg j=3 then 1 else 0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,if tg k=3 then 1 else 0)
               ((((liveList gs n o p).erase j).erase k).map fun a=>(val gs n a,tg a))):=by
         rw [wd,wd,aP]
         have df:j≠n+p:=by omega
         have es:k≠n+p:=by omega
         have dX:k≠j:=fun e=>fM e.symm
         simp [tg',df,es,dX]
       have IH':=Zf.perm (cv.map fun a=>(val gs n a,tg' a)) IH
       rw [lMC,aO,al] at IH'
       have cs:tg' (n+p)=0:=by simp [tg']
       rw [cs] at IH'
       refine Zf.perm (du.map fun a=>(val gs n a,tg a)).symm ?_
       refine Zf.bOr (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         bS ge ax aX
         (al ▸ dK) (al ▸ ck)
         (fun e=>cN j bQ (al ▸ e.symm)) (fun e=>cN k bU (al ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact al ▸ cN a ((ea a).1 ha).2.2
lemma q133 {n:ℕ} {gs:Lg} {o:ℕ} {f:BFn n}
   (hev:∀ x,val gs n o x=f x) (v:Ff n)
   (au:∃ x:Ff n->Bb,f (update x v (!x v))≠f x):
   (v:ℕ) ∈ liveList gs n o 0:=by
 rw [qw]
 refine ⟨by omega,?_⟩
 by_contra hnl
 have aJ: ¬ wn n gs o (v:ℕ):=by
   intro hr
   rcases q66 hr with aF | ⟨q,g,hg,aZ,hrq⟩
   . exact hnl (Or.inl aF)
   . exact hnl (Or.inr ⟨q,nZL q,g,hg,aZ,hrq⟩)
 obtain ⟨x,hx⟩:=au
 apply hx
 rw [← hev,← hev]
 have ei:∀ (p:ℕ),∀ i < n+p,wn n gs o i->
     (q3 (gs.take p) (ofFn (update x v (!x v)))).getD i false=
     (q3 (gs.take p) (ofFn x)).getD i false:=by
   intro p
   induction p with
   | zero=>
     intro i hi hr
     simp only [List.take_zero,q3,List.foldl_nil]
     have av:i < n:=by omega
     have ai:(⟨i,av⟩:Ff n)≠v:=fun e=>aJ (by simpa [← e] using hr)
     simp [av,fUN ai]
   | succ p ih=>
     intro i hi hr
     by_cases hp:p < gs.length
     . have dC:gs.take (p+1)=gs.take p++[gs[p]]:=List.take_succ_eq_append_getElem hp
       rw [dC,zd,zd]
       have fg:(q3 (gs.take p) (ofFn (update x v (!x v)))).length=n+p:=by
         rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
       have dY:(q3 (gs.take p) (ofFn x)).length=n+p:=by
         rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
       by_cases hip:i=n+p
       . subst hip
         show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
         rw [z2 _ _ _ _ fg,z2 _ _ _ _ dY]
         congr 1
         apply map_congr_left
         intro a ha
         have gQ:wn n gs o a:=q33 (List.getElem?_eq_getElem hp) hr ha
         by_cases halt:a < n+p
         . exact ih a halt gQ
         . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
       . show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
         rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
         exact ih i (by omega) hr
     . have dC:gs.take (p+1)=gs.take p:=by
         rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
       rw [dC]
       by_cases av:i < n+p
       . exact ih i av hr
       . have fN:(q3 (gs.take p) (ofFn (update x v (!x v)))).length=n+gs.length:=by
           rw [qu,List.take_of_length_le (by omega)];simp
         have gY:(q3 (gs.take p) (ofFn x)).length=n+gs.length:=by
           rw [qu,List.take_of_length_le (by omega)];simp
         rw [lGD _ _ (by omega),lGD _ _ (by omega)]
 have fi:o < n+gs.length:=by
   by_contra bZ
   have da:∀ y:Ff n->Bb,val gs n o y=false:=fun y=>
     lGD _ _ (by rw [qu];simp;omega)
   exact hx (by rw [← hev,← hev,da,da])
 have h:=ei gs.length o fi (q34 n gs o)
 rw [List.take_length] at h
 exact h
open Classical in
lemma q88 {n:ℕ} (f:BFn n) (cap:ℕ) (initTags:Ff n->ℕ)
   (aG:∃ y y':Ff n->Bb,f y≠f y')
   (au:∀ v:Ff n,∃ x:Ff n->Bb,f (update x v (!x v))≠f x)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s'))
   (s:ℕ) (hs:s<=cap) (hc:HasCircuitSize n f s):
   ∃ s',s'<=cap/\
     Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s'
       (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)):=by
 obtain ⟨gs,o,hm,ac⟩:=q56 n f s aG hc
 have dl:liveList gs n o 0=List.range n:=by
   have ad:=(List.filter_sublist (l:=List.range (n+0)) (p:=fun a=>decide (q11 n gs o 0 a)))
   simp only [nAZ] at ad
   refine List.Sublist.eq_of_length ad ?_
   have aH:(List.range n).Perm (liveList gs n o 0):=by
     refine (List.perm_ext_iff_of_nodup List.nodup_range (vy gs n o 0)).2 ?_
     intro a
     rw [List.mem_range]
     constructor
     . intro ha;exact q133 hm.hev ⟨a,ha⟩ (au ⟨a,ha⟩)
     . intro ha;exact by simpa using ((qw gs n o 0 a).1 ha).1
   exact aH.length_eq.symm
 set tg:ℕ->ℕ:=fun a=>if h:a < n then initTags ⟨a,h⟩ else 0
 have fU:∀ a ∈ liveList gs n o 0,yf n gs f 0 a (tg a):=by
   intro a ha
   rw [dl,List.mem_range] at ha
   have bz:tg a=initTags ⟨a,ha⟩:=by simp [tg,ha]
   rw [bz]
   rcases htag ⟨a,ha⟩ with h0 | ⟨h1,hnc0,hlb⟩ | ⟨h3,hnc0,hlb⟩
   . rw [h0];trivial
   . rw [h1]
     have aE:=(wz n f gs o ⟨a,ha⟩ (cap - 1) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
       have dE:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [dE];simp only [List.length_nil,zero_add];omega
   . rw [h3]
     have aE:=(wz n f gs o ⟨a,ha⟩ (cap - 2) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
       have dE:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [dE];simp only [List.length_nil,zero_add];omega
 have aU:=q123 n f gs o hm gs.length 0 (by omega) tg fU
 refine ⟨gs.length,by omega,?_⟩
 have aF:(liveList gs n o 0).map (fun a=>(val gs n a,tg a))=
     ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i):=by
   rw [dl]
   apply List.ext_getElem
   . simp
   . intro i h1 h2
     have hi:i < n:=by simpa using h2
     simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
     exact Prod.ext (q172 gs n ⟨i,hi⟩) (by simp [tg,hi])
 rw [← aF]
 exact aU
def zm {α:Type} (x:Nat) (f:Nat->α):α:=
 match x with
 | 0=>f 0
 | n+1=>f (Nat.succ n)
lemma v5 {α:Type} (x:Nat) (f:Nat->α):zm x f=f x:=by
 cases x <;> rfl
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
 Nat.lor (Nat.lor (land w mEq) (shiftRight (land w m01) d))
         (shiftLeft (land w m10) d)
def ym:Ll (Nat × Nat × Nat × Nat)->Nat->Nat
 | [],w=>w
 | sw::rest,w=>ym rest (q76 sw w)
def q72 (sh:Nat):Ll (Nat × Nat)->Ll (Nat × Nat)
 | []=>[]
 | (w,tg)::rest=>zm (shiftRight w sh) fun v=>(v,tg)::q72 sh rest
def wx (g:Ll (Nat × Nat × Nat × Nat)):Ll (Nat × Nat)->Ll (Nat × Nat)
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
 zm (Nat.xor (Nat.xor w (shiftRight w 61)) s) fun x=>
 shiftRight (Nat.mul x (Nat.xor x M128)) 104
def q199 (salt:Nat):Nat->Ll (Nat × Nat)->Nat
 | acc,[]=>acc
 | acc,(w,tg)::rest=>zm (Nat.add acc (q208 salt w tg)) fun acc' => q199 salt acc' rest
def q75 (salt:Nat) (ws:Ll (Nat × Nat)):Nat:=land (q199 salt 0 ws) 0xFFFFFF
def q205 (T i:Nat):Nat:=land (shiftRight T (Nat.mul 24 i)) 0xFFFFFF
def q192 (T i:Nat):Nat:=land (shiftRight T (Nat.mul 32 i)) 0xFFFFFFFF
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
def twEq (a b:Nat × Nat):Bb:=Nat.beq a.1 b.1&&Nat.beq a.2 b.2
def jy (x:Nat × Nat):Ll (Nat × Nat)->Option (Ll (Nat × Nat))
 | []=>none
 | a::rest=>
   if twEq x a then some rest
   else match jy x rest with
     | none=>none
     | some r=>some (a::r)
def jk:Ll (Nat × Nat)->Ll (Nat × Nat)->Bb
 | [],[]=>true
 | a::as,bs=>match jy a bs with
   | none=>false
   | some bs' => jk as bs'
 | _,_=>false
def twLt (a b:Nat × Nat):Bb:=
 if Nat.beq a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1
def q62 (x:Nat × Nat):Ll (Nat × Nat)->Ll (Nat × Nat)
 | []=>[x]
 | a::rest=>if twLt x a then x::a::rest else a::q62 x rest
def q125:Ll (Nat × Nat)->Ll (Nat × Nat)
 | []=>[]
 | a::rest=>q62 a (q125 rest)
def q158:Ll (Nat × Nat)->Ll (Nat × Nat)->Bb
 | [],_=>false
 | _,[]=>false
 | a::as,b::bs=>
   if twEq a b then q158 as bs else twLt a b
def q69 (g:Ll (Nat × Nat × Nat × Nat)) (ws:Ll (Nat × Nat)):Ll (Nat × Nat):=
 let ws':=q125 (wx g ws)
 if q158 ws' ws then ws' else ws
def q35:Ll (Ll (Nat × Nat × Nat × Nat))->Ll (Nat × Nat)->Ll (Nat × Nat)
 | [],ws=>ws
 | g::rest,ws=>q35 rest (q69 g ws)
def q186 (gens:Ll (Ll (Nat × Nat × Nat × Nat))) (ws:Ll (Nat × Nat)):Ll (Nat × Nat):=
 let s0:=q125 ws
 match gens with
 | []=>s0
 | [g]=>q69 g s0
 | _=>q35 gens (q35 gens s0)
def qi (m0 w0:Nat):Nat:=
 zm (land w0 m0) fun a=>
 zm (land (shiftRight w0 1) m0) fun b=>
 zm (land (shiftRight w0 2) m0) fun c=>
 zm (Nat.xor m0 (land (shiftRight w0 3) m0)) fun nd=>
 zm (Nat.xor m0 (land (shiftRight w0 4) m0)) fun ne=>
 zm (Nat.xor m0 (land (shiftRight w0 5) m0)) fun nf=>
 Nat.sub (Nat.add (Nat.add (land nd b) (land nd c)) (Nat.add (land a ne) (land a nf)))
         (land (land a nd) (land (Nat.lor b c) (Nat.lor ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat:=
 zm (shiftRight w sh1) fun w0=>
 zm (land w0 m1) fun a=>
 zm (land (shiftRight w0 1) m1) fun b=>
 zm (land (shiftRight w0 2) m1) fun c=>
 zm (land (shiftRight w0 3) m1) fun d=>
 zm (land (shiftRight w0 4) m1) fun e=>
 zm (land (shiftRight w0 5) m1) fun f=>
 zm (Nat.xor m1 d) fun nd=>
 zm (Nat.xor m1 e) fun ne=>
 zm (Nat.xor m1 f) fun nf=>
 zm (Nat.xor m1 a) fun na=>
 zm (Nat.xor m1 b) fun nb=>
 zm (Nat.xor m1 c) fun nc=>
 zm (Nat.sub (Nat.add (Nat.add (land nd b) (land nd c)) (Nat.add (land a ne) (land a nf)))
                (land (land a nd) (land (Nat.lor b c) (Nat.lor ne nf)))) fun v1=>
 zm (Nat.sub (Nat.add (Nat.add (land d nb) (land d nc)) (Nat.add (land na e) (land na f)))
                (land (land na d) (land (Nat.lor nb nc) (Nat.lor e f)))) fun v2=>
 zm (Nat.lor v1 v2) fun u=>
 zm (land u m12) fun hi=>
 Nat.lor hi (Nat.lor (Nat.lor (land v1 (shiftRight v1 1)) (land v2 (shiftRight v2 1)))
                     (land (land u m1) (Nat.xor m1 (shiftRight hi 1))))
inductive PList where
 | nil:PList
 | cons (w tg alo ahi nahi cw uw a0 v0w v1w postC postU postV0 postV1:Nat) (tail:PList):PList
def kt (c:Cfg):Ll (Nat × Nat)->Nat × Nat × Nat × Nat × PList
 | []=>(0,0,0,0,PList.nil)
 | (w,tg)::rest=>
   let (pC,pU,pV0,pV1,tl):=kt c rest
   let alo:=land w c.lok
   let ahi:=land (shiftRight w c.k) c.lok
   let nahi:=Nat.xor c.lok ahi
   let cw:=Nat.xor alo ahi
   let uw:=land cw ahi
   let a0:=land (shiftRight w c.sh0) c.m0all
   let v0w:=qi c.m0 a0
   let v1w:=yg c.sh1 c.m1 c.m12 w
   (Nat.lor cw pC,Nat.lor uw pU,Nat.add v0w pV0,Nat.add v1w pV1,
    PList.cons w tg alo ahi nahi cw uw a0 v0w v1w pC pU pV0 pV1 tl)
def q164:Ll (Nat × Nat)->Nat
 | []=>0
 | _::rest=>Nat.add 1 (q164 rest)
def yz (x:Nat):Ll (Nat × Nat)->Bb
 | []=>false
 | (a,_)::rest=>if Nat.beq x a then true else yz x rest
def qx:Ll (Nat × Nat)->Ll (Nat × Nat)->Ll (Nat × Nat)
 | [],ys=>ys
 | a::xs,ys=>qx xs (a::ys)
def Zc:PList->Ll (Nat × Nat)
 | PList.nil=>[]
 | PList.cons w tg _ _ _ _ _ _ _ _ _ _ _ _ tl=>(w,tg)::Zc tl
def qj (all1v:Nat) (ws:Ll (Nat × Nat)) (w:Nat):Bb:=
 !(Nat.beq w 0)&&!(Nat.beq w all1v)&&!(yz w ws)
def qb (c:Cfg) (v0Acc v0w:Nat):Bb:=
 Nat.beq (land (Nat.add (Nat.add v0Acc v0w) c.a29_0) c.b5_0) c.b5_0
def z3 (c:Cfg) (v1Tot:Nat):Bb:=
 Nat.beq (land (Nat.add v1Tot c.a29_1) c.b5_1) c.b5_1
def ke (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta alo nahi a0:Nat) (pre:Ll (Nat × Nat)):Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,PList.nil=>false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post=>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     !(Nat.beq ta 2)&&!(Nat.beq tb 2)&&
     Nat.beq (land missU (Nat.lor alo blo)) 0&&
     qb c (Nat.add pmV0 postV0) (qi c.m0 (Nat.lor a0 b0))&&
     (let w:=Nat.lor a b;qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Zc post))))
   if orHit then true
   else
     let andHit:=
       !(Nat.beq ta 1)&&!(Nat.beq tb 1)&&
       Nat.beq (land missU (Nat.lor nahi nbhi)) 0&&
       qb c (Nat.add pmV0 postV0) (qi c.m0 (land a0 b0))&&
       (let w:=land a b;let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0;
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Zc post))))
     if andHit then true
     else ke c ws onSurv a ta alo nahi a0 pre
       (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def q98 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,PList.nil=>false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
   if ke c ws onSurv a ta alo nahi a0 pre preU preV0 [] suf then true
   else q98 c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def vx (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta alo nahi a0 v0a:Nat) (pre:Ll (Nat × Nat)):Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,PList.nil=>false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post=>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let okOrA:=Nat.beq (land missU alo) 0
       let okOrB:=Nat.beq (land missU blo) 0
       if okOrA then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         if okOrB&&qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Zc post))) then true
         else if !(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
                 onSurv ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (Zc post))) then true
         else !(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
              onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Zc post)))
       else if okOrB&&!(Nat.beq tb 1) then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         qb c (Nat.add rV0 v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w&&
         onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Zc post)))
       else false
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let okAndA:=Nat.beq (land missU nahi) 0
         let okAndB:=Nat.beq (land missU nbhi) 0
         if okAndA then
           let w:=land a b
           let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (land a0 b0)
           if okAndB&&qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Zc post))) then true
           else if Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (Zc post))) then true
           else Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (Zc post)))
         else if okAndB&&Nat.beq tb 0 then
           let w:=land a b
           let wt:=if Nat.beq ta 3 then 1 else 0
           let rV0:=Nat.add pmV0 postV0
           qb c (Nat.add rV0 v0b) (qi c.m0 (land a0 b0))&&qj c.all1v ws w&&
           onSurv ((w,wt)::(b,0)::qx pre (qx mid (Zc post)))
         else false
     if andHit then true
     else vx c ws onSurv a ta alo nahi a0 v0a pre
       (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def js (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,PList.nil=>false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
   if vx c ws onSurv a ta alo nahi a0 v0a pre preU preV0 [] suf then true
   else js c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def we (c:Cfg) (ws:Ll (Nat × Nat))
   (a ta alo nahi a0 v0a:Nat):Nat->Nat->PList->Bb
 | _,_,PList.nil=>false
 | pmU,pmV0,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post=>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let okOrA:=Nat.beq (land missU alo) 0
       let okOrB:=Nat.beq (land missU blo) 0
       if okOrA then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         (okOrB&&qj c.all1v ws w)||
         (!(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w)||
         (!(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
       else if okOrB&&!(Nat.beq tb 1) then
         qb c (Nat.add (Nat.add pmV0 postV0) v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws (Nat.lor a b)
       else false
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let okAndA:=Nat.beq (land missU nahi) 0
         let okAndB:=Nat.beq (land missU nbhi) 0
         if okAndA then
           let w:=land a b
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (land a0 b0)
           (okAndB&&qj c.all1v ws w)||
           (Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w)||
           (Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
         else if okAndB&&Nat.beq tb 0 then
           qb c (Nat.add (Nat.add pmV0 postV0) v0b) (qi c.m0 (land a0 b0))&&qj c.all1v ws (land a b)
         else false
     if andHit then true
     else we c ws a ta alo nahi a0 v0a (Nat.lor pmU ub) (Nat.add pmV0 v0b) post
def q26 (c:Cfg) (ws:Ll (Nat × Nat)):Nat->Nat->PList->Bb
 | _,_,PList.nil=>false
 | preU,preV0,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf=>
   if we c ws a ta alo nahi a0 v0a preU preV0 suf then true
   else q26 c ws (Nat.lor preU ua) (Nat.add preV0 v0a) suf
def w7 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,PList.nil=>false
 | preU,preV0,pre,PList.cons a ta alo _ _ cw ua a0 v0a _ _ postU postV0 _ suf=>
   let fc:=
     !(Nat.beq ta 1)&&!(Nat.beq ta 2)&&
     (let uw:=land cw alo;
      Nat.beq (Nat.lor (Nat.lor preU postU) uw) c.lok&&
      qb c (Nat.add preV0 postV0) (qi c.m0 (Nat.xor a0 c.m0all))&&
      (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
       qj c.all1v ws w&&onSurv ((w,wt)::qx pre (Zc suf))))
   if fc then true
   else w7 c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def kd (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta alo ahi nahi a0 v0a:Nat) (pre:Ll (Nat × Nat)):
   Nat->Nat->Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,_,_,PList.nil=>false
 | pmC,pmU,pmV0,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post=>
   let rC:=Nat.lor pmC postC
   let rV1:=Nat.add pmV1 postV1
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let w:=Nat.lor a b
       let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
       if ah then
         let okA:=Nat.beq (land missU alo) 0
         let okB:=Nat.beq (land missU blo) 0
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)))&&
            qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Zc post))) then true
         else if !(Nat.beq ta 1)&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
                 onSurv ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (Zc post))) then true
         else !(Nat.beq tb 1)&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
              onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Zc post)))
       else
         Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))&&
         qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Zc post)))
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let w:=land a b
         let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
         let cw:=Nat.xor (land alo blo) (land ahi bhi)
         if ah then
           let okA:=Nat.beq (land missU nahi) 0
           let okB:=Nat.beq (land missU nbhi) 0
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (land a0 b0)
           if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)))&&
              qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Zc post))) then true
           else if Nat.beq ta 0&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w&&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (Zc post))) then true
           else Nat.beq tb 0&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w&&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (Zc post)))
         else
           Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))&&
           qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Zc post)))
     if andHit then true
     else kd c ws ah onSurv a ta alo ahi nahi a0 v0a pre
       (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV0 v0b) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q96 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,_,_,PList.nil=>false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 v0a v1a _ _ _ _ suf=>
   if kd c ws ah onSurv a ta alo ahi nahi a0 v0a pre preC preU preV0 preV1 [] suf then true
   else q96 c ws ah onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV0 v0a) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def w6 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,_,_,PList.nil=>false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo _ _ ca ua a0 v0a v1a postC postU postV0 postV1 suf=>
   let fc:=
     if Nat.beq ta 1||Nat.beq ta 2 then false
     else
       let w:=Nat.xor a c.all1v
       let wt:=if Nat.beq ta 3 then 2 else 0
       let uw:=land ca alo
       let rC:=Nat.lor preC postC
       let rU:=Nat.lor preU postU
       let rV0:=Nat.add preV0 postV0
       let rV1:=Nat.add preV1 postV1
       (Nat.beq (Nat.lor rC ca) c.lok&&
        (Nat.beq (Nat.lor rU uw) c.lok||z3 c (Nat.add rV1 v1a))&&
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (Zc suf)))||
       (Nat.beq ta 0&&Nat.beq (Nat.lor rU ca) c.lok&&
        qb c (Nat.add rV0 v0a) (qi c.m0 (Nat.xor a0 c.m0all))&&
        qj c.all1v ws w&&onSurv ((w,0)::(a,0)::qx pre (Zc suf)))
   if fc then true
   else w6 c ws onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV0 v0a) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def kc (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (totV0:Nat) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta alo ahi nahi ca a0 v1a:Nat) (pre:Ll (Nat × Nat)):
   Nat->Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,_,PList.nil=>false
 | pmC,pmU,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 _ v1b postC postU _ postV1 post=>
   let rC:=Nat.lor pmC postC
   let rV1:=Nat.add pmV1 postV1
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let rest:=qx pre (qx mid (Zc post))
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let w:=Nat.lor a b
       let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
       let v1w:=yg c.sh1 c.m1 c.m12 w
       let ta':=if Nat.beq ta 3 then 1 else 0
       let tb':=if Nat.beq tb 3 then 1 else 0
       if ah then
         let okA:=Nat.beq (land missU alo) 0
         let okB:=Nat.beq (land missU blo) 0
         (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest))||
         (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest))||
         (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest))||
         (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&qb c totV0 (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))
       else
         (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest))||
         (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest))||
         (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest))
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let w:=land a b
         let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
         let cw:=Nat.xor (land alo blo) (land ahi bhi)
         let v1w:=yg c.sh1 c.m1 c.m12 w
         if ah then
           let okA:=Nat.beq (land missU nahi) 0
           let okB:=Nat.beq (land missU nbhi) 0
           (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest))||
           (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest))||
           (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest))||
           (Nat.beq ta 0&&Nat.beq tb 0&&qb c totV0 (qi c.m0 (land a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::ws))
         else
           (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest))||
           (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest))||
           (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest))
     if andHit then true
     else kc c ws ah totV0 onSurv a ta alo ahi nahi ca a0 v1a pre
       (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q94 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (totV0:Nat) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Nat->Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,_,_,PList.nil=>false
 | preC,preU,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 _ v1a _ _ _ _ suf=>
   if kc c ws ah totV0 onSurv a ta alo ahi nahi ca a0 v1a pre preC preU preV1 [] suf then true
   else q94 c ws ah totV0 onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def w5 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,PList.nil=>false
 | preC,pre,PList.cons a ta _ _ _ ca _ _ _ _ postC _ _ _ suf=>
   let fc:=
     !(Nat.beq ta 1)&&!(Nat.beq ta 2)&&
     (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
      qj c.all1v ws w&&
      ((Nat.beq (Nat.lor (Nat.lor preC postC) ca) c.lok&&onSurv ((w,wt)::qx pre (Zc suf)))||
       (Nat.beq ta 0&&onSurv ((w,0)::ws))))
   if fc then true
   else w5 c ws onSurv (Nat.lor preC ca) ((a,ta)::pre) suf
def k9 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta alo ahi ca:Nat) (pre:Ll (Nat × Nat)):Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,PList.nil=>false
 | pmC,mid,PList.cons b tb blo bhi _ cb _ _ _ _ postC _ _ _ post=>
   let rC:=Nat.lor pmC postC
   let rest:=qx pre (qx mid (Zc post))
   let orHit:=
     !(Nat.beq ta 2)&&!(Nat.beq tb 2)&&
     (let w:=Nat.lor a b
      let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
      let ta':=if Nat.beq ta 3 then 1 else 0
      let tb':=if Nat.beq tb 3 then 1 else 0
      qj c.all1v ws w&&
      ((Nat.beq (Nat.lor rC cw) c.lok&&onSurv ((w,0)::rest))||
       (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&onSurv ((w,0)::(a,ta')::rest))||
       (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&onSurv ((w,0)::(b,tb')::rest))||
       (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))))
   if orHit then true
   else
     let andHit:=
       !(Nat.beq ta 1)&&!(Nat.beq tb 1)&&
       (let w:=land a b
        let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
        let cw:=Nat.xor (land alo blo) (land ahi bhi)
        qj c.all1v ws w&&
        ((Nat.beq (Nat.lor rC cw) c.lok&&onSurv ((w,wt)::rest))||
         (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&onSurv ((w,wt)::(a,0)::rest))||
         (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&onSurv ((w,wt)::(b,0)::rest))||
         (Nat.beq ta 0&&Nat.beq tb 0&&onSurv ((w,0)::ws))))
     if andHit then true
     else k9 c ws onSurv a ta alo ahi ca pre (Nat.lor pmC cb) ((b,tb)::mid) post
def q92 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):
   Nat->Ll (Nat × Nat)->PList->Bb
 | _,_,PList.nil=>false
 | preC,pre,PList.cons a ta alo ahi _ ca _ _ _ _ _ _ _ _ suf=>
   if k9 c ws onSurv a ta alo ahi ca pre preC [] suf then true
   else q92 c ws onSurv (Nat.lor preC ca) ((a,ta)::pre) suf
def j6 (c:Cfg) (ws:Ll (Nat × Nat)):Bb:=
 match ws with
 | [(a,_)]=>Nat.beq (Nat.xor a c.all1v) c.goalv
 | [(a,_),(b,_)]=>Nat.beq (Nat.lor a b) c.goalv||Nat.beq (land a b) c.goalv
 | _=>false
def Zp (c:Cfg) (s:Nat) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb):Bb:=
 if Nat.beq s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Nat.sub (Nat.add s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let ah:=Nat.beq totU c.lok
   match slack with
   | 0=>ah&&q98 c ws onSurv 0 0 [] pl
   | 1=>
     let bW:=z3 c totV1
     if bW then w7 c ws onSurv 0 0 [] pl||q96 c ws ah onSurv 0 0 0 0 [] pl
     else ah&&js c ws onSurv 0 0 [] pl
   | 2=>w6 c ws onSurv 0 0 0 0 [] pl||q94 c ws ah totV0 onSurv 0 0 0 [] pl
   | _=>w5 c ws onSurv 0 [] pl||q92 c ws onSurv 0 [] pl
def Zi (c:Cfg) (s:Nat) (ws:Ll (Nat × Nat)):Bb:=
 if Nat.beq s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Nat.sub (Nat.add s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let ah:=Nat.beq totU c.lok
   match slack with
   | 0=>ah&&q98 c ws (fun _=>true) 0 0 [] pl
   | 1=>
     let bW:=z3 c totV1
     if bW then w7 c ws (fun _=>true) 0 0 [] pl||q96 c ws ah (fun _=>true) 0 0 0 0 [] pl
     else ah&&q26 c ws 0 0 pl
   | 2=>w6 c ws (fun _=>true) 0 0 0 0 [] pl||q94 c ws ah totV0 (fun _=>true) 0 0 0 [] pl
   | _=>w5 c ws (fun _=>true) 0 [] pl||q92 c ws (fun _=>true) 0 [] pl
def q42 (pid:Nat):Nat->Nat->Nat × Nat
 | 0,j=>(0,j)
 | fuel+1,j=>
   let t:=Nat.div (Nat.mul (Nat.add j 1) j) 2
   if Nat.ble t pid then q42 pid fuel (Nat.add j 1)
   else (Nat.sub pid (Nat.div (Nat.mul j (Nat.sub j 1)) 2),j)
def jw:Nat->Ll (Nat × Nat)->Nat × Nat
 | _,[]=>(0,0)
 | 0,a::_=>a
 | k+1,_::rest=>jw k rest
def q38:Nat->Ll (Nat × Nat)->Ll (Nat × Nat)
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::q38 k rest
def q203 (all1v code:Nat) (ws:Ll (Nat × Nat)):Ll (Nat × Nat):=
 if Nat.ble code 32 then
   zm (Nat.sub code 1) fun c=>
   zm (shiftRight c 1) fun i=>
   let save:=Nat.beq (land c 1) 1
   let (a,ta):=jw i ws
   let wt:=if Nat.beq ta 3 then 2 else 0
   zm (Nat.xor a all1v) fun w=>
   let r:=q38 i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   zm (Nat.sub code 33) fun rem=>
   let kb:=Nat.beq (land rem 1) 1
   let ka:=Nat.beq (land (shiftRight rem 1) 1) 1
   let conj:=Nat.beq (land (shiftRight rem 2) 1) 1
   let (i,j):=q42 (shiftRight rem 3) 16 1
   let (a,ta):=jw i ws
   let (b,tb):=jw j ws
   let r:=q38 i (q38 j ws)
   if conj then
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     zm (land a b) fun w=>
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (w,wt)::r2
   else
     zm (Nat.lor a b) fun w=>
     let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
     (w,0)::r2
def q120 (all1v:Nat) (xs:Ll (Nat × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->Ll (Nat × Nat)
 | 0,_,_=>xs
 | d+1,s,j=>
   zm (q192 (PT s) j) fun e=>
   zm (land e 1023) fun code=>
   if Nat.beq code 0 then xs
   else zm (land (shiftRight e 10) 8191) fun pidx=>
     q203 all1v code (q120 all1v xs PT d (Nat.add s 1) pidx)
def Rgen (all1v cap:Nat) (xs:Ll (Nat × Nat)) (PT:Nat->Nat) (s j:Nat):Ll (Nat × Nat):=
 q120 all1v xs PT (Nat.sub cap s) s j
def Zr (shTT salt:Nat) (Rtt:Nat->Nat->Ll (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:Ll (Nat × Nat)):Bb:=
 let ztt:=q72 shTT zs
 zm (q75 salt ztt) fun h=>
 zm (q85 NN FL HT s h) fun j=>
 !(Nat.beq j 999999)&&jk ztt (Rtt s j)
def Zq (shTT salt:Nat) (g0:Ll (Nat × Nat × Nat × Nat))
   (Rtt:Nat->Nat->Ll (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:Ll (Nat × Nat)):Bb:=
 let ztt:=q72 shTT zs
 zm (q75 salt ztt) fun h0=>
 zm (q85 NN FL HT s h0) fun j0=>
 if !(Nat.beq j0 999999)&&jk ztt (Rtt s j0) then true
 else
   let ztt1:=wx g0 ztt
   zm (q75 salt ztt1) fun h1=>
   zm (q85 NN FL HT s h1) fun j1=>
   !(Nat.beq j1 999999)&&jk ztt1 (Rtt s j1)
def vm (salt:Nat) (Rtt:Nat->Nat->Ll (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat):Ll (Ll (Nat × Nat × Nat × Nat))->Ll (Nat × Nat)->Bb
 | [],ztt=>
   zm (q75 salt ztt) fun h=>
   zm (q85 NN FL HT s h) fun j=>
   !(Nat.beq j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt=>
   zm (q75 salt ztt) fun h=>
   zm (q85 NN FL HT s h) fun j=>
   if !(Nat.beq j 999999)&&jk ztt (Rtt s j) then true
   else vm salt Rtt NN FL HT s rest (wx g ztt)
def Zl (shTT salt:Nat) (path:Ll (Ll (Nat × Nat × Nat × Nat)))
   (Rtt:Nat->Nat->Ll (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:Ll (Nat × Nat)):Bb:=
 vm salt Rtt NN FL HT s path (q72 shTT zs)
def Zo (shTT salt:Nat) (gens:Ll (Ll (Nat × Nat × Nat × Nat)))
   (aut:Nat->Ll (Nat × Nat × Nat × Nat))
   (Rtt:Nat->Nat->Ll (Nat × Nat)) (NN FL HT PT:Nat->Nat)
   (s:Nat) (zs:Ll (Nat × Nat)):Bb:=
 let zsc:=q186 gens (q72 shTT zs)
 zm (q75 salt zsc) fun h=>
 zm (q85 NN FL HT s h) fun j=>
 if Nat.beq j 999999 then false
 else
   zm (shiftRight (q192 (PT s) j) 23) fun aidx=>
   jk zsc (wx (aut aidx) (Rtt s j))
def bar (cfg:Cfg) (findFn:Nat->Ll (Nat × Nat)->Bb) (R:Nat->Nat->Ll (Nat × Nat)):Nat->Nat->Bb
 | 0,i=>match R 0 i with
   | [(w,_)]=> !(Nat.beq w cfg.goalv)
   | _=>true
 | s+1,i=>
   let ws:=R (Nat.add s 1) i
   !(Zp cfg s ws fun zs=>
       !(findFn s zs)&&(Nat.beq s 0||Zi cfg (Nat.sub s 1) zs))
def span (f:Nat->Bb):Nat->Nat->Bb
 | 0,_=>true
 | n+1,i=>f i&&span f n (Nat.add i 1)
def q1 (n r:Nat):Ff n->Bb:=fun i=>r.testBit i.val
def q146 {n:Nat} (x:Ff n->Bb):Nat:=
 (List.finRange n).foldr (fun i acc=>if x i then acc|||(1 <<< i.val) else acc) 0
lemma qp {m:Nat} (hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero=>contradiction
 | succ k=>simp [Nat.testBit_succ]
lemma z7 {x m:Nat} (h:x.testBit m=true):
   (x/2 ^ m) % 2=1:=by
 rw [testBit_eq_decide_div_mod_eq] at h
 exact of_decide_eq_true h
lemma z5 {x m:Nat} (h:x.testBit m=false):
   (x/2 ^ m) % 2=0:=by
 rw [testBit_eq_decide_div_mod_eq] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat} (h:x.testBit m=true):2 ^ m<=x:=by
 have h1:=z7 h
 have h2:1<=x/2 ^ m:=by generalize x/2 ^ m=q at h1 ⊢;omega
 have h3:=Nat.mul_le_mul_right (2 ^ m) h2
 have h4:=Nat.div_mul_le_self x (2 ^ m)
 omega
lemma vz {y m:Nat} (h:y.testBit m=false):
   y % 2 ^ (m+1) < 2 ^ m:=by
 have h0:(y/2 ^ m) % 2=0:=z5 h
 have h1:y % 2 ^ (m+1)/2 ^ m=(y/2 ^ m) % 2:=by
   rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
 have h2:y % 2 ^ (m+1)/2 ^ m=0:=by rw [h1,h0]
 exact (Nat.div_eq_zero_iff.1 h2).resolve_left (Nat.ne_of_gt (n2P m))
lemma vk {y m:Nat} (h:y.testBit m=false) (k:Nat):
   (y+2 ^ m).testBit k=if k=m then true else y.testBit k:=by
 by_cases bU:k=m
 . subst bU
   have h0:=z5 h
   rw [testBit_eq_decide_div_mod_eq,Nat.add_div_right _ (n2P k)]
   simp;omega
 . simp only [bU,↓reduceIte]
   by_cases av:k < m
   . have eJ:2 ^ m=2 ^ k*2 ^ (m - k):=by
       rw [← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt av)]
     have bZ:1<=m - k:=by omega
     have hev:2 ^ (m - k) % 2=0:=by
       obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le' bZ
       rw [hq,Nat.pow_succ];omega
     rw [testBit_eq_decide_div_mod_eq,testBit_eq_decide_div_mod_eq,eJ,
         Nat.mul_comm (2 ^ k),Nat.add_mul_div_right _ _ (n2P k)]
     have:(y/2 ^ k+2 ^ (m - k)) % 2=(y/2 ^ k) % 2:=by omega
     rw [this]
   . have bZ:m+1<=k:=by omega
     have eB:y % 2 ^ (m+1)+2 ^ m < 2 ^ (m+1):=by
       have gJ:=vz h
       have gZ:2 ^ (m+1)=2 ^ m*2:=Nat.pow_succ 2 m
       omega
     have eV:(y+2 ^ m)/2 ^ (m+1)=y/2 ^ (m+1):=by
       have hd:y=2 ^ (m+1)*(y/2 ^ (m+1))+y % 2 ^ (m+1):=
         (Nat.div_add_mod y (2 ^ (m+1))).symm
       conv_lhs=>rw [hd,nAA]
       rw [Nat.mul_add_div (n2P (m+1)),Nat.div_eq_of_lt eB,nAZ]
     have fk:2 ^ k=2 ^ (m+1)*2 ^ (k - (m+1)):=by
       rw [← Nat.pow_add,Nat.add_sub_cancel' bZ]
     rw [testBit_eq_decide_div_mod_eq,testBit_eq_decide_div_mod_eq,fk,
         ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,eV]
lemma qs {y m:Nat} (h:y.testBit m=false):
   y+2 ^ m=y^^^2 ^ m:=by
 apply nEQ;intro k
 rw [vk h,nTX,Nat.testBit_two_pow]
 by_cases bU:k=m
 . subst bU;simp [h]
 . simp [bU,Ne.symm bU]
lemma jl {n:Nat} (x:Ff n->Bb) (k:Nat):
   (q146 x).testBit k=if h:k < n then x ⟨k,h⟩ else false:=by
 have cy:∀ (l:Ll (Ff n)),l.Nodup->
     (l.foldr (fun i acc=>if x i then acc|||(1 <<< i.val) else acc) 0).testBit k=
     if h:k < n then (if ⟨k,h⟩ ∈ l then x ⟨k,h⟩ else false) else false:=by
   intro l cN
   induction l with
   | nil=>simp
   | cons a t ih=>
     obtain ⟨hat,hndt⟩:=List.nodup_cons.1 cN
     simp only [lFC]
     have iht:=ih hndt
     by_cases hxa:x a=true
     . simp only [hxa,↓reduceIte,nTO,testBit_shiftLeft,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases aF:(⟨k,hk⟩:Ff n)=a
         . subst aF;simp [hxa]
         . have ai:k≠a.val:=fun e=>aF (Fin.ext e)
           have h0:(decide (a.val<=k)&&(1:Nat).testBit (k - a.val))=false:=by
             cases am:decide (a.val<=k)
             . simp
             . have et:a.val<=k:=of_decide_eq_true am
               simp [qp (by omega:k - a.val≠0)]
           simp [aF,h0]
       . have ai:a.val < k:=by omega
         simp [hk,qp (by omega:k - a.val≠0)]
     . simp only [hxa,bFT,↓reduceIte,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases aF:(⟨k,hk⟩:Ff n)=a
         . rw [aF];simp [hat,hxa]
         . simp [aF]
       . simp [hk]
 have h:=cy (List.finRange n) (List.nodup_finRange n)
 simpa [q146,List.mem_finRange] using h
lemma q178 {n:Nat} (x:Ff n->Bb):q146 x < 2 ^ n:=by
 apply Nat.lt_pow_two_of_testBit
 intro k hk
 rw [jl]
 simp [show ¬ k < n by omega]
lemma q57 {n:Nat} (x:Ff n->Bb):q1 n (q146 x)=x:=by
 funext i
 simp [q1,jl,i.isLt]
def encL {n:Nat} (rows:Ll Nat) (f:BFn n):Nat:=
 rows.foldr (fun r acc=>acc*2+if f (q1 n r) then 1 else 0) 0
def encTT (n:Nat) (f:BFn n):Nat:=encL (List.range (2 ^ n)) f
lemma z8 {n:Nat} (rows:Ll Nat) (f:BFn n) (i:Nat):
   (encL rows f).testBit i=match rows[i]? with | some r=>f (q1 n r) | none=>false:=by
 induction rows generalizing i with
 | nil=>simp [encL]
 | cons r rest ih=>
   have eU:encL (r::rest) f=encL rest f*2+if f (q1 n r) then 1 else 0:=rfl
   rw [eU]
   cases i with
   | zero=>
     cases h:f (q1 n r) <;> simp [h,Nat.testBit_zero]
   | succ k=>
     rw [Nat.testBit_succ]
     have hd:(encL rest f*2+if f (q1 n r) then 1 else 0)/2=encL rest f:=by
       cases h:f (q1 n r) <;> simp only [h,↓reduceIte,bFT] <;> omega
     rw [hd]
     exact ih k
lemma q39 {n:Nat} (rows:Ll Nat):encL (n:=n) rows (fun _=>false)=0:=by
 apply nEQ;intro i
 rw [z8];cases rows[i]? <;> simp
lemma q177 {n:Nat} (rows:Ll Nat):encL (n:=n) rows (fun _=>true)=2 ^ rows.length - 1:=by
 apply nEQ;intro i
 rw [z8,nTB]
 by_cases hi:i < rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q160 {n:Nat} (rows:Ll Nat) (f:BFn n):
   encL rows (invF f)=Nat.xor (encL rows f) (2 ^ rows.length - 1):=by
 apply nEQ;intro i
 rw [nXO,nTX,z8,z8,nTB]
 by_cases hi:i < rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi,invF]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q143 {n:Nat} (rows:Ll Nat) (f g:BFn n):
   encL rows (meetF f g)=land (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLA,nTA,z8,z8,z8]
 cases rows[i]? <;> simp [meetF]
lemma q144 {n:Nat} (rows:Ll Nat) (f g:BFn n):
   encL rows (joinF f g)=Nat.lor (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLO,nTO,z8,z8,z8]
 cases rows[i]? <;> simp [joinF]
lemma vr {n:Nat} (f:BFn n) (r:Nat):
   (encTT n f).testBit r=if r < 2 ^ n then f (q1 n r) else false:=by
 unfold encTT;rw [z8]
 by_cases hr:r < 2 ^ n
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma yc {n:Nat}:Function.Injective (encTT n):=by
 intro f g h
 funext x
 have h1:=congrArg (fun m=>m.testBit (q146 x)) h
 rw [vr,vr] at h1
 simp only [q178 x,↓reduceIte,q57] at h1
 exact h1
lemma q116 {n:Nat} (pre:Ll Nat) (f:BFn n):
   shiftRight (encL (pre++List.range (2 ^ n)) f) pre.length=encTT n f:=by
 apply nEQ;intro i
 change ((encL (pre++List.range (2 ^ n)) f) >>> pre.length).testBit i=(encTT n f).testBit i
 rw [Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow,z8,vr]
 rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
 by_cases hi:i < 2 ^ n
 . rw [List.getElem?_eq_getElem (by simp [hi])];simp [hi]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hi]
lemma q89 {n:Nat} (pre:Ll Nat):
   Function.Injective (encL (n:=n) (pre++List.range (2 ^ n))):=by
 intro f g h
 apply yc
 rw [← q116 pre f,← q116 pre g,h]
def yh {n:Nat} (i j:Ff n) (x:Ff n->Bb):Ff n->Bb:=
 fun k=>x (if k=i then j else if k=j then i else k)
lemma q104 {n:Nat} (i j:Ff n) (x:Ff n->Bb):
   yh i j (yh i j x)=x:=by
 funext k;unfold yh
 by_cases h1:k=i
 . rw [h1];by_cases h2:j=i <;> simp [h2]
 . by_cases h2:k=j
   . rw [h2];simp [Ne.symm h1]
   . simp [h1,h2]
def yu (i j r:Nat):Nat:=
 let bi:=r.testBit i
 let bj:=r.testBit j
 if bi==bj then r else Nat.xor r (Nat.lor (1 <<< i) (1 <<< j))
lemma q162 {n i j r:Nat} (hi:i < n) (hj:j < n) (hr:r < 2 ^ n):
   yu i j r < 2 ^ n:=by
 unfold yu;dsimp only
 split
 . exact hr
 . apply Nat.lt_pow_two_of_testBit
   intro k hk
   rw [nXO,nTX,nLO,nTO,
       testBit_shiftLeft,testBit_shiftLeft]
   have gP:r.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hk))
   simp [gP,qp (by omega:k - i≠0),qp (by omega:k - j≠0)]
lemma z9 {n i j r:Nat} (hi:i < n) (hj:j < n):
   q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,hj⟩ (q1 n r):=by
 funext k
 simp only [q1,yh,yu]
 by_cases aF:r.testBit i=r.testBit j
 . simp only [aF,beq_self_eq_true,↓reduceIte]
   by_cases hki:k=⟨i,hi⟩
   . rw [hki];simp [aF]
   . by_cases dX:k=⟨j,hj⟩
     . rw [dX];split <;> simp [aF]
     . simp [hki,dX]
 . have fF:(r.testBit i==r.testBit j)=false:=beq_false_of_ne aF
   simp only [fF,bFT,↓reduceIte,nXO,nTX,nLO,
     nTO,testBit_shiftLeft]
   by_cases hki:k=⟨i,hi⟩
   . subst hki
     simp only [↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
     cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
   . by_cases dX:k=⟨j,hj⟩
     . subst dX
       simp only [hki,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
       cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
     . have h1:k.val≠i:=fun e=>hki (Fin.ext e)
       have h2:k.val≠j:=fun e=>dX (Fin.ext e)
       have hb:∀ m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val - m))=false:=by
         intro m ai
         cases am:decide (m<=k.val)
         . simp
         . have et:m<=k.val:=of_decide_eq_true am
           simp [qp (by omega:k.val - m≠0)]
       simp [hki,dX,hb i h1,hb j h2]
def w9 (n i j:Nat):Nat × Nat × Nat × Nat:=
 let d:=2 ^ j - 2 ^ i
 let N:=2 ^ n
 let m01:=(List.range N).foldr (fun x acc=>acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let m10:=(List.range N).foldr (fun x acc=>acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let mEq:=(List.range N).foldr (fun x acc=>acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,m01,m10,mEq)
lemma jx (N:Nat) (P:Nat->Bb) (r:Nat):
   ((List.range N).foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r=
   if r < N then P r else false:=by
 have cy:∀ (l:Ll Nat) (r:Nat),
     (l.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r=
     match l[r]? with | some x=>P x | none=>false:=by
   intro l
   induction l with
   | nil=>intro r;simp
   | cons a t ih=>
     intro r;simp only [lFC]
     cases r with
     | zero=>cases h:P a <;> simp [h,Nat.testBit_zero]
     | succ k=>
       rw [Nat.testBit_succ]
       have hd:((t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0)/2
           = t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0:=by
         cases P a <;> simp only [↓reduceIte,bFT] <;> omega
       rw [hd];exact ih k
 rw [cy]
 by_cases hr:r < N
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma j3 {n i j:Nat} (hij:i < j) (hjn:j < n) (g:BFn n):
   q76 (w9 n i j) (encTT n g)=
     encTT n (fun x=>g (yh ⟨i,by omega⟩ ⟨j,hjn⟩ x)):=by
 have hi:i < n:=by omega
 have fk:2 ^ i < 2 ^ j:=Nat.pow_lt_pow_right (by omega) hij
 have cr:∀ x m,x.testBit m=true->x - 2 ^ m+2 ^ m=x/\(x - 2 ^ m).testBit m=false:=by
   intro x m hm
   have am:2 ^ m<=x:=zg hm
   refine ⟨Nat.sub_add_cancel am,?_⟩
   rw [testBit_eq_decide_div_mod_eq]
   have hd:(x - 2 ^ m)/2 ^ m=x/2 ^ m - 1:=by
     have h1:x=(x - 2 ^ m)+2 ^ m:=(Nat.sub_add_cancel am).symm
     have h2:((x - 2 ^ m)+2 ^ m)/2 ^ m=(x - 2 ^ m)/2 ^ m+1:=
       Nat.add_div_right (x - 2 ^ m) (n2P m)
     rw [← h1] at h2;rw [h2];simp
   have br:=z7 hm
   rw [hd];simp;generalize x/2 ^ m=q at br ⊢;omega
 have dQ:∀ (a b:Nat),a < b->b < n->∀ x < 2 ^ n,
     (x.testBit a=false->x.testBit b=true->x - (2 ^ b - 2 ^ a)=yu a b x)/\
     (x.testBit a=true->x.testBit b=false->x+(2 ^ b - 2 ^ a)=yu a b x):=by
   intro a b hab hbn x _
   have gu:2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by omega) hab
   have eC:∀ (m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k - m))=decide (m=k):=by
     intro m k
     by_cases hmk:m=k
     . subst hmk;simp
     . cases am:decide (m<=k)
       . simp [hmk]
       . have et:m<=k:=of_decide_eq_true am
         simp [hmk,qp (by omega:k - m≠0)]
   constructor
   . intro cU hb1
     have ⟨hsub_eq,hsub0⟩:=cr x b hb1
     have dO:(x - 2 ^ b).testBit a=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have ay:=congrArg (fun z=>z.testBit a) h2
       rw [nTX,Nat.testBit_two_pow,cU] at ay
       have gC:b≠a:=by omega
       simp [gC] at ay;exact ay
     have h2:x - (2 ^ b - 2 ^ a)=(x - 2 ^ b)+2 ^ a:=by
       conv_lhs=>rw [← hsub_eq]
       rw [Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt gu)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ b)^^^2 ^ b:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ b)+2 ^ a=(x - 2 ^ b)^^^2 ^ a:=qs dO
     unfold yu;dsimp only
     simp only [cU,hb1]
     change ((x - 2 ^ b)+2 ^ a).testBit k=(Nat.xor x (Nat.lor (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs=>rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,testBit_shiftLeft,testBit_shiftLeft,Nat.testBit_two_pow,
         Nat.testBit_two_pow,eC a k,eC b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
   . intro fv hb0
     have ⟨hsub_eq,hsub0⟩:=cr x a fv
     have dP:(x - 2 ^ a).testBit b=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have ay:=congrArg (fun z=>z.testBit b) h2
       rw [nTX,Nat.testBit_two_pow,hb0] at ay
       have fD:a≠b:=by omega
       simp [fD] at ay;exact ay
     have h2:x+(2 ^ b - 2 ^ a)=(x - 2 ^ a)+2 ^ b:=by
       conv_lhs=>rw [← hsub_eq]
       rw [nAA,Nat.add_sub_cancel' (le_of_lt gu)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ a)^^^2 ^ a:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ a)+2 ^ b=(x - 2 ^ a)^^^2 ^ b:=qs dP
     unfold yu;dsimp only
     simp only [fv,hb0]
     change ((x - 2 ^ a)+2 ^ b).testBit k=(Nat.xor x (Nat.lor (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs=>rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,testBit_shiftLeft,testBit_shiftLeft,Nat.testBit_two_pow,
         Nat.testBit_two_pow,eC a k,eC b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
 have cO:(2 ^ (j - i) - 1) % 2=1:=by
   have bZ:1<=j - i:=by omega
   have hev:2 ^ (j - i) % 2=0:=by
     obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' bZ
     rw [hm,Nat.pow_succ];omega
   have eA:2<=2 ^ (j - i):=by
     have:=Nat.pow_le_pow_right (by omega:0 < 2) bZ;simpa using this
   omega
 have bB:∀ r,(r+(2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r
   have eJ:2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
   have h1:(r+(2 ^ j - 2 ^ i))/2 ^ i=r/2 ^ i+(2 ^ (j - i) - 1):=by
     rw [eJ,Nat.mul_comm,Nat.add_mul_div_right _ _ (n2P i)]
   rw [testBit_eq_decide_div_mod_eq,testBit_eq_decide_div_mod_eq,h1]
   generalize r/2 ^ i=q;generalize 2 ^ (j - i) - 1=c at cO ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have bc:∀ r,2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r am
   have eJ:2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
   have h1:(r - (2 ^ j - 2 ^ i))/2 ^ i=r/2 ^ i - (2 ^ (j - i) - 1):=by
     have h2:r=(r - (2 ^ j - 2 ^ i))+(2 ^ j - 2 ^ i):=(Nat.sub_add_cancel am).symm
     have h3:((r - (2 ^ j - 2 ^ i))+2 ^ i*(2 ^ (j - i) - 1))/2 ^ i
         = (r - (2 ^ j - 2 ^ i))/2 ^ i+(2 ^ (j - i) - 1):=by
       rw [Nat.mul_comm (2 ^ i),Nat.add_mul_div_right _ _ (n2P i)]
     rw [← eJ,← h2] at h3;rw [h3,Nat.add_sub_cancel]
   have bF:2 ^ (j - i) - 1<=r/2 ^ i:=by
     rw [eJ] at am
     exact (Nat.le_div_iff_mul_le (n2P i)).2 (by rw [Nat.mul_comm];exact am)
   rw [testBit_eq_decide_div_mod_eq,testBit_eq_decide_div_mod_eq,h1]
   generalize r/2 ^ i=q at bF ⊢;generalize 2 ^ (j - i) - 1=c at cO bF ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have dN:∀ (x d k:Nat),(shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k - d)):=by
   intro x d k
   change (x <<< d).testBit k=_
   rw [testBit_shiftLeft]
 apply nEQ
 intro r
 unfold q76 w9
 simp only [nLO,nLA,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,
   nTO,nTA,Nat.testBit_div_two_pow,dN,
   jx,vr]
 by_cases hr:r < 2 ^ n
 . simp only [hr,↓reduceIte]
   have gv:=dQ i j hij hjn r hr
   cases hri:r.testBit i <;> cases hrj:r.testBit j
   ·
     have h00_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h00_eq]
     have dn:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [bB,hri];rfl
     have bK:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       intro am;rw [bc r am,hri];rfl
     have cF:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
       intro am
       have h1:(r - (2 ^ j - 2 ^ i))+2 ^ j=r+2 ^ i:=by omega
       have bF:1<=r/2 ^ j:=by
         have dp:r/2 ^ j≠0:=by
           intro hz
           have av:r < 2 ^ j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (n2P j))
           have dm:r - (2 ^ j - 2 ^ i) < 2 ^ i:=by omega
           have gD:(r - (2 ^ j - 2 ^ i)).testBit i=false:=Nat.testBit_lt_two_pow dm
           have:=bK am;rw [gD] at this;cases this
         generalize r/2 ^ j=q at dp ⊢;omega
       have dx:(r - (2 ^ j - 2 ^ i))/2 ^ j=r/2 ^ j - 1:=by
         have h2:(r+2 ^ i)/2 ^ j=r/2 ^ j:=by
           have eB:r % 2 ^ j+2 ^ i < 2 ^ j:=by
             have fP:(r % 2 ^ j).testBit i=false:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
             have fO:r % 2 ^ j < 2 ^ j:=Nat.mod_lt r (n2P j)
             apply Nat.lt_pow_two_of_testBit;intro k hk
             rw [vk fP]
             have ai:k≠i:=by omega
             simp only [ai,↓reduceIte]
             exact Nat.testBit_lt_two_pow (lt_of_lt_of_le fO (Nat.pow_le_pow_right (by omega) hk))
           have bR:r=2 ^ j*(r/2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm
           conv_lhs=>rw [bR,nAA]
           rw [Nat.mul_add_div (n2P j),Nat.div_eq_of_lt eB,nAZ]
         have h3:((r - (2 ^ j - 2 ^ i))+2 ^ j)/2 ^ j=(r - (2 ^ j - 2 ^ i))/2 ^ j+1:=
           Nat.add_div_right _ (n2P j)
         rw [h1,h2] at h3;omega
       have ga:=z5 hrj
       rw [testBit_eq_decide_div_mod_eq,dx];simp
       generalize r/2 ^ j=q at bF ga ⊢;omega
     have bM:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [dn]
     have bN:(decide (2 ^ j - 2 ^ i<=r)&&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases am:2 ^ j - 2 ^ i<=r
       . simp [am,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,cF am]
       . simp [am]
     rw [bM,bN];simp
   ·
     have ff:2 ^ j<=r:=zg hrj
     have am:2 ^ j - 2 ^ i<=r:=le_trans (Nat.sub_le _ _) ff
     have bg:r - (2 ^ j - 2 ^ i)=yu i j r:=gv.1 hri hrj
     have cG:r - (2 ^ j - 2 ^ i) < 2 ^ n:=by omega
     have dz:(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       rw [bg];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have dA:(r - (2 ^ j - 2 ^ i)).testBit j=false:=by
       rw [bg];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Ff n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have ew:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [bB,hri];rfl
     have bM:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [ew]
     rw [bM]
     simp [am,cG,dz,dA]
     rw [bg,z9 hi hjn]
   ·
     have bg:r+(2 ^ j - 2 ^ i)=yu i j r:=gv.2 hri hrj
     have cG:r+(2 ^ j - 2 ^ i) < 2 ^ n:=by rw [bg];exact q162 hi hjn hr
     have dz:(r+(2 ^ j - 2 ^ i)).testBit i=false:=by
       rw [bg];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have dA:(r+(2 ^ j - 2 ^ i)).testBit j=true:=by
       rw [bg];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Ff n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have bK:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro am;rw [bc r am,hri];rfl
     have bN:(decide (2 ^ j - 2 ^ i<=r)&&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases am:2 ^ j - 2 ^ i<=r
       . simp [am,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,bK am]
       . simp [am]
     rw [bN]
     simp [cG,dz,dA]
     rw [bg,z9 hi hjn]
   ·
     have h11_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h11_eq]
     have ex:(r+(2 ^ j - 2 ^ i)).testBit j=false:=by
       have gq:2 ^ i<=r:=zg hri
       have dy:(r - 2 ^ i)/2 ^ j=r/2 ^ j:=by
         have br:(r % 2 ^ j).testBit i=true:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
         have fR:2 ^ i<=r % 2 ^ j:=zg br
         have bR:r=2 ^ j*(r/2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm
         have ad:r - 2 ^ i=2 ^ j*(r/2 ^ j)+(r % 2 ^ j - 2 ^ i):=by omega
         have av:r % 2 ^ j - 2 ^ i < 2 ^ j:=lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt r (n2P j))
         rw [ad,Nat.mul_add_div (n2P j),Nat.div_eq_of_lt av,nAZ]
       have h1:r+(2 ^ j - 2 ^ i)=(r - 2 ^ i)+2 ^ j:=by omega
       rw [testBit_eq_decide_div_mod_eq,h1,Nat.add_div_right _ (n2P j),dy]
       have hB:=z7 hrj
       simp;omega
     have bK:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro am;rw [bc r am,hri];rfl
     have bM:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [ex]
     have bN:(decide (2 ^ j - 2 ^ i<=r)&&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases am:2 ^ j - 2 ^ i<=r
       . simp [am,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,bK am]
       . simp [am]
     rw [bM,bN];simp
 ·
   have fL: ¬ (r+(2 ^ j - 2 ^ i) < 2 ^ n):=by omega
   simp only [hr,fL,↓reduceIte,Bool.and_false,Bool.false_or]
   by_cases am:2 ^ j - 2 ^ i<=r
   . by_cases dm:r - (2 ^ j - 2 ^ i) < 2 ^ n
     . have cF:(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
         have gm:2 ^ (n - j) - 1<=(r - (2 ^ j - 2 ^ i))/2 ^ j:=by
           have h1:2 ^ j*(2 ^ (n - j) - 1)=2 ^ n - 2 ^ j:=by
             rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
           have h2:2 ^ n - 2 ^ j<=r - (2 ^ j - 2 ^ i):=
             le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega:2 ^ n<=r) _)
           exact (Nat.le_div_iff_mul_le (n2P j)).2 (by rw [Nat.mul_comm,h1];exact h2)
         have gt:(r - (2 ^ j - 2 ^ i))/2 ^ j < 2 ^ (n - j):=by
           have h1:2 ^ n=2 ^ j*2 ^ (n - j):=by
             rw [← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
           exact (Nat.div_lt_iff_lt_mul (n2P j)).2 (by rw [Nat.mul_comm,← h1];exact dm)
         have eX:(r - (2 ^ j - 2 ^ i))/2 ^ j=2 ^ (n - j) - 1:=by omega
         rw [testBit_eq_decide_div_mod_eq,eX]
         have dV:1<=n - j:=by omega
         have hev:2 ^ (n - j) % 2=0:=by
           obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' dV
           rw [hm,Nat.pow_succ];omega
         have eA:2<=2 ^ (n - j):=by
           have:=Nat.pow_le_pow_right (by omega:0 < 2) dV;simpa using this
         simp;omega
       simp [am,dm,cF]
     . simp [am,dm]
   . simp [am]
def q163 (n:Nat) (ps:Ll (Nat × Nat)):Ll (Nat × Nat × Nat × Nat):=
 ps.map fun p=>w9 n p.1 p.2
def kq (n:Nat) (ps:Ll (Nat × Nat)):Bb:=
 ps.all fun p=>decide (p.1 < p.2)&&decide (p.2 < n)
def zc {n:Nat}:Ll (Nat × Nat)->(Ff n->Bb)->(Ff n->Bb)
 | [],x=>x
 | (i,j)::rest,x=>
   if h:i < n/\j < n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
   else zc rest x
lemma wv {n:Nat} (ps:Ll (Nat × Nat)) (x:Ff n->Bb):
   zc ps.reverse (zc ps x)=x:=by
 have eT:∀ (a b:Ll (Nat × Nat)) (y:Ff n->Bb),
     zc (a++b) y=zc a (zc b y):=by
   intro a;induction a with
   | nil=>intro b y;rfl
   | cons p t ih=>
     intro b y;rcases p with ⟨i,j⟩
     simp only [lCA,zc];split <;> rw [ih]
 induction ps generalizing x with
 | nil=>rfl
 | cons p t ih=>
   rcases p with ⟨i,j⟩
   simp only [lRC,eT,zc]
   split
   . rename_i h
     rw [q104,ih]
   . exact ih x
lemma jm {n:Nat} (ps:Ll (Nat × Nat)) (hv:kq n ps=true) (g:BFn n):
   ym (q163 n ps) (encTT n g)=encTT n (fun x=>g (zc ps x)):=by
 induction ps generalizing g with
 | nil=>rfl
 | cons p rest ih=>
   rcases p with ⟨i,j⟩
   simp only [kq,List.all_cons,bAT,decide_eq_true_eq] at hv
   obtain ⟨⟨hij,hjn⟩,hrest⟩:=hv
   change ym (w9 n i j::q163 n rest) (encTT n g)=_
   simp only [ym]
   rw [j3 hij hjn g,ih hrest]
   congr 1;funext x
   have av:i < n/\j < n:=by omega
   simp only [zc]
   split
   . rfl
   . contradiction
def vh {n:Nat} (f:BFn n) (sws:Ll (Nat × Nat × Nat × Nat)):Prop:=
 ∃ π:(Ff n->Bb)->(Ff n->Bb),
   Function.Bijective π/\(∀ x,f (π x)=f x)/\
   ∀ g:BFn n,ym sws (encTT n g)=encTT n (fun x=>g (π x))
lemma kw {n:Nat} (f:BFn n) (ps:Ll (Nat × Nat))
   (hv:kq n ps=true)
   (hfix:ym (q163 n ps) (encTT n f)=encTT n f):
   vh f (q163 n ps):=by
 refine ⟨zc ps,?_,?_,fun g=>jm ps hv g⟩
 . constructor
   . intro x y h
     have:=congrArg (zc ps.reverse) h
     simpa [wv] using this
   . intro y
     refine ⟨zc ps.reverse y,?_⟩
     have:=wv ps.reverse y
     simpa using this
 . intro x
   rw [jm ps hv f] at hfix
   exact congrFun (yc hfix) x
lemma q138 {n:Nat} (f:BFn n):vh f []:=
 ⟨id,Function.bijective_id,fun _=>rfl,fun _=>rfl⟩
lemma wp {n:Nat} {f:BFn n} {s:Nat} {ws:Ll (BFn n × Nat)}
   (π:(Ff n->Bb)->(Ff n->Bb)) (hbij:Function.Bijective π) (hfix:∀ x,f (π x)=f x)
   (h:Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s ws):
   Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s
     (ws.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 let φ:BFn n->BFn n:=fun g x=>g (π x)
 have hφ:Function.Injective φ:=by
   intro g1 g2 aF;funext y
   obtain ⟨x,rfl⟩:=hbij.2 y
   exact congrFun aF x
 exact @Zf.map (BFn n) (BFn n) φ hφ
   invF meetF joinF (fun _=>false) (fun _=>true) f
   invF meetF joinF (fun _=>false) (fun _=>true) f
   rfl rfl (funext hfix) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) s ws h
def z6 (x i:Nat):Nat:=(x/64 ^ i) % 64
lemma q185 (i:Nat):64 ^ i=2 ^ (6*i):=by
 rw [show (64:Nat)=2 ^ 6 by decide,← Nat.pow_mul]
lemma qo (x i k:Nat):
   (z6 x i).testBit k=if k < 6 then x.testBit (6*i+k) else false:=by
 unfold z6
 rw [q185,show (64:Nat)=2 ^ 6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases hk:k < 6
 . simp [hk,nAC]
 . simp [hk]
lemma wg {x y:Nat} (h:∀ i,z6 x i=z6 y i):x=y:=by
 apply nEQ;intro k
 have h1:=congrArg (fun z=>z.testBit (k % 6)) (h (k/6))
 have hm:k % 6 < 6:=Nat.mod_lt k (by decide)
 rw [qo,qo] at h1
 simp only [hm,↓reduceIte,Nat.div_add_mod] at h1
 exact h1
lemma z1 (x i:Nat):z6 (x/64) i=z6 x (i+1):=by
 unfold z6
 rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (64 ^ i) 64]
lemma q24:∀ {x y:Nat},(∀ i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h
 induction hn:x+y using Nat.strong_induction_on generalizing x y with
 | _ n ih=>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   by_cases hq:x/64+y/64 < x+y
   . have bR:y/64<=x/64:=
       ih (x/64+y/64) (by omega) (fun i=>by rw [z1,z1];exact h (i+1)) rfl
     omega
   . omega
lemma q25 {x y:Nat} (h:∀ j,z6 x j+z6 y j < 64) (i:Nat):
   z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero=>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih=>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   have bR:(x+y)/64=x/64+y/64:=by omega
   rw [← z1,bR,← z1,← z1]
   exact ih (fun j=>by rw [z1,z1];exact h (j+1))
lemma q188 {x y:Nat} (h:∀ j,z6 y j<=z6 x j) (i:Nat):
   z6 (x - y) i=z6 x i - z6 y i:=by
 induction i generalizing x y with
 | zero=>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have am:y<=x:=q24 h
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih=>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have am:y<=x:=q24 h
   have bR:(x - y)/64=x/64 - y/64:=by omega
   rw [← z1,bR,← z1,← z1]
   exact ih (fun j=>by rw [z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (land x y) i=land (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTA]
lemma wb (x y i:Nat):z6 (Nat.lor x y) i=Nat.lor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLO,nLO,nTO,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTO]
lemma q110 (x y i:Nat):z6 (Nat.xor x y) i=Nat.xor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nXO,nXO,nTX,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTX]
def qe (m val:Nat):Nat:=
 match m with
 | 0=>0
 | m'+1=>val+64*qe m' val
lemma v0 (m val i:Nat) (hv:val < 64):
   z6 (qe m val) i=if i < m then val else 0:=by
 induction m generalizing i with
 | zero=>simp [qe,z6]
 | succ m ih=>
   cases i with
   | zero=>simp only [qe,z6,Nat.pow_zero,Nat.div_one,Nat.zero_lt_succ,↓reduceIte];omega
   | succ k=>
     rw [← z1]
     have hd:qe (m+1) val/64=qe m val:=by simp only [qe];omega
     rw [hd,ih k]
     by_cases h:k < m <;> simp [h,show k+1 < m+1 ↔ k < m by omega]
def v6 (a b c d e f:Bb):Nat:=
 let nd:=!d;let ne:=!e;let nf:=!f
 (if nd&&b then 1 else 0)+(if nd&&c then 1 else 0)+
 (if a&&ne then 1 else 0)+(if a&&nf then 1 else 0) -
 (if (a&&nd)&&((b||c)&&(ne||nf)) then 1 else 0)
def zq (a b c d e f:Bb):Nat:=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma q122:v6 true true true false false false=3:=by decide
lemma yr:∀ a b c d e f:Bb,v6 a b c d e f<=3:=by decide
lemma q52:∀ a b c d e f:Bb,zq a b c d e f<=3:=by decide
lemma k7:∀ a b c d e f:Bb,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀ a b c d e f:Bb,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bb,
   v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2)<=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bb,
   v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2)<=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bb):
   zq (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2)<=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=w4 a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=kl (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_or]
 omega
lemma je (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bb):
   zq (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2)<=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=kl a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=w4 (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_and]
 omega
lemma wc (w s m i:Nat):
   z6 (land (shiftRight w s) (qe m 1)) i=
     if i < m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero=>
     simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,bATR]
     change (w >>> s).testBit (6*i)=_
     rw [nTS,nAC s (6*i)]
     cases h:w.testBit (6*i+s) <;> simp [h]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     cases w.testBit (6*i+s) <;> simp [qp (by omega:k'+1≠0)]
 . simp [hi,nLA]
lemma yy (m w0 i:Nat):
   z6 (qi (qe m 1) w0) i=
     if i < m then
       v6 (w0.testBit (6*i)) (w0.testBit (6*i+1)) (w0.testBit (6*i+2))
               (w0.testBit (6*i+3)) (w0.testBit (6*i+4)) (w0.testBit (6*i+5))
     else 0:=by
 unfold qi
 simp only [v5]
 have cR:∀ s j,z6 (land (shiftRight w0 s) (qe m 1)) j=
     if j < m then (if w0.testBit (6*j+s) then 1 else 0) else 0:=fun s j=>wc w0 s m j
 have cV:∀ j,z6 (land w0 (qe m 1)) j=
     if j < m then (if w0.testBit (6*j) then 1 else 0) else 0:=fun j=>by
   have:=cR 0 j;simpa using this
 have cH:∀ s j,z6 (Nat.xor (qe m 1) (land (shiftRight w0 s) (qe m 1))) j=
     if j < m then (if !(w0.testBit (6*j+s)) then 1 else 0) else 0:=by
   intro s j
   rw [q110,v0 m 1 j (by decide),cR s j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte];cases w0.testBit (6*j+s) <;> decide
   . simp [hj]
 set a:=land w0 (qe m 1)
 set b:=land (shiftRight w0 1) (qe m 1)
 set c:=land (shiftRight w0 2) (qe m 1)
 set nd:=Nat.xor (qe m 1) (land (shiftRight w0 3) (qe m 1))
 set ne:=Nat.xor (qe m 1) (land (shiftRight w0 4) (qe m 1))
 set nf:=Nat.xor (qe m 1) (land (shiftRight w0 5) (qe m 1))
 have bo:∀ bx by_:Bb,
     land (if bx then 1 else 0) (if by_ then 1 else 0)=if bx&&by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have eh:∀ bx by_:Bb,
     Nat.lor (if bx then 1 else 0) (if by_ then 1 else 0)=if bx||by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have hL:∀ j,z6 (land nd b) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+1) then 1 else 0) else 0:=by
   intro j;rw [v9,cH 3 j,cR 1 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact bo _ _
   . simp [hj]
 have fs:∀ j,z6 (land nd c) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+2) then 1 else 0) else 0:=by
   intro j;rw [v9,cH 3 j,cR 2 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact bo _ _
   . simp [hj]
 have ft:∀ j,z6 (land a ne) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+4)) then 1 else 0) else 0:=by
   intro j;rw [v9,cV j,cH 4 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact bo _ _
   . simp [hj]
 have fu:∀ j,z6 (land a nf) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+5)) then 1 else 0) else 0:=by
   intro j;rw [v9,cV j,cH 5 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact bo _ _
   . simp [hj]
 have eN:∀ j,z6 (land (land a nd) (land (Nat.lor b c) (Nat.lor ne nf))) j=
     if j < m then (if (w0.testBit (6*j)&&!(w0.testBit (6*j+3)))&&
       ((w0.testBit (6*j+1)||w0.testBit (6*j+2))&&
        (!(w0.testBit (6*j+4))||!(w0.testBit (6*j+5)))) then 1 else 0) else 0:=by
   intro j
   rw [v9 (land a nd),v9 a nd,v9 (Nat.lor b c),wb b c,wb ne nf,
       cV j,cH 3 j,cR 1 j,cR 2 j,cH 4 j,cH 5 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,bo,eh]
   . simp [hj]
 have dT:∀ j,z6 (Nat.add (land nd b) (land nd c)) j=
     z6 (land nd b) j+z6 (land nd c) j:=fun j=>
   q25 (fun l=>by rw [hL l,fs l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have dU:∀ j,z6 (Nat.add (land a ne) (land a nf)) j=
     z6 (land a ne) j+z6 (land a nf) j:=fun j=>
   q25 (fun l=>by rw [ft l,fu l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have cI:∀ j,z6 (Nat.add (Nat.add (land nd b) (land nd c)) (Nat.add (land a ne) (land a nf))) j=
     z6 (land nd b) j+z6 (land nd c) j+(z6 (land a ne) j+z6 (land a nf) j):=by
   intro j
   have av:∀ l,z6 (Nat.add (land nd b) (land nd c)) l+z6 (Nat.add (land a ne) (land a nf)) l < 64:=by
     intro l;rw [dT l,dU l,hL l,fs l,ft l,fu l]
     by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> split <;> split <;> omega
   change z6 (_+_) j=_
   rw [q25 av j,dT j,dU j]
 have eg:∀ j,z6 (land (land a nd) (land (Nat.lor b c) (Nat.lor ne nf))) j<=
     z6 (Nat.add (Nat.add (land nd b) (land nd c)) (Nat.add (land a ne) (land a nf))) j:=by
   intro j;rw [cI j,eN j,hL j,fs j,ft j,fu j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte]
     cases w0.testBit (6*j) <;> cases w0.testBit (6*j+1) <;> cases w0.testBit (6*j+2) <;>
       cases w0.testBit (6*j+3) <;> cases w0.testBit (6*j+4) <;> cases w0.testBit (6*j+5) <;> decide
   . simp [hj]
 change z6 (_ - _) i=_
 rw [q188 eg i,cI i,eN i,hL i,fs i,ft i,fu i]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte,v6]
   omega
 . simp [hi]
lemma q51:∀ v1 v2:Nat,v1<=3->v2<=3->
   let u:=Nat.lor v1 v2
   let hi:=land u 2
   Nat.lor hi (Nat.lor (Nat.lor (land v1 (shiftRight v1 1)) (land v2 (shiftRight v2 1)))
                       (land (land u 1) (Nat.xor 1 (shiftRight hi 1))))=max v1 v2:=by
 intro v1 v2 h1 h2
 interval_cases v1 <;> interval_cases v2 <;> decide
lemma ya {v:Nat} (hv:∀ j,z6 v j<=3) (i:Nat):
   z6 (land v (shiftRight v 1)) i=land (z6 v i) (shiftRight (z6 v i) 1):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo]
 by_cases hk:k < 6
 . simp only [hk,↓reduceIte,nTA]
   change (v.testBit (6*i+k)&&(v >>> 1).testBit (6*i+k))=
     (v.testBit (6*i+k)&&((z6 v i) >>> 1).testBit k)
   rw [nTS,nTS,qo]
   by_cases hk5:k < 5
   . have gH:1+k < 6:=by omega
     simp only [gH,↓reduceIte]
     have:1+(6*i+k)=6*i+(1+k):=by omega
     rw [this]
   . have fd:k=5:=by omega
     subst fd
     have gU:z6 v i < 4:=by have:=hv i;omega
     have eF:(z6 v i).testBit 5=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le gU (by decide))
     rw [qo] at eF
     simp only [show 5 < 6 by decide,↓reduceIte] at eF
     simp [eF]
 . simp [hk]
lemma jv {hi:Nat} (hhi:∀ j,z6 hi j=0\/z6 hi j=2) (i:Nat):
   z6 (land (shiftRight hi 1) (qe m 1)) i=
     if i < m then shiftRight (z6 hi i) 1 else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero=>
     simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,bATR]
     change (hi >>> 1).testBit (6*i)=((z6 hi i) >>> 1).testBit 0
     rw [nTS,nTS,qo]
     simp [nAC]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     rcases hhi i with h0 | h2
     . rw [h0];simp
     . rw [h2];change false=((2 >>> 1:Nat).testBit (k'+1));simp [qp (by omega:k'+1≠0)]
 . simp [hm,nLA]
lemma kh (sh1 m w i:Nat):
   z6 (yg sh1 (qe m 1) (qe m 2) w) i=
     if i < m then
       zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2))
               (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5))
     else 0:=by
 unfold yg
 simp only [v5]
 set w0:=shiftRight w sh1
 have gV:∀ k,w0.testBit k=w.testBit (sh1+k):=fun k=>by
   change (w >>> sh1).testBit k=_;rw [nTS,nAC]
 set a:=land w0 (qe m 1)
 set b:=land (shiftRight w0 1) (qe m 1)
 set c:=land (shiftRight w0 2) (qe m 1)
 set d:=land (shiftRight w0 3) (qe m 1)
 set e:=land (shiftRight w0 4) (qe m 1)
 set f:=land (shiftRight w0 5) (qe m 1)
 set nd:=Nat.xor (qe m 1) d
 set ne:=Nat.xor (qe m 1) e
 set nf:=Nat.xor (qe m 1) f
 set na:=Nat.xor (qe m 1) a
 set nb:=Nat.xor (qe m 1) b
 set nc:=Nat.xor (qe m 1) c
 set v1:=Nat.sub (Nat.add (Nat.add (land nd b) (land nd c)) (Nat.add (land a ne) (land a nf)))
                   (land (land a nd) (land (Nat.lor b c) (Nat.lor ne nf)))
 set v2:=Nat.sub (Nat.add (Nat.add (land d nb) (land d nc)) (Nat.add (land na e) (land na f)))
                   (land (land na d) (land (Nat.lor nb nc) (Nat.lor e f)))
 have eG:v1=qi (qe m 1) w0:=by
   unfold qi;simp only [v5];rfl
 have gh:∀ j,z6 v1 j=if j < m then
     v6 (w0.testBit (6*j)) (w0.testBit (6*j+1)) (w0.testBit (6*j+2))
             (w0.testBit (6*j+3)) (w0.testBit (6*j+4)) (w0.testBit (6*j+5)) else 0:=by
   intro j;rw [eG,yy]
 have eH:v2=qi (qe m 1) (Nat.xor w0 (2 ^ (6*m) - 1)):=by
   have aM:∀ s,s < 6->land (shiftRight (Nat.xor w0 (2 ^ (6*m) - 1)) s) (qe m 1)=
       Nat.xor (qe m 1) (land (shiftRight w0 s) (qe m 1)):=by
     intro s hs
     apply wg;intro j
     rw [wc,q110,v0 m 1 j (by decide),wc]
     by_cases hj:j < m
     . have av:6*j+s < 6*m:=by omega
       simp only [hj,↓reduceIte,nXO,nTX,nTB,av,decide_true]
       cases w0.testBit (6*j+s) <;> decide
     . simp [hj]
   have cS:land (Nat.xor w0 (2 ^ (6*m) - 1)) (qe m 1)=
       Nat.xor (qe m 1) (land w0 (qe m 1)):=by
     have:=aM 0 (by decide);simpa using this
   have bP:∀ x,Nat.xor (qe m 1) (Nat.xor (qe m 1) x)=x:=by
     intro x;apply nEQ;intro k
     rw [nXO,nXO,nTX,nTX]
     cases (qe m 1).testBit k <;> cases x.testBit k <;> decide
   unfold qi;simp only [v5]
   rw [cS,aM 1 (by decide),aM 2 (by decide),
       aM 3 (by decide),aM 4 (by decide),aM 5 (by decide),
       bP,bP,bP]
 have gi:∀ j,z6 v2 j=if j < m then
     v6 (!(w0.testBit (6*j))) (!(w0.testBit (6*j+1))) (!(w0.testBit (6*j+2)))
             (!(w0.testBit (6*j+3))) (!(w0.testBit (6*j+4))) (!(w0.testBit (6*j+5))) else 0:=by
   intro j;rw [eH,yy]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,nXO,nTX,nTB]
     simp only [show 6*j < 6*m by omega,show 6*j+1 < 6*m by omega,
       show 6*j+2 < 6*m by omega,show 6*j+3 < 6*m by omega,
       show 6*j+4 < 6*m by omega,show 6*j+5 < 6*m by omega,
       decide_true,bBT]
   . simp [hj]
 have ch:∀ j,z6 v1 j<=3:=fun j=>by
   rw [gh j];split;exact yr _ _ _ _ _ _;omega
 have ci:∀ j,z6 v2 j<=3:=fun j=>by
   rw [gi j];split;exact yr _ _ _ _ _ _;omega
 set u:=Nat.lor v1 v2
 set hi:=land u (qe m 2)
 have cp:∀ j,z6 hi j=if j < m then land (Nat.lor (z6 v1 j) (z6 v2 j)) 2 else 0:=by
   intro j;rw [v9,wb,v0 m 2 j (by decide)]
   by_cases hj:j < m <;> simp [hj,nLA]
 have fa:∀ j,z6 hi j=0\/z6 hi j=2:=by
   intro j;rw [cp j]
   split
   . have h1:=ch j;have h2:=ci j
     generalize z6 v1 j=x at h1;generalize z6 v2 j=y at h2
     interval_cases x <;> interval_cases y <;> decide
   . left;rfl
 have fe:z6 (land (land u (qe m 1)) (Nat.xor (qe m 1) (shiftRight hi 1))) i=
     if i < m then land (land (Nat.lor (z6 v1 i) (z6 v2 i)) 1) (Nat.xor 1 (shiftRight (z6 hi i) 1)) else 0:=by
   have fY:land (land u (qe m 1)) (Nat.xor (qe m 1) (shiftRight hi 1))=
       land (land u (qe m 1)) (Nat.xor (qe m 1) (land (shiftRight hi 1) (qe m 1))):=by
     apply nEQ;intro k
     simp only [nLA,nXO,nTA,nTX]
     cases (qe m 1).testBit k <;> simp
   rw [fY,v9,v9,wb,q110,v0 m 1 i (by decide),
       jv (m:=m) fa i]
   by_cases hm:i < m <;> simp [hm,nLA]
 rw [wb,wb,wb,ya ch i,
     ya ci i,fe,cp i]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   have dZ:=q51 (z6 v1 i) (z6 v2 i) (ch i) (ci i)
   simp only at dZ
   rw [dZ,gh i,gi i]
   simp only [hm,↓reduceIte,gV,zq]
   have fv:sh1+(6*i+1)=sh1+6*i+1:=by omega
   have gy:sh1+(6*i+2)=sh1+6*i+2:=by omega
   have gz:sh1+(6*i+3)=sh1+6*i+3:=by omega
   have gA:sh1+(6*i+4)=sh1+6*i+4:=by omega
   have gB:sh1+(6*i+5)=sh1+6*i+5:=by omega
   rw [fv,gy,gz,gA,gB]
 . simp only [hm,↓reduceIte,gh i,gi i];decide
lemma q47 {α:Type} (f:α->Nat) (m:Nat)
   (hf:∀ x i,z6 (f x) i<=(if i < m then 3 else 0))
   (xs:Ll α) (ac:xs.length<=11) (i:Nat):
   z6 (xs.foldr (fun x acc=>Nat.add (f x) acc) 0) i=(xs.map fun x=>z6 (f x) i).sum/\
   (xs.map fun x=>z6 (f x) i).sum<=if i < m then 3*xs.length else 0:=by
 induction xs generalizing i with
 | nil=>simp [z6]
 | cons a t ih=>
   simp only [lLC] at ac
   have ih_all:∀ j,z6 (t.foldr (fun x acc=>Nat.add (f x) acc) 0) j=
       (t.map fun x=>z6 (f x) j).sum/\
       (t.map fun x=>z6 (f x) j).sum<=if j < m then 3*t.length else 0:=
     fun j=>ih (by omega) j
   have av:∀ j,z6 (f a) j+z6 (t.foldr (fun x acc=>Nat.add (f x) acc) 0) j < 64:=by
     intro j
     have h1:=hf a j
     have ⟨h2,h3⟩:=ih_all j
     rw [h2]
     by_cases hj:j < m <;> simp only [hj,↓reduceIte] at h1 h3 <;> omega
   simp only [lFC,lMC,List.sum_cons,lLC]
   have fE:=q25 av i
   have gE:=hf a i
   have ⟨h2,h3⟩:=ih_all i
   refine ⟨?_,?_⟩
   . change z6 (_+_) i=_;rw [fE,h2]
   . by_cases hi:i < m <;> simp only [hi,↓reduceIte] at gE h3 ⊢ <;> omega
lemma ky (S m:Nat)
   (hS_bound:∀ i,z6 S i<=if i < m then 33 else 0)
   (hS_ge3:∀ i < m,3<=z6 S i):
   Nat.beq (land (Nat.add S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw [Nat.beq_eq]
 apply wg;intro i
 have av:∀ j,z6 S j+z6 (qe m 29) j < 64:=by
   intro j;rw [v0 m 29 j (by decide)]
   have hb:=hS_bound j
   by_cases hj:j < m <;> simp only [hj,↓reduceIte] at hb ⊢ <;> omega
 rw [v9]
 change land (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i
 rw [q25 av i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   have hb:=hS_bound i;simp only [hi,↓reduceIte] at hb
   have bZ:=hS_ge3 i hi
   have h1:32<=z6 S i+29:=by omega
   have h2:z6 S i+29 < 64:=by omega
   generalize z6 S i+29=v at h1 h2
   interval_cases v <;> decide
 . simp [hi,nLA]
def j5 (rp:Nat):Nat->Nat->Ll Nat
 | 0,_=>[]
 | m+1,idx=>land (shiftRight rp (Nat.mul 7 idx)) 127::j5 rp m (Nat.add idx 1)
lemma q32 (rp m idx:Nat):(j5 rp m idx).length=m:=by
 induction m generalizing idx with
 | zero=>rfl
 | succ m ih=>simp [j5,ih]
def q106 (rp shTT:Nat):Ll Nat:=j5 rp shTT 0
def Zd (n rp shTT:Nat):Ll Nat:=q106 rp shTT++List.range (2 ^ n)
lemma jj (rp shTT:Nat):(q106 rp shTT).length=shTT:=
 q32 rp shTT 0
lemma zl (n rp shTT:Nat):(Zd n rp shTT).length=shTT+2 ^ n:=by
 simp [Zd,jj]
structure CfgOk (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Prop where
 sh0_eq:c.sh0=2*c.k
 sh0_le:c.sh0<=c.sh1
 sh1_le:c.sh1<=c.shTT
 p0_dvd:(c.sh1 - c.sh0) % 6=0
 p1_dvd:(c.shTT - c.sh1) % 6=0
 all1v_eq:c.all1v=2 ^ (c.shTT+2 ^ n) - 1
 goalv_eq:c.goalv=encL (Zd n rp c.shTT) f
 lok_eq:c.lok=2 ^ c.k - 1
 m0all_eq:c.m0all=2 ^ (6*((c.sh1 - c.sh0)/6)) - 1
 m0_eq:c.m0=qe ((c.sh1 - c.sh0)/6) 1
 a29_0_eq:c.a29_0=qe ((c.sh1 - c.sh0)/6) 29
 b5_0_eq:c.b5_0=qe ((c.sh1 - c.sh0)/6) 32
 m1_eq:c.m1=qe ((c.shTT - c.sh1)/6) 1
 m12_eq:c.m12=qe ((c.shTT - c.sh1)/6) 2
 a29_1_eq:c.a29_1=qe ((c.shTT - c.sh1)/6) 29
 b5_1_eq:c.b5_1=qe ((c.shTT - c.sh1)/6) 32
 cov_ok:∀ i < c.k,
   f (q1 n ((Zd n rp c.shTT).getD i 0))=false/\
   f (q1 n ((Zd n rp c.shTT).getD (c.k+i) 0))=true
 p0_ok:∀ i < (c.sh1 - c.sh0)/6,
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i+1) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i+2) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i+3) 0))=false/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i+4) 0))=false/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh0+6*i+5) 0))=false
 p1_ok:∀ i < (c.shTT - c.sh1)/6,
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i+1) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i+2) 0))=true/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i+3) 0))=false/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i+4) 0))=false/\
   f (q1 n ((Zd n rp c.shTT).getD (c.sh1+6*i+5) 0))=false
def w3 (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Bb:=
 let np0:=(c.sh1 - c.sh0)/6
 let np1:=(c.shTT - c.sh1)/6
 Nat.beq c.sh0 (2*c.k)&&
 Nat.ble c.sh0 c.sh1&&
 Nat.ble c.sh1 c.shTT&&
 Nat.beq ((c.sh1 - c.sh0) % 6) 0&&
 Nat.beq ((c.shTT - c.sh1) % 6) 0&&
 Nat.beq c.all1v (2 ^ (c.shTT+2 ^ n) - 1)&&
 Nat.beq c.goalv (encL (Zd n rp c.shTT) f)&&
 Nat.beq c.lok (2 ^ c.k - 1)&&
 Nat.beq c.m0all (2 ^ (6*np0) - 1)&&
 Nat.beq c.m0 (qe np0 1)&&
 Nat.beq c.a29_0 (qe np0 29)&&
 Nat.beq c.b5_0 (qe np0 32)&&
 Nat.beq c.m1 (qe np1 1)&&
 Nat.beq c.m12 (qe np1 2)&&
 Nat.beq c.a29_1 (qe np1 29)&&
 Nat.beq c.b5_1 (qe np1 32)&&
 Nat.beq (land c.goalv c.lok) 0&&
 Nat.beq (land (shiftRight c.goalv c.k) c.lok) c.lok&&
 Nat.beq (land (shiftRight c.goalv c.sh0) c.m0all) (qe np0 7)&&
 Nat.beq (land (shiftRight c.goalv c.sh1) (2 ^ (6*np1) - 1)) (qe np1 7)
lemma qm {n:Nat} (rows:Ll Nat) (f:BFn n) {idx:Nat} (h:idx < rows.length):
   (encL rows f).testBit idx=f (q1 n (rows.getD idx 0)):=by
 rw [z8,List.getElem?_eq_getElem h,getD_eq_getElem _ _ h]
lemma jn (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg)
   (h:w3 n f rp c=true):CfgOk n f rp c:=by
 unfold w3 at h
 simp only [bAT,Nat.beq_eq,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh0,h01⟩,h1t⟩,hp0d⟩,hp1d⟩,hall1⟩,hgoal⟩,hlok⟩,hm0all⟩,
   fP⟩,ha29_0⟩,hb5_0⟩,br⟩,hm12⟩,ha29_1⟩,hb5_1⟩,hcov0⟩,hcov1⟩,hp0m⟩,hp1m⟩
 have ac:(Zd n rp c.shTT).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have bu:∀ idx < c.shTT,c.goalv.testBit idx=f (q1 n ((Zd n rp c.shTT).getD idx 0)):=by
   intro idx ep
   rw [hgoal,qm _ _ (by rw [ac];exact Nat.lt_add_right (2 ^ n) ep)]
 have dh:∀ (sh m:Nat),sh+6*m<=c.shTT->
     land (shiftRight c.goalv sh) (2 ^ (6*m) - 1)=qe m 7->
     ∀ i < m,
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i) 0))=true/\
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+1) 0))=true/\
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+2) 0))=true/\
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+3) 0))=false/\
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+4) 0))=false/\
       f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+5) 0))=false:=by
   intro sh m bX aF i hi
   have ay:∀ off < 6,f (q1 n ((Zd n rp c.shTT).getD (sh+6*i+off) 0))=(7:Nat).testBit off:=by
     intro off hoff
     have h1:=congrArg (fun z=>z6 z i) aF
     rw [v0 m 7 i (by decide)] at h1
     simp only [hi,↓reduceIte] at h1
     have h2:=congrArg (fun z=>z.testBit off) h1
     rw [qo] at h2
     simp only [hoff,↓reduceIte,nLA,nTA,nTB,
       show 6*i+off < 6*m by omega,decide_true,bATR] at h2
     change (c.goalv >>> sh).testBit (6*i+off)=_ at h2
     rw [nTS,← nAA] at h2
     rw [← bu (sh+6*i+off) (by omega)]
     exact h2
   exact ⟨by simpa using ay 0 (by decide),ay 1 (by decide),ay 2 (by decide),
          ay 3 (by decide),ay 4 (by decide),ay 5 (by decide)⟩
 refine ⟨hsh0,h01,h1t,hp0d,hp1d,hall1,hgoal,hlok,hm0all,fP,ha29_0,hb5_0,br,hm12,ha29_1,hb5_1,?_,?_,?_⟩
 . intro i hi
   constructor
   . have h1:=congrArg (fun z=>z.testBit i) hcov0
     rw [nLA,nTA,hlok,nTB,nZT] at h1
     simp only [hi,decide_true,bATR] at h1
     rw [← bu i (by omega)];exact h1
   . have h1:=congrArg (fun z=>z.testBit i) hcov1
     rw [nLA,nTA,hlok,nTB] at h1
     simp only [hi,decide_true,bATR] at h1
     change (c.goalv >>> c.k).testBit i=true at h1
     rw [nTS] at h1
     rw [← bu (c.k+i) (by omega)];exact h1
 . apply dh c.sh0 ((c.sh1 - c.sh0)/6) (by omega)
   rw [← hm0all];exact hp0m
 . apply dh c.sh1 ((c.shTT - c.sh1)/6) (by omega) hp1m
def Zb {α:Type} (ws:Ll (α × Nat)):Prop:=∀ p ∈ ws,p.2<=3
lemma Zb.perm {α:Type} {xs ys:Ll (α × Nat)} (hp:xs.Perm ys)
   (h:Zb xs):Zb ys:=
 fun p hm=>h p (hp.symm.subset hm)
lemma Zf.inv_zero {α:Type} {inv:α->α} {meet join:α->α->α} {zero one goal:α}
   {ws:Ll (α × Nat)} (h:Zf inv meet join zero one goal 0 ws):
   ∃ tg,ws=[(goal,tg)]:=by
 generalize hs:(0:Nat)=s at h
 induction h with
 | done tg=>exact ⟨tg,rfl⟩
 | perm hp _ ih=>
   obtain ⟨tg,rfl⟩:=ih hs
   exact ⟨tg,List.perm_singleton.1 hp.symm⟩
 | uNot _ _ _ _ _ _ _ _ _=>cases hs
 | bOr _ _ _ _ _ _ _ _ _ _ _ _=>cases hs
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _=>cases hs
lemma Zf.inv_succ {α:Type} {inv:α->α} {meet join:α->α->α} {zero one goal:α}
   {s:Nat} {ws:Ll (α × Nat)} (h:Zf inv meet join zero one goal (s+1) ws):
   (∃ a ta r save,ws.Perm ((a,ta)::r)/\
     ta≠1/\ta≠2/\(ta=3->save=false)/\
     inv a≠zero/\inv a≠one/\inv a≠a/\(∀ x ∈ r,x.1≠inv a)/\
     Zf inv meet join zero one goal s ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\
     ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false)/\
     join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀ x ∈ r,x.1≠join a b)/\
     Zf inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\
     ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false)/\
     meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀ x ∈ r,x.1≠meet a b)/\
     Zf inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize hs:s+1=s' at h
 induction h with
 | done _=>cases hs
 | perm hp _ ih=>
   rcases ih hs with ⟨a,ta,r,save,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩
   . exact Or.inl ⟨a,ta,r,save,hp.symm.trans hp',rest⟩
   . exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
   . exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
 | @uNot s0 a ta r save h1 h2 h3 h4 h5 h6 h7 ad _=>
   cases hs
   exact Or.inl ⟨a,ta,r,save,lPR _,h1,h2,h3,h4,h5,h6,h7,ad⟩
 | @bOr s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 ad _=>
   cases hs
   exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,ad⟩)
 | @bAnd s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 ad _=>
   cases hs
   exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,ad⟩)
lemma q68 {α:Type} {ws:Ll α} {a:α} {r:Ll α} (hp:ws.Perm (a::r)):
   ∃ pre suf,ws=pre++a::suf/\r.Perm (pre++suf):=by
 have aV:a ∈ ws:=hp.symm.subset (by simp)
 obtain ⟨pre,suf,hws⟩:=List.append_of_mem aV
 refine ⟨pre,suf,hws,?_⟩
 rw [hws] at hp
 exact (List.perm_cons a).1 (hp.symm.trans lPM)
lemma q67 {α:Type} {ws:Ll α} {a b:α} {r:Ll α} (hp:ws.Perm (a::b::r)):
   (∃ pre mid suf,ws=pre++a::mid++b::suf/\r.Perm (pre++mid++suf)) \/
   (∃ pre mid suf,ws=pre++b::mid++a::suf/\r.Perm (pre++mid++suf)):=by
 obtain ⟨p1,s1,hws,hbr⟩:=q68 hp
 have aV:b ∈ p1++s1:=hbr.subset (by simp)
 rcases List.mem_append.1 aV with hbp | hbs
 . obtain ⟨pre,mid,du⟩:=List.append_of_mem hbp
   right
   refine ⟨pre,mid,s1,by rw [hws,du,lAA,lCA],?_⟩
   rw [du,lAA] at hbr
   have dn:(pre++b::(mid++s1)).Perm (b::(pre++(mid++s1))):=lPM
   have h1:=(List.perm_cons b).1 (hbr.trans dn)
   simpa [lAA] using h1
 . obtain ⟨mid,suf,fo⟩:=List.append_of_mem hbs
   left
   refine ⟨p1,mid,suf,by simp [hws,fo,lAA],?_⟩
   rw [fo] at hbr
   have dn:((p1++mid)++b::suf).Perm (b::((p1++mid)++suf)):=lPM
   rw [← lAA] at hbr
   exact (List.perm_cons b).1 (hbr.trans dn)
lemma z4 {α:Type} (k:Bb) (a:α) (r:Ll α) (x:α):
   x ∈ qk k a r ↔ (k=true/\x=a)\/x ∈ r:=by
 cases k <;> simp [qk]
lemma yd {n:Nat} {f:BFn n} {s:Nat} {ws:Ll (BFn n × Nat)}
   (h:Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s ws)
   (u v:Ff n->Bb) (hu:f u=false) (hv:f v=true):
   ∃ p ∈ ws,p.1 u≠p.1 v:=by
 induction h with
 | done tg=>exact ⟨(f,tg),by simp,by simp [hu,hv]⟩
 | perm hp _ ih=>
   obtain ⟨p,hm,ai⟩:=ih
   exact ⟨p,hp.subset hm,ai⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih=>
   obtain ⟨p,hm,ai⟩:=ih
   rcases List.mem_cons.1 hm with rfl | bm
   . exact ⟨(a,ta),by simp,fun e=>ai (by dsimp only at e;simp [invF,e])⟩
   . rcases (z4 _ _ _ _).1 bm with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,ai⟩
     . exact ⟨p,by simp [hm3],ai⟩
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
   obtain ⟨p,hm,ai⟩:=ih
   rcases List.mem_cons.1 hm with rfl | bm
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb=>ai (by dsimp only at hb;simp [joinF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 bm with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,ai⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,ai⟩
       . exact ⟨p,by simp [hm4],ai⟩
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih=>
   obtain ⟨p,hm,ai⟩:=ih
   rcases List.mem_cons.1 hm with rfl | bm
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb=>ai (by dsimp only at hb;simp [meetF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 bm with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,ai⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,ai⟩
       . exact ⟨p,by simp [hm4],ai⟩
lemma zk {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:Ll (BFn n × Nat)}
   {ka kb:Bb} {u v:Ff n->Bb}
   (h:∃ p ∈ (joinF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true):
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | bm
 . simp only [joinF,Bool.or_eq_false_iff,bOT] at hu hv
   rcases hv with hva | hvb
   . exact ⟨(a,ta),by simp,hu.1,hva⟩
   . exact ⟨(b,tb),by simp,hu.2,hvb⟩
 . rcases (z4 _ _ _ _).1 bm with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma za {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:Ll (BFn n × Nat)}
   {ka kb:Bb} {u v:Ff n->Bb}
   (h:∃ p ∈ (meetF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true):
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | bm
 . simp only [meetF,Bool.and_eq_false_iff,bAT] at hu hv
   rcases hu with hua | hub
   . exact ⟨(a,ta),by simp,hua,hv.1⟩
   . exact ⟨(b,tb),by simp,hub,hv.2⟩
 . rcases (z4 _ _ _ _).1 bm with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma qf {n:Nat} {f:BFn n} {s:Nat} {ws:Ll (BFn n × Nat)}
   (h:Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s ws)
   (ac:ws.length=s+1):
   ∀ u v:Ff n->Bb,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true:=by
 induction h with
 | done tg=>intro u v hu hv;exact ⟨(f,tg),by simp,hu,hv⟩
 | perm hp _ ih=>
   intro u v hu hv
   obtain ⟨p,hm,h1,h2⟩:=ih (by rw [hp.length_eq];exact ac) u v hu hv
   exact ⟨p,hp.subset hm,h1,h2⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ ad _=>
   have am:=ad.len_le
   cases save <;> simp [qk] at ac am <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb <;> simp [qk] at ac am <;> try omega
   intro u v hu hv
   exact zk (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb <;> simp [qk] at ac am <;> try omega
   intro u v hu hv
   exact za (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
lemma kk {n:Nat} {f:BFn n} {s:Nat} {ws:Ll (BFn n × Nat)}
   (h:Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s ws)
   (ac:ws.length=s+1)
   (r0 r1 r2 r3 r4 r5:Ff n->Bb)
   (h0:f r0=true) (h1:f r1=true) (h2:f r2=true)
   (h3:f r3=false) (h4:f r4=false) (h5:f r5=false):
   3<=(ws.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
 induction h with
 | done tg=>simp [h0,h1,h2,h3,h4,h5,q122]
 | perm hp _ ih=>
   rw [← (hp.map _).sum_eq]
   exact ih (by rw [hp.length_eq];exact ac)
 | @uNot s a ta r save _ _ _ _ _ _ _ ad _=>
   have am:=ad.len_le
   cases save <;> simp [qk] at ac am <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb <;> simp [qk] at ac am <;> try omega
   have fb:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,joinF] at fb ⊢
   have dw:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb <;> simp [qk] at ac am <;> try omega
   have fb:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,meetF] at fb ⊢
   have dw:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
lemma qh {n:Nat} {f:BFn n} {s:Nat} {ws:Ll (BFn n × Nat)}
   (h:Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f s ws)
   (ac:ws.length=s):
   (∀ u v:Ff n->Bb,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) \/
   (∀ r0 r1 r2 r3 r4 r5:Ff n->Bb,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
     3<=(ws.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=by
 induction h with
 | done tg=>simp at ac
 | perm hp _ ih=>
   rcases ih (by rw [hp.length_eq];exact ac) with ag | hsym
   . left;intro u v hu hv
     obtain ⟨p,hm,h1,h2⟩:=ag u v hu hv
     exact ⟨p,hp.subset hm,h1,h2⟩
   . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     rw [← (hp.map _).sum_eq]
     exact hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
 | @uNot s a ta r save _ _ _ _ _ _ _ ad _=>
   have am:=ad.len_le
   cases save
   . right
     intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have hv:=kk ad (by simp [qk] at ac ⊢;omega) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have dj:∀ l:Ll (BFn n × Nat),
         (l.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum<=
         (l.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
       intro l;induction l with
       | nil=>simp
       | cons x t iht=>
         simp only [lMC,List.sum_cons]
         have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5)
         omega
     have hs:=le_trans hv (dj _)
     simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,invF,jp] at hs ⊢
     exact hs
   . simp [qk] at ac am;omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at ac ⊢;omega) with ag | hsym
     . left;intro u v hu hv
       exact zk (ka:=false) (kb:=false) (ag u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,joinF] at h1 ⊢
       have dw:=q14 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact zk (ka:=false) (kb:=true) (qf ad (by simp [qk] at ac ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact zk (ka:=true) (kb:=false) (qf ad (by simp [qk] at ac ⊢;omega) u v hu hv)
   . simp [qk] at ac am;omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ ad ih=>
   have am:=ad.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at ac ⊢;omega) with ag | hsym
     . left;intro u v hu hv
       exact za (ka:=false) (kb:=false) (ag u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,meetF] at h1 ⊢
       have dw:=je (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact za (ka:=false) (kb:=true) (qf ad (by simp [qk] at ac ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact za (ka:=true) (kb:=false) (qf ad (by simp [qk] at ac ⊢;omega) u v hu hv)
   . simp [qk] at ac am;omega
abbrev aR (n rp:Nat) (c:Cfg):=Zd n rp c.shTT
abbrev TR {n:Nat} (f:BFn n):=Zf (invF (n:=n)) meetF joinF (fun _=>false) (fun _=>true) f
lemma qz {a b:Nat} (h:a=b):Nat.beq a b=true:=Eq.mpr Nat.beq_eq h
lemma q0 (a:Nat):Nat.beq a a=true:=Eq.mpr Nat.beq_eq rfl
lemma q2 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by
 cases hb:Nat.beq a b
 . rfl
 . exact absurd (Eq.mp Nat.beq_eq hb) h
lemma y3 {a b:Nat} (h:Nat.beq a b=false):a≠b:=
 fun e=>by subst e;rw [q0] at h;cases h
lemma zh {a b:Nat}:(Nat.beq a b=false) ↔ a≠b:=
 ⟨y3,q2⟩
lemma q4 {b e:Bb} (h:e=true):(if b=true then true else e)=true:=by
 cases b <;> simp [h]
lemma q5 {b e:Bb} (h:b=true):(if b=true then true else e)=true:=by
 rw [h];rfl
lemma v8 (a b:Nat):Nat.add a b=a+b:=rfl
def encWs {n:Nat} (rows:Ll Nat) (ws:Ll (BFn n × Nat)):Ll (Nat × Nat):=
 ws.map fun p=>(encL rows p.1,p.2)
abbrev eW {n:Nat} (rp:Nat) (c:Cfg) (ws:Ll (BFn n × Nat)):=encWs (aR n rp c) ws
abbrev eL {n:Nat} (rp:Nat) (c:Cfg) (g:BFn n):=encL (aR n rp c) g
lemma q41 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (joinF a b)=Nat.lor (eL rp c a) (eL rp c b):=q144 _ a b
lemma q40 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (meetF a b)=land (eL rp c a) (eL rp c b):=q143 _ a b
def Ze (n:Nat) (ws:Ll (BFn n × Nat)):Ll (Nat × Nat):=
 ws.map fun p=>(encTT n p.1,p.2)
lemma qy {n:Nat} (rows:Ll Nat) (p:BFn n × Nat) (ws:Ll (BFn n × Nat)):
   encWs rows (p::ws)=(encL rows p.1,p.2)::encWs rows ws:=rfl
lemma kj {n:Nat} (rows:Ll Nat) (xs ys:Ll (BFn n × Nat)):
   encWs rows (xs++ys)=encWs rows xs++encWs rows ys:=lMA
lemma q49 {n:Nat} (p:BFn n × Nat) (ws:Ll (BFn n × Nat)):
   Ze n (p::ws)=(encTT n p.1,p.2)::Ze n ws:=rfl
lemma q18 (xs ys:Ll (Nat × Nat)):qx xs ys=xs.reverse++ys:=by
 induction xs generalizing ys with
 | nil=>rfl
 | cons a t ih=>simp [qx,ih,lAA]
lemma q187 (ws:Ll (Nat × Nat)):q164 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ t ih=>simp [q164,ih,v8];omega
lemma wh (x:Nat) (ws:Ll (Nat × Nat)):
   yz x ws=false ↔ ∀ p ∈ ws,p.1≠x:=by
 induction ws with
 | nil=>simp [yz]
 | cons a t ih=>
   rcases a with ⟨w,tg⟩
   simp only [yz,lMM,forall_eq_or_imp]
   by_cases h:x=w
   . subst h;simp [q0]
   . simp [q2 h,ih,Ne.symm h]
lemma jo {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (ws:Ll (BFn n × Nat)) (g:BFn n)
   (h0:g≠fun _=>false) (h1:g≠fun _=>true) (aV:∀ p ∈ ws,p.1≠g):
   qj c.all1v (eW rp c ws) (eL rp c g)=true:=by
 have aN:=q89 (n:=n) (q106 rp c.shTT)
 have ac:(aR n rp c).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have dp:eL rp c g≠0:=fun e=>by
   rw [← q39 (n:=n) (aR n rp c)] at e;exact h0 (aN e)
 have ez:eL rp c g≠c.all1v:=fun e=>by
   rw [hc.all1v_eq,← ac,← q177 (n:=n) (aR n rp c)] at e;exact h1 (aN e)
 have aG:yz (eL rp c g) (eW rp c ws)=false:=by
   rw [wh]
   intro p hp;rcases List.mem_map.1 hp with ⟨q,hq,rfl⟩
   exact fun e=>aV q hq (aN e)
 unfold qj
 simp [q2 dp,q2 ez,aG]
lemma qc {n:Nat} (rows:Ll Nat) (a b:BFn n):
   encL rows (joinF a b)=Nat.lor (encL rows a) (encL rows b):=q144 rows a b
lemma q9 {n:Nat} (rows:Ll Nat) (a b:BFn n):
   encL rows (meetF a b)=land (encL rows a) (encL rows b):=q143 rows a b
lemma q145 {n:Nat} (rows:Ll Nat) (a:BFn n):
   encL rows (invF a)=Nat.xor (encL rows a) (2 ^ rows.length - 1):=q160 rows a
lemma qv {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:BFn n):
   eL rp c (invF a)=Nat.xor (eL rp c a) c.all1v:=by
 unfold eL;rw [q160,zl,← hc.all1v_eq]
def wi (c:Cfg) (w:Nat):Nat:=land w c.lok
def q63 (c:Cfg) (w:Nat):Nat:=land (shiftRight w c.k) c.lok
def k1 (c:Cfg) (w:Nat):Nat:=Nat.xor c.lok (q63 c w)
def wC (c:Cfg) (w:Nat):Nat:=Nat.xor (wi c w) (q63 c w)
def wU (c:Cfg) (w:Nat):Nat:=land (wC c w) (q63 c w)
def wA0 (c:Cfg) (w:Nat):Nat:=land (shiftRight w c.sh0) c.m0all
def wV0 (c:Cfg) (w:Nat):Nat:=qi c.m0 (wA0 c w)
def wV1 (c:Cfg) (w:Nat):Nat:=yg c.sh1 c.m1 c.m12 w
def yx (c:Cfg) (ws:Ll (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.lor (wC c p.1) acc) 0
def v4 (c:Cfg) (ws:Ll (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.lor (wU c p.1) acc) 0
def zf (c:Cfg) (ws:Ll (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0
def va (c:Cfg) (ws:Ll (Nat × Nat)):Nat:=ws.foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0
lemma qq (a b d:Nat):Nat.lor (Nat.lor a b) d=Nat.lor a (Nat.lor b d):=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_assoc]
lemma q7 (a b:Nat):Nat.lor a b=Nat.lor b a:=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_comm]
lemma q108 (a b:Nat):land a b=land b a:=by
 apply nEQ;intro i;simp [nLA,nTA,Bool.and_comm]
lemma q46 (a:Nat):Nat.lor 0 a=a:=by
 apply nEQ;intro i;simp [nLO,nTO]
lemma qt (a b:Nat):Nat.add a b=Nat.add b a:=nAC a b
lemma y9 (a b d:Nat):Nat.add (Nat.add a b) d=Nat.add a (Nat.add b d):=nAA a b d
lemma yp (c:Cfg) (p:Nat × Nat) (ws:Ll (Nat × Nat)):yx c (p::ws)=Nat.lor (wC c p.1) (yx c ws):=rfl
lemma vo (c:Cfg) (p:Nat × Nat) (ws:Ll (Nat × Nat)):v4 c (p::ws)=Nat.lor (wU c p.1) (v4 c ws):=rfl
lemma k0 (c:Cfg) (p:Nat × Nat) (ws:Ll (Nat × Nat)):zf c (p::ws)=Nat.add (wV0 c p.1) (zf c ws):=rfl
lemma w1 (c:Cfg) (p:Nat × Nat) (ws:Ll (Nat × Nat)):va c (p::ws)=Nat.add (wV1 c p.1) (va c ws):=rfl
lemma vc (c:Cfg) (xs ys:Ll (Nat × Nat)):yx c (xs++ys)=Nat.lor (yx c xs) (yx c ys):=by
 induction xs with | nil=>simp [yx,q46] | cons a t ih=>simp only [lCA,yx,lFC] at ih ⊢;rw [ih,qq]
lemma zu (c:Cfg) (xs ys:Ll (Nat × Nat)):v4 c (xs++ys)=Nat.lor (v4 c xs) (v4 c ys):=by
 induction xs with | nil=>simp [v4,q46] | cons a t ih=>simp only [lCA,v4,lFC] at ih ⊢;rw [ih,qq]
lemma zy (c:Cfg) (xs ys:Ll (Nat × Nat)):zf c (xs++ys)=Nat.add (zf c xs) (zf c ys):=by
 induction xs with | nil=>simp [zf,v8] | cons a t ih=>simp only [lCA,zf,lFC,v8] at ih ⊢;omega
lemma y6 (c:Cfg) (xs ys:Ll (Nat × Nat)):va c (xs++ys)=Nat.add (va c xs) (va c ys):=by
 induction xs with | nil=>simp [va,v8] | cons a t ih=>simp only [lCA,va,lFC,v8] at ih ⊢;omega
lemma yo (c:Cfg) {xs ys:Ll (Nat × Nat)} (hp:xs.Perm ys):yx c xs=yx c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [yx,lFC] at ih ⊢;rw [ih]
 | swap x y l=>simp only [yx,lFC];rw [← qq,q7 (wC c y.1),qq]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma y0 (c:Cfg) {xs ys:Ll (Nat × Nat)} (hp:xs.Perm ys):v4 c xs=v4 c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [v4,lFC] at ih ⊢;rw [ih]
 | swap x y l=>simp only [v4,lFC];rw [← qq,q7 (wU c y.1),qq]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma vu (c:Cfg) {xs ys:Ll (Nat × Nat)} (hp:xs.Perm ys):zf c xs=zf c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [zf,lFC] at ih ⊢;rw [ih]
 | swap _ _ _=>simp only [zf,lFC,v8];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma kz (c:Cfg) {xs ys:Ll (Nat × Nat)} (hp:xs.Perm ys):va c xs=va c ys:=by
 induction hp with
 | nil=>rfl | cons _ _ ih=>simp only [va,lFC] at ih ⊢;rw [ih]
 | swap _ _ _=>simp only [va,lFC,v8];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma q149 (c:Cfg) (ws:Ll (Nat × Nat)) (i:Nat):
   (yx c ws).testBit i=ws.any (fun p=>(wC c p.1).testBit i):=by
 induction ws with
 | nil=>simp [yx]
 | cons _ _ ih=>simp only [yx,lFC,nLO,nTO,List.any_cons] at ih ⊢;rw [ih]
lemma q148 (c:Cfg) (ws:Ll (Nat × Nat)) (i:Nat):
   (v4 c ws).testBit i=ws.any (fun p=>(wU c p.1).testBit i):=by
 induction ws with
 | nil=>simp [v4]
 | cons _ _ ih=>simp only [v4,lFC,nLO,nTO,List.any_cons] at ih ⊢;rw [ih]
lemma zw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wi c w).testBit i=if i < c.k then w.testBit i else false:=by
 unfold wi;rw [nLA,nTA,hc.lok_eq,nTB]
 by_cases hi:i < c.k <;> simp [hi]
lemma vl {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (q63 c w).testBit i=if i < c.k then w.testBit (c.k+i) else false:=by
 unfold q63;rw [nLA,nTA,hc.lok_eq,nTB]
 change ((w >>> c.k).testBit i&&decide (i < c.k))=_
 rw [nTS];by_cases hi:i < c.k <;> simp [hi]
lemma q13 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (k1 c w).testBit i=if i < c.k then !(w.testBit (c.k+i)) else false:=by
 unfold k1;rw [nXO,nTX,hc.lok_eq,nTB,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wC c w).testBit i=if i < c.k then (w.testBit i ^^ w.testBit (c.k+i)) else false:=by
 unfold wC;rw [nXO,nTX,zw hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vd {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wU c w).testBit i=if i < c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw [nLA,nTA,vp hc,vl hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases w.testBit i <;> cases w.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q197 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wC c (Nat.xor a c.all1v)=wC c a:=by
 have h2n:=n2P n
 have dg:2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vp hc,vp hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q168 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wU c (Nat.xor a c.all1v)=land (wC c a) (wi c a):=by
 have h2n:=n2P n
 have dg:2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vd hc,nLA,nTA,vp hc,zw hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q78 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   Nat.lor (wU c (Nat.xor a c.all1v)) (wU c a)=wC c a:=by
 rw [q168 hc];apply nEQ;intro i
 rw [nLO,nLA,nTO,nTA,vp hc,zw hc,vd hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q169 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat):
   wC c (Nat.lor a b)=Nat.xor (Nat.lor (wi c a) (wi c b)) (Nat.lor (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLO,nLO,nLO,
     nTX,nTO,nTO,nTO,nTO,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q121 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat):
   wC c (land a b)=Nat.xor (land (wi c a) (wi c b)) (land (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLA,nLA,nLA,
     nTX,nTA,nTA,nTA,nTA,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q170 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wA0 c (Nat.xor a c.all1v)=Nat.xor (wA0 c a) c.m0all:=by
 have h2n:=n2P n
 have bX:c.sh0+6*((c.sh1 - c.sh0)/6)<=c.shTT+2 ^ n:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nXO,nTA,nTX,hc.m0all_eq,nTB]
 change (((a^^^c.all1v) >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0)/6)))=
   (((a >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0)/6))) ^^ decide (i < 6*((c.sh1 - c.sh0)/6)))
 rw [nTS,nTS,nTX,hc.all1v_eq,nTB]
 by_cases hi:i < 6*((c.sh1 - c.sh0)/6)
 . simp [hi,show c.sh0+i < c.shTT+2 ^ n by omega]
 . simp [hi]
lemma q198 (c:Cfg) (a b:Nat):wA0 c (Nat.lor a b)=Nat.lor (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nLO,nTA,nTO]
 change (((a|||b) >>> c.sh0).testBit i&&c.m0all.testBit i)=
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)||((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTO]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q171 (c:Cfg) (a b:Nat):wA0 c (land a b)=land (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nTA]
 change (((a&&&b) >>> c.sh0).testBit i&&c.m0all.testBit i)=
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)&&((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTA]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q200 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wV1 c (Nat.xor a c.all1v)=wV1 c a:=by
 have h2n:=n2P n
 have bX:c.sh1+6*((c.shTT - c.sh1)/6)<=c.shTT+2 ^ n:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 apply wg;intro i;unfold wV1
 rw [hc.m1_eq,hc.m12_eq,kh,kh]
 by_cases hi:i < (c.shTT - c.sh1)/6
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show c.sh1+6*i < c.shTT+2 ^ n by omega,show c.sh1+6*i+1 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+2 < c.shTT+2 ^ n by omega,show c.sh1+6*i+3 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+4 < c.shTT+2 ^ n by omega,show c.sh1+6*i+5 < c.shTT+2 ^ n by omega,
     decide_true,bBT,jp]
 . simp [hi]
lemma y4 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (wU c (Nat.lor a b))=c.lok):
   land (Nat.xor c.lok rU) (wi c a)=0/\land (Nat.xor c.lok rU) (wi c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z=>z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,zw hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma q10 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (Nat.lor (wU c a) (wU c (Nat.lor a b)))=c.lok):
   land (Nat.xor c.lok rU) (wi c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,zw hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma vw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (wU c (land a b))=c.lok):
   land (Nat.xor c.lok rU) (k1 c a)=0/\land (Nat.xor c.lok rU) (k1 c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z=>z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,q13 hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma jb {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (Nat.lor (wU c a) (wU c (land a b)))=c.lok):
   land (Nat.xor c.lok rU) (k1 c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,q13 hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma wk {m x y:Nat} (hx:land m x=0) (hy:land m y=0):
   land m (Nat.lor x y)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=>z.testBit i) hx
 have h2:=congrArg (fun z=>z.testBit i) hy
 simp only [nLA,nLO,nTA,nTO,nZT] at h1 h2 ⊢
 revert h1 h2;cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide
lemma zz {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ll (BFn n × Nat)}
   (ag:∀ u v:Ff n->Bb,f u=false->f v=true->∃ p ∈ ws,p.1 u≠p.1 v):
   yx c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have ac:=zl n rp c.shTT
 have dg:2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q149,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,ai⟩:=ag _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vp hc,if_pos hi,qm _ _ (by rw [ac];omega),
       qm _ _ (by rw [ac];omega)]
   cases h1:p.1 (q1 n ((aR n rp c).getD i 0)) <;>
     cases h2:p.1 (q1 n ((aR n rp c).getD (c.k+i) 0)) <;> simp_all
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,ay⟩:=List.any_eq_true.1 h
   rw [vp hc,if_neg hi] at ay;cases ay
lemma q6 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ll (BFn n × Nat)}
   (ag:∀ u v:Ff n->Bb,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true):
   v4 c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have ac:=zl n rp c.shTT
 have dg:2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q148,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hpu,hpv⟩:=ag _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vd hc,if_pos hi,qm _ _ (by rw [ac];omega),
       qm _ _ (by rw [ac];omega),hpu,hpv];rfl
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,ay⟩:=List.any_eq_true.1 h
   rw [vd hc,if_neg hi] at ay;cases ay
lemma q112 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat):
   z6 (wV0 c (eL rp c g)) i=
     if i < (c.sh1 - c.sh0)/6 then
       let rows:=aR n rp c
       v6 (g (q1 n (rows.getD (c.sh0+6*i) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have ac:=zl n rp c.shTT
 have bX:c.sh0+6*((c.sh1 - c.sh0)/6)<=c.shTT:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 unfold wV0;rw [hc.m0_eq,yy]
 by_cases hi:i < (c.sh1 - c.sh0)/6
 . simp only [hi,↓reduceIte]
   have ay:∀ off < 6,(wA0 c (eL rp c g)).testBit (6*i+off)=
       g (q1 n ((aR n rp c).getD (c.sh0+6*i+off) 0)):=by
     intro off hoff;unfold wA0
     rw [nLA,nTA,hc.m0all_eq,nTB]
     simp only [show 6*i+off < 6*((c.sh1 - c.sh0)/6) by omega,decide_true,bATR]
     change ((eL rp c g) >>> c.sh0).testBit (6*i+off)=_
     rw [nTS,← nAA,qm _ _ (by rw [ac];omega)]
   rw [show 6*i=6*i+0 by omega,ay 0 (by decide),ay 1 (by decide),ay 2 (by decide),
       ay 3 (by decide),ay 4 (by decide),ay 5 (by decide)]
   simp only [nAZ]
 . simp [hi]
lemma q111 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat):
   z6 (wV1 c (eL rp c g)) i=
     if i < (c.shTT - c.sh1)/6 then
       let rows:=aR n rp c
       zq (g (q1 n (rows.getD (c.sh1+6*i) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have ac:=zl n rp c.shTT
 have bX:c.sh1+6*((c.shTT - c.sh1)/6)<=c.shTT:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh]
 by_cases hi:i < (c.shTT - c.sh1)/6
 . simp only [hi,↓reduceIte]
   rw [qm _ _ (by rw [ac];omega),qm _ _ (by rw [ac];omega),
       qm _ _ (by rw [ac];omega),qm _ _ (by rw [ac];omega),
       qm _ _ (by rw [ac];omega),qm _ _ (by rw [ac];omega)]
 . simp [hi]
lemma zi {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {g:BFn n} {tg:Nat} {r:Ll (BFn n × Nat)}
   (hs:s<=10)
   (aU:TR f s ((g,tg)::r))
   (ac:((g,tg)::r).length=s+1):
   qb c (zf c (eW rp c r)) (wV0 c (eL rp c g))=true:=by
 set rows:=aR n rp c
 set m:=(c.sh1 - c.sh0)/6
 have gc:Nat.add (zf c (encWs rows r)) (wV0 c (encL rows g))=zf c (encWs rows ((g,tg)::r)):=by
   simp only [encWs,lMC,zf,lFC,v8];omega
 unfold qb;rw [gc,hc.a29_0_eq,hc.b5_0_eq]
 have cZ:∀ (p:Nat × Nat) (i:Nat),z6 (wV0 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV0;rw [hc.m0_eq,yy];split;exact yr _ _ _ _ _ _;omega
 have fh:=fun i=>q47 (fun p:Nat × Nat=>wV0 c p.1) m cZ (encWs rows ((g,tg)::r)) (by rw [encWs,lLM,ac];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=fh i
   change z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0) i<=_
   have di:(encWs rows ((g,tg)::r)).length=s+1:=by rw [encWs,lLM,ac]
   rw [h1];rw [di] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=fh i
   change 3<=z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc=>Nat.add (wV0 c p.1) acc) 0) i
   rw [h1]
   have ev:((encWs rows ((g,tg)::r)).map fun p=>z6 (wV0 c p.1) i)=
       ((g,tg)::r).map fun p=>
         v6 (p.1 (q1 n (rows.getD (c.sh0+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply map_congr_left
     intro p _;dsimp only [Function.comp];rw [q112 hc p.1 i,if_pos hi]
   rw [ev]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p0_ok i hi
   exact kk aU ac _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
lemma vt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ll (BFn n × Nat)} (ac:ws.length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Ff n->Bb,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
     3<=(ws.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (va c (eW rp c ws))=true:=by
 set rows:=aR n rp c
 set m:=(c.shTT - c.sh1)/6
 unfold z3;rw [hc.a29_1_eq,hc.b5_1_eq]
 have cZ:∀ (p:Nat × Nat) (i:Nat),z6 (wV1 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh];split;exact q52 _ _ _ _ _ _;omega
 have fh:=fun i=>q47 (fun p:Nat × Nat=>wV1 c p.1) m cZ (encWs rows ws) (by rw [encWs,lLM];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=fh i
   change z6 ((encWs rows ws).foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0) i<=_
   have di:(encWs rows ws).length=ws.length:=lLM _
   rw [h1];rw [di] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=fh i
   change 3<=z6 ((encWs rows ws).foldr (fun p acc=>Nat.add (wV1 c p.1) acc) 0) i
   rw [h1]
   have ev:((encWs rows ws).map fun p=>z6 (wV1 c p.1) i)=
       ws.map fun p=>
         zq (p.1 (q1 n (rows.getD (c.sh1+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply map_congr_left
     intro p _;dsimp only [Function.comp];rw [q111 hc p.1 i,if_pos hi]
   rw [ev]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p1_ok i hi
   exact hsym _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
abbrev PN (c:Cfg) (w tg:Nat) (l2:Ll (Nat × Nat)) (pl2:PList):PList:=
 PList.cons w tg (wi c w) (q63 c w) (k1 c w) (wC c w) (wU c w) (wA0 c w) (wV0 c w) (wV1 c w)
   (yx c l2) (v4 c l2) (zf c l2) (va c l2) pl2
inductive Za (c:Cfg):PList->Ll (Nat × Nat)->Prop where
 | nil:Za c PList.nil []
 | cons (w tg:Nat) (tl:PList) (rest:Ll (Nat × Nat)):
     Za c tl rest->
     Za c
       (PN c w tg rest tl)
       ((w,tg)::rest)
lemma q82 (c:Cfg) (ws:Ll (Nat × Nat)):
   ∃ pl,kt c ws=(yx c ws,v4 c ws,zf c ws,va c ws,pl)/\Za c pl ws:=by
 induction ws with
 | nil=>exact ⟨PList.nil,rfl,Za.nil⟩
 | cons p rest ih=>
   rcases p with ⟨w,tg⟩;obtain ⟨tl,htl,hsp⟩:=ih
   refine ⟨_,?_,Za.cons w tg tl rest hsp⟩;simp only [kt,htl];rfl
lemma Za.Zc {c:Cfg} {pl:PList} {ws:Ll (Nat × Nat)} (h:Za c pl ws):
   Zc pl=ws:=by
 induction h with | nil=>rfl | cons _ _ _ _ _ ih=>exact congrArg _ ih
lemma q84 (c:Cfg) (ws:Ll (Nat × Nat)) (a ta alo nahi a0 v0a:Nat)
   (pre mid:Ll (Nat × Nat)) (pmU pmV0:Nat) (pl:PList):
   we c ws a ta alo nahi a0 v0a pmU pmV0 pl=
     vx c ws (fun _=>true) a ta alo nahi a0 v0a pre pmU pmV0 mid pl:=by
 induction pl generalizing pmU pmV0 mid with
 | nil=>rfl
 | cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post ih=>
   simp only [we,vx]
   have fV:
     (if (ta.beq 2||tb.beq 2)=true then false
      else
        let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
        let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
        if okOrA=true then
          let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
          okOrB&&qj c.all1v ws w||!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w||
            !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okOrB&&!tb.beq 1)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)
        else false)=
     (if (ta.beq 2||tb.beq 2)=true then false
      else
        let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
        let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
        if okOrA=true then
          let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
          if (okOrB&&qj c.all1v ws w&&true)=true then true
          else if (!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
          else !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
        else if (okOrB&&!tb.beq 1)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)&&true
        else false):=by
     split
     . rfl
     . dsimp only;split
       . cases ((c.lok.xor (pmU.lor postU)).land blo).beq 0 <;> cases qj c.all1v ws (a.lor b) <;>
         cases ta.beq 1 <;> cases tb.beq 1 <;>
         cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.lor b0)) <;>
         cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0)) <;> rfl
       . split <;> simp
   have ej:
     (if (ta.beq 1||tb.beq 1)=true then false
      else
        let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
        let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
        if okAndA=true then
          let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
          okAndB&&qj c.all1v ws w||ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w||
            tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okAndB&&tb.beq 0)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)
        else false)=
     (if (ta.beq 1||tb.beq 1)=true then false
      else
        let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
        let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
        if okAndA=true then
          let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
          if (okAndB&&qj c.all1v ws w&&true)=true then true
          else if (ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
          else tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
        else if (okAndB&&tb.beq 0)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)&&true
        else false):=by
     split
     . rfl
     . dsimp only;split
       . cases ((c.lok.xor (pmU.lor postU)).land nbhi).beq 0 <;> cases qj c.all1v ws (a.land b) <;>
         cases ta.beq 0 <;> cases tb.beq 0 <;>
         cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.land b0)) <;>
         cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0)) <;> rfl
       . split <;> simp
   rw [fV,ej,ih ((b,tb)::mid) (Nat.lor pmU ub) (Nat.add pmV0 v0b)]
lemma q140 (c:Cfg) (ws:Ll (Nat × Nat)) (preU preV0:Nat) (pre:Ll (Nat × Nat)) (pl:PList):
   q26 c ws preU preV0 pl=js c ws (fun _=>true) preU preV0 pre pl:=by
 induction pl generalizing preU preV0 pre with
 | nil=>rfl
 | cons a ta alo ahi nahi ca ua a0 v0a v1a postC postU postV0 postV1 suf ih=>
   simp only [q26,js,q84 c ws a ta alo nahi a0 v0a pre [] preU preV0 suf]
   split;rfl;exact ih _ _ _
lemma wu (c:Cfg) (s:Nat) (ws:Ll (Nat × Nat)):
   Zi c s ws=Zp c s ws (fun _=>true):=by
 unfold Zi Zp
 split
 . rfl
 . cases kt c ws with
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
       | succ d2=>cases d2 <;> rfl
lemma y8 {α:Type} (x:α) (a b:Ll α):(x::a++b).Perm (a++x::b):=
 List.perm_middle.symm
lemma v7 {α:Type} (p:Ll α) (x:α) (a b:Ll α):
   (p++x::a++b).Perm (p++a++x::b):=by
 simpa [lAA] using (lPM (a:=x) (l₁:=a) (l₂:=b)).symm.append_left p
lemma q130 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 l2 pre:Ll (Nat × Nat)) (a ta preU preV0:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (ae:∀ pl2,Za c pl2 l2->
     w7 c ws onSurv (v4 c (pre++l1)) (zf c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w7 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil=>
   cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using ae tl htl
 | cons x t ih=>
   cases hsp with
   | cons w tg tl _ htl=>
     unfold w7;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,y0 c hp,vu c hp]
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q128 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 l2 pre:Ll (Nat × Nat)) (a ta preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (ae:∀ pl2,Za c pl2 l2->
     w6 c ws onSurv (yx c (pre++l1)) (v4 c (pre++l1)) (zf c (pre++l1)) (va c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w6 c ws onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil=>
   cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV0,hV1];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q126 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 l2 pre:Ll (Nat × Nat)) (a ta preC:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::l2)) (hC:preC=yx c pre)
   (ae:∀ pl2,Za c pl2 l2->
     w5 c ws onSurv (yx c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w5 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC];simpa using ae tl htl
 | cons x t ih=>
   cases hsp with
   | cons w tg tl _ htl=>
     unfold w5;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,yo c hp]
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q132 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta:Nat) (pre m1 m2 mid:Ll (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:Za c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (ae:∀ pl2,Za c pl2 m2->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q97 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 mid l2 pre:Ll (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (ae:∀ pl2,Za c pl2 l2->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q98 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil=>
   cases hsp with
   | cons _ _ tl _ htl=>
     unfold q98;apply q5
     apply q132 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using ae pl2 hpl2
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q105 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta:Nat) (pre m1 m2 mid:Ll (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:Za c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (ae:∀ pl2,Za c pl2 m2->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hU,hV0];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q65 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 mid l2 pre:Ll (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (ae:∀ pl2,Za c pl2 l2->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   js c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil=>
   cases hsp with
   | cons _ _ tl _ htl=>
     unfold js;apply q5
     apply q105 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using ae pl2 hpl2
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q131 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta:Nat) (pre m1 m2 mid:Ll (Nat × Nat)) (b tb pmC pmU pmV0 pmV1:Nat) (pl:PList)
   (hsp:Za c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid))
   (hV0:pmV0=zf c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (ae:∀ pl2,Za c pl2 m2->
     kd c ws ah onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   kd c ws ah onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmC pmU pmV0 pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV0 pmV1 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV0,hV1];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q95 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 mid l2 pre:Ll (Nat × Nat)) (a ta b tb preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (ae:∀ pl2,Za c pl2 l2->
     kd c ws ah onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q96 c ws ah onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil=>
   cases hsp with
   | cons _ _ tl _ htl=>
     unfold q96;apply q5
     apply q131 c ws ah onSurv a ta pre mid l2 [] b tb preC preU preV0 preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV0]) (by simp [hV1])
     intro pl2 hpl2;simpa using ae pl2 hpl2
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q129 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (totV0:Nat) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta:Nat) (pre m1 m2 mid:Ll (Nat × Nat)) (b tb pmC pmU pmV1:Nat) (pl:PList)
   (hsp:Za c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (ae:∀ pl2,Za c pl2 m2->
     kc c ws ah totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   kc c ws ah totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre pmC pmU pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV1 pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC,hU,hV1];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q93 (c:Cfg) (ws:Ll (Nat × Nat)) (ah:Bb) (totV0:Nat) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 mid l2 pre:Ll (Nat × Nat)) (a ta b tb preC preU preV1:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV1:preV1=va c pre)
   (ae:∀ pl2,Za c pl2 l2->
     kc c ws ah totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q94 c ws ah totV0 onSurv preC preU preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV1 pl with
 | nil=>
   cases hsp with
   | cons _ _ tl _ htl=>
     unfold q94;apply q5
     apply q129 c ws ah totV0 onSurv a ta pre mid l2 [] b tb preC preU preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV1])
     intro pl2 hpl2;simpa using ae pl2 hpl2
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q127 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (a ta:Nat) (pre m1 m2 mid:Ll (Nat × Nat)) (b tb pmC:Nat) (pl:PList)
   (hsp:Za c pl (m1++(b,tb)::m2)) (hC:pmC=yx c (pre++mid))
   (ae:∀ pl2,Za c pl2 m2->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre
       (yx c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre pmC mid pl=true:=by
 induction m1 generalizing mid pmC pl with
 | nil=>cases hsp with | cons _ _ tl _ htl=>rw [hC];simpa using ae tl htl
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
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q91 (c:Cfg) (ws:Ll (Nat × Nat)) (onSurv:Ll (Nat × Nat)->Bb)
   (l1 mid l2 pre:Ll (Nat × Nat)) (a ta b tb preC:Nat) (pl:PList)
   (hsp:Za c pl (l1++(a,ta)::mid++(b,tb)::l2)) (hC:preC=yx c pre)
   (ae:∀ pl2,Za c pl2 l2->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q92 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil=>
   cases hsp with
   | cons _ _ tl _ htl=>
     unfold q92;apply q5
     apply q127 c ws onSurv a ta pre mid l2 [] b tb preC tl htl (by simp [hC])
     intro pl2 hpl2;simpa using ae pl2 hpl2
 | cons x t ih=>
   cases hsp with
   | cons w tg tl _ htl=>
     unfold q92;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp]
     simpa [lRC,lAA] using ae pl2 hpl2
lemma q81 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ll (BFn n × Nat)}
   (aU:TR f 1 ws):
   j6 c (eW rp c ws)=true:=by
 set rows:=aR n rp c
 have bV:=zl n rp c.shTT
 rcases aU.inv_succ with
   ⟨a,ta,r,save,aH,_,_,_,_,_,_,_,ad⟩ |
   ⟨a,ta,b,tb,r,ka,kb,aH,_,_,_,_,_,_,_,_,_,ad⟩ |
   ⟨a,ta,b,tb,r,ka,kb,aH,_,_,_,_,_,_,_,_,_,ad⟩
 . obtain ⟨tg,aF⟩:=ad.inv_zero
   cases save <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at aF
   . obtain ⟨⟨bn,_⟩,rfl⟩:=aF
     rw [List.perm_singleton.1 aH];simp only [encWs,lMC,List.map_nil,j6,Nat.beq_eq]
     rw [← qv hc,bn,hc.goalv_eq]
   . cases aF.2
 . obtain ⟨tg,aF⟩:=ad.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at aF
   . obtain ⟨⟨hj,_⟩,rfl⟩:=aF
     rcases List.perm_pair.1 aH with rfl | rfl <;>
       simp only [encWs,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
     . left;rw [← qc,hj,hc.goalv_eq]
     . left;rw [q7,← qc,hj,hc.goalv_eq]
   all_goals cases aF.2
 . obtain ⟨tg,aF⟩:=ad.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at aF
   . obtain ⟨⟨hm,_⟩,rfl⟩:=aF
     rcases List.perm_pair.1 aH with rfl | rfl <;>
       simp only [encWs,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
     . right;rw [← q9,hm,hc.goalv_eq]
     . right;rw [q108,← q9,hm,hc.goalv_eq]
   all_goals cases aF.2
lemma jc {α:Type} {a w:α} {ta:Nat} {r:Ll (α × Nat)} {save:Bb}
   (h:Zb ((a,ta)::r)):Zb ((w,if ta=3 then 2 else 0)::qk save (a,0) r):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | cv
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 cv with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . exact h p (mem_cons_of_mem _ hp3)
lemma k5 {α:Type} {a b w:α} {ta tb:Nat} {r:Ll (α × Nat)} {ka kb:Bb}
   (h:Zb ((a,ta)::(b,tb)::r)):
   Zb ((w,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | cv
 . dsimp only;omega
 . rcases (z4 _ _ _ _).1 cv with ⟨_,rfl⟩ | hp3
   . dsimp only;split <;> omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;split <;> omega
     . exact h p (mem_cons_of_mem _ (mem_cons_of_mem _ hp4))
lemma yw {α:Type} {a b w:α} {ta tb:Nat} {r:Ll (α × Nat)} {ka kb:Bb}
   (h:Zb ((a,ta)::(b,tb)::r)):
   Zb ((w,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | cv
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 cv with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;omega
     . exact h p (mem_cons_of_mem _ (mem_cons_of_mem _ hp4))
lemma kv {n:Nat} (a b:BFn n):joinF a b=joinF b a:=by funext x;simp [joinF,Bool.or_comm]
lemma ku {n:Nat} (a b:BFn n):meetF a b=meetF b a:=by funext x;simp [meetF,Bool.and_comm]
lemma q137 {α:Type} (ka kb:Bb) (a b:α) (r:Ll α):
   (qk ka a (qk kb b r)).Perm (qk kb b (qk ka a r)):=by
 cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte]
 . exact lPR _
 . exact lPR _
 . exact lPR _
 . exact List.Perm.swap _ _ _
lemma ql {α:Type} (l1 mid l2:Ll α) (a b:α):
   (l1++a::mid++b::l2).Perm (a::b::(l1++mid++l2)):=by
 have h1:(l1++a::(mid++b::l2)).Perm (a::(l1++mid++b::l2)):=by
   simpa [lAA] using (lPM (a:=a) (l₁:=l1) (l₂:=mid++b::l2))
 have h2:(l1++mid++b::l2).Perm (b::(l1++mid++l2)):=
   lPM (a:=b) (l₁:=l1++mid) (l₂:=l2)
 simpa [lAA] using h1.trans (lPC a h2)
lemma q135 (a b d:Nat):Nat.lor (Nat.lor d b) a=Nat.lor a (Nat.lor b d):=by
 rw [q7 _ a,q7 d b]
lemma jq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (h:TR f s ((joinF a b,t)::r)):
   Nat.lor (yx c (eW rp c r))
     (Nat.xor (Nat.lor (wi c (eL rp c a)) (wi c (eL rp c b)))
              (Nat.lor (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,qc,q169 hc] at h0
 rw [q7];exact h0
lemma wq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (h:TR f s ((meetF a b,t)::r)):
   Nat.lor (yx c (eW rp c r))
     (Nat.xor (land (wi c (eL rp c a)) (wi c (eL rp c b)))
              (land (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,q9,q121 hc] at h0
 rw [q7];exact h0
lemma zx {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {w x:BFn n} {tw tx:Nat} {r:Ll (BFn n × Nat)}
   (h:TR f s ((w,tw)::(x,tx)::r)):
   Nat.lor (Nat.lor (yx c (eW rp c r)) (wC c (eL rp c x)))
     (wC c (eL rp c w))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp] at h0
 rw [q135];exact h0
lemma zp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:Ll (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true):
   land (Nat.xor c.lok (v4 c (eW rp c r))) (wi c (eL rp c a))=0:=by
 apply q10 hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma zn {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:Ll (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true):
   land (Nat.xor c.lok (v4 c (eW rp c r))) (k1 c (eL rp c a))=0:=by
 apply jb hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma yj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w x:BFn n} {tw tx:Nat} {r:Ll (BFn n × Nat)} (ac:((w,tw)::(x,tx)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Ff n->Bb,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
     3<=(((w,tw)::(x,tx)::r).map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h1:=vt hc ac hsym
 simp only [qy,w1] at h1
 have aF:Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (wV1 c (eL rp c w))=
     Nat.add (wV1 c (eL rp c w))
       (Nat.add (wV1 c (eL rp c x)) (va c (eW rp c r))):=by
   simp only [v8];omega
 rw [show yg c.sh1 c.m1 c.m12 (eL rp c w)=wV1 c (eL rp c w) from rfl,aF]
 exact h1
lemma k2 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t)::r,p.1 u=false/\p.1 v=true):
   Nat.lor (v4 c (eW rp c r)) (wU c (Nat.lor (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0;rw [q7];exact h0
lemma yt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t)::r,p.1 u=false/\p.1 v=true):
   Nat.lor (v4 c (eW rp c r)) (wU c (land (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0;rw [q7];exact h0
lemma kr {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((joinF a b,t)::r))
   (ac:((joinF a b,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs aU ac
 unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma k8 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((meetF a b,t)::r))
   (ac:((meetF a b,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs aU ac
 unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma vq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((joinF a b,t)::(x,tx)::r))
   (ac:((joinF a b,t)::(x,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs aU ac
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma vf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((meetF a b,t)::(x,tx)::r))
   (ac:((meetF a b,t)::(x,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs aU ac
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma q16 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((invF a,t)::r))
   (ac:((invF a,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs aU ac
 unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma q15 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t tx:Nat} {r:Ll (BFn n × Nat)}
   (aU:TR f s ((invF a,t)::(a,tx)::r))
   (ac:((invF a,t)::(a,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c a)))
     (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs aU ac
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma jf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w:BFn n} {t:Nat} {r:Ll (BFn n × Nat)} (ac:((w,t)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Ff n->Bb,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
     3<=(((w,t)::r).map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (Nat.add (va c (eW rp c r)) (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h0:=vt hc ac hsym
 simp only [qy,w1] at h0;rw [qt] at h0;exact h0
lemma q17 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:Ll (BFn n × Nat)}
   (htags:Zb ws_b)
   (aU:TR f (s+1) ws_b)
   (onSurv:Ll (Nat × Nat)->Bb)
   (ba:∀ zs_b,Zb zs_b->
     TR f s zs_b->
     onSurv (eW rp c zs_b)=true):
   Zp c s (eW rp c ws_b) onSurv=true:=by
 cases s with
 | zero=>unfold Zp;simp only [q0,↓reduceIte];exact q81 hc aU
 | succ s' =>
   have fp:Nat.beq (s'+1) 0=false:=q2 (Nat.succ_ne_zero s')
   unfold Zp;simp only [fp,bFT,↓reduceIte]
   obtain ⟨pl,hprep,hsp⟩:=q82 c (eW rp c ws_b)
   rw [hprep];dsimp only;rw [q187,show (eW rp c ws_b).length=ws_b.length from lLM _]
   have eI:ws_b.length<=s'+3:=aU.len_le
   have bA:∀ {a ta r save},ws_b.Perm ((a,ta)::r)->
       ta≠1->ta≠2->(ta=3->save=false)->
       invF a≠(fun _=>false)->invF a≠(fun _=>true)->invF a≠a->(∀ x ∈ r,x.1≠invF a)->
       TR f (s'+1) ((invF a,if ta=3 then 2 else 0)::qk save (a,0) r)->
       ∃ l1 l2,ws_b=l1++(a,ta)::l2/\(save=true->ta=0)/\
         qj c.all1v (eW rp c ws_b) (eL rp c (invF a))=true/\
         Zb ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2))/\
         TR f (s'+1)
           ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=by
     intro a ta r save hp h1 h2 h3 h0 h1' hna aJ ad
     have aq:=jo hc ws_b (invF a) h0 h1' fun p hpm=>by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm;exact aJ p hpm2
     have bh:=htags.perm hp
     have gd:ta<=3:=bh (a,ta) (by simp)
     have bJ:save=true->ta=0:=fun hst=>by
       have gK:ta≠3:=fun e=>by rw [h3 e] at hst;cases hst
       omega
     obtain ⟨l1,l2,hws,hrp⟩:=q68 hp
     have cJ:((invF a,if ta=3 then 2 else 0)::qk save (a,0) r).Perm
         ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=
       lPC _ (by cases save <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _)
     exact ⟨l1,l2,hws,bJ,aq,(jc bh).perm cJ,Zf.perm cJ ad⟩
   have aQ:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r)->
       ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false)->
       joinF a b≠(fun _=>false)->joinF a b≠(fun _=>true)->joinF a b≠a->joinF a b≠b->(∀ x ∈ r,x.1≠joinF a b)->
       TR f (s'+1)
         ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2/\
         ta'≠2/\tb'≠2/\(ta'=1->ka'=false)/\(tb'=1->kb'=false)/\
         qj c.all1v (eW rp c ws_b) (eL rp c (joinF a' b'))=true/\
         Zb ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2)))/\
         TR f (s'+1)
           ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp bz ay hka hkb h0 h1 hna hnb aJ ad
     have aq:=jo hc ws_b (joinF a b) h0 h1 fun p hpm=>by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact aJ p hpm3
     have bh:=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have cJ:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) (l1++mid++l2))):=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,bz,ay,hka,hkb,aq,(k5 bh).perm cJ,Zf.perm cJ ad⟩
     . have cJ:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF b a,0)::qk kb (b,if tb=3 then 1 else 0) (qk ka (a,if ta=3 then 1 else 0) (l1++mid++l2))):=by
         rw [kv b a];apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [kv a b] at aq
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,ay,bz,hkb,hka,aq,(k5 bh).perm cJ,Zf.perm cJ ad⟩
   have aD:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r)->
       ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false)->
       meetF a b≠(fun _=>false)->meetF a b≠(fun _=>true)->meetF a b≠a->meetF a b≠b->(∀ x ∈ r,x.1≠meetF a b)->
       TR f (s'+1)
         ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2/\
         ta'≠1/\tb'≠1/\(ta'≠0->ka'=false)/\(tb'≠0->kb'=false)/\
         qj c.all1v (eW rp c ws_b) (eL rp c (meetF a' b'))=true/\
         Zb ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2)))/\
         TR f (s'+1)
           ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp bz ay hka hkb h0 h1 hna hnb aJ ad
     have aq:=jo hc ws_b (meetF a b) h0 h1 fun p hpm=>by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact aJ p hpm3
     have bh:=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have cJ:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) (l1++mid++l2))):=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,bz,ay,hka,hkb,aq,(yw bh).perm cJ,Zf.perm cJ ad⟩
     . have cJ:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF b a,if tb=3\/ta=3 then 1 else 0)::qk kb (b,0) (qk ka (a,0) (l1++mid++l2))):=by
         have cW:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=by
           by_cases h1:ta=3 <;> by_cases h2:tb=3 <;> simp [h1,h2]
         rw [ku b a,cW]
         apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [ku a b] at aq
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,ay,bz,hkb,hka,aq,(yw bh).perm cJ,Zf.perm cJ ad⟩
   have an:∀ (l1 mid l2:Ll (BFn n × Nat)),
       Nat.lor (yx c ([]++eW rp c l1++eW rp c mid)) (yx c (eW rp c l2))=yx c (eW rp c (l1++mid++l2))/\
       Nat.lor (v4 c ([]++eW rp c l1++eW rp c mid)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++mid++l2))/\
       Nat.add (zf c ([]++eW rp c l1++eW rp c mid)) (zf c (eW rp c l2))=zf c (eW rp c (l1++mid++l2))/\
       Nat.add (va c ([]++eW rp c l1++eW rp c mid)) (va c (eW rp c l2))=va c (eW rp c (l1++mid++l2))/\
       qx ((eW rp c l1).reverse++[]) (qx (eW rp c mid).reverse (eW rp c l2))=eW rp c (l1++mid++l2):=by
     intro l1 mid l2
     refine ⟨?_,?_,?_,?_,?_⟩
     . rw [← vc];simp [encWs,lAA]
     . rw [← zu];simp [encWs,lAA]
     . rw [← zy];simp [encWs,lAA]
     . rw [← y6];simp [encWs,lAA]
     . simp [q18,encWs,lAA]
   generalize eD:Nat.sub (Nat.add (s'+1) 2) ws_b.length=slack
   cases slack with
   | zero=>
     have ac:ws_b.length=s'+3:=by simp at eD;omega
     have gf:v4 c (eW rp c ws_b)=c.lok:=q6 hc (qf aU ac)
     simp only [gf,q0,bTA]
     rcases aU.inv_succ with
       ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,ad⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩
     . have am:=ad.len_le;have ce:=hp.length_eq
       cases save <;> simp [qk] at ac am ce <;> omega
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,aq,htc,hsub'⟩:=
         aQ hp bz ay hka hkb h0 h1 hna hnb aJ ad
       have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at am <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl az rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.Zc]
       obtain ⟨_,hU,hV0,_,hR⟩:=an l1 mid l2;rw [hU,hV0,hR]
       apply q5
       have aa:((joinF a' b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have ar:=k2 hc (qf hsub' aa)
       have ⟨br,bm⟩:=y4 hc _ _ _ ar
       have ak:=kr hc hs hsub' aa
       have ab:=ba _ htc hsub'
       simp only [q2 hta',q2 htb',bNF,wk br bm,q0,ak,← qc,aq,bTA]
       exact ab
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,aq,htc,hsub'⟩:=
         aD hp bz ay hka hkb h0 h1 hna hnb aJ ad
       have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at am <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl az rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.Zc]
       obtain ⟨_,hU,hV0,_,hR⟩:=an l1 mid l2;rw [hU,hV0,hR]
       apply q4;apply q5
       have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have ar:=yt hc (qf hsub' aa)
       have ⟨br,bm⟩:=vw hc _ _ _ ar
       have ak:=k8 hc hs hsub' aa
       have ab:=ba _ htc hsub'
       have cT:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
       simp only [q2 hta',q2 htb',bNF,wk br bm,q0,ak,← q9,aq,cT,bTA]
       exact ab
   | succ slack' =>
     cases slack' with
     | zero=>
       have ac:ws_b.length=s'+2:=by simp at eD;omega
       have eu:ws_b.length<=11:=by omega
       cases hsym1:z3 c (va c (eW rp c ws_b))
       . have bG: ¬ (∀ r0 r1 r2 r3 r4 r5:Ff n->Bb,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->
             3<=(ws_b.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=
           fun h=>by rw [vt hc eu h] at hsym1;cases hsym1
         have gf:v4 c (eW rp c ws_b)=c.lok:=q6 hc ((qh aU ac).resolve_right bG)
         simp only [bFT,↓reduceIte,gf,q0,bTA]
         rcases aU.inv_succ with
           ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩
         . exfalso;have am:=ad.len_le;have ce:=hp.length_eq
           cases save
           . apply bG;intro r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have hv:=kk ad (by simp [qk] at ac ce ⊢;omega) r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have dj:∀ l:Ll (BFn n × Nat),(l.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum<=
                 (l.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
               intro l;induction l with | nil=>simp | cons x t iht=>simp only [lMC,List.sum_cons];have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5);omega
             have fo:=le_trans hv (dj _)
             simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,invF,jp] at fo
             rw [(hp.map _).sum_eq];exact fo
           . simp [qk] at ac am ce;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aQ hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl az rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.Zc]
           obtain ⟨_,hU,hV0,_,hR⟩:=an l1 mid l2;rw [hU,hV0,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have bH:=(qh hsub' aa).resolve_right fun hcs=>bG fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,List.sum_cons,joinF] at h1s ⊢
               have:=q14 (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have ar:=k2 hc bH
             have ⟨br,bm⟩:=y4 hc _ _ _ ar
             have ab:=ba _ htc hsub'
             simp only [br,bm,q0,↓reduceIte];apply q5
             simp only [bTA,← qc,aq];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             have aa:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               have h0:=qf hsub' aa;rw [kv] at h0;exact zp hc h0
             have ak:=vq hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have dR:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
             have ds:Nat.beq (land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))) 0=true:=qz bm
             split
             . apply q4;apply q4
               simp only [q2 aX,bNF,ds,ak,← qc,aq,bTA,dR];exact ab
             . simp only [ds,q2 aX,bNF,bTA,↓reduceIte,ak,← qc,aq,dR];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have aa:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have br:=zp hc (qf hsub' aa)
             have ak:=vq hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have cg:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [br,q0,↓reduceIte]
             apply q4;apply q5
             simp only [q2 ax,bNF,ak,← qc,aq,bTA,cg];exact ab
           . simp only [qk,↓reduceIte,lLC,lLA] at am;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aD hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl az rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.Zc]
           obtain ⟨_,hU,hV0,_,hR⟩:=an l1 mid l2;rw [hU,hV0,hR]
           apply q4;apply q5
           have cT:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have bH:=(qh hsub' aa).resolve_right fun hcs=>bG fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,List.sum_cons,meetF] at h1s ⊢
               have:=je (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have ar:=yt hc bH
             have ⟨br,bm⟩:=vw hc _ _ _ ar
             have ab:=ba _ htc hsub'
             simp only [br,bm,q0,↓reduceIte];apply q5
             simp only [bTA,← q9,aq,cT];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               have h0:=qf hsub' aa;rw [ku] at h0;exact zn hc h0
             have ak:=vf hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have ds:Nat.beq (land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))) 0=true:=qz bm
             have gj:(if ta'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by subst aW;simp [Nat.beq_eq]
             split
             . apply q4;apply q4
               rw [cT];simp only [qz aW,ds,ak,← q9,aq,bTA];exact ab
             . rw [gj];simp only [ds,qz aW,bTA,↓reduceIte,ak,← q9,aq];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have br:=zn hc (qf hsub' aa)
             have ak:=vf hc hs hsub' aa
             have ab:=ba _ htc hsub'
             simp only [br,q0,↓reduceIte]
             apply q4;apply q5
             rw [cT];simp only [qz aB,ak,← q9,aq,bTA];exact ab
           . simp only [qk,↓reduceIte,lLC,lLA] at am;omega
       ·
         simp only [↓reduceIte,bOT]
         rcases aU.inv_succ with
           ⟨a,ta,r,save,hp,ax,bS,cg,h0,h1,hna,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩
         . left
           obtain ⟨l1,l2,hws,_,aq,htc,hsub'⟩:=bA hp ax bS cg h0 h1 hna aJ ad
           have am:=hsub'.len_le;have bq:l1.length+l2.length+1=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           cases save
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+2:=by simp;omega
             have ar:Nat.lor (v4 c (eW rp c (l1++l2))) (land (wC c (eL rp c a)) (wi c (eL rp c a)))=c.lok:=by
               have h0u:=q6 hc (qf hsub' aa)
               simp only [qy,vo,qv hc,q168 hc] at h0u
               rw [q7];exact h0u
             have ak:=q16 hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have az:Za c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
             apply q130 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 pl az rfl rfl
             intro pl2 hpl2;unfold w7;dsimp only;rw [hpl2.Zc,q18];apply q5
             have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
             have h1v:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
             have aT:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [h1u,h1v,lANil,lRR,← kj,q2 ax,q2 bS,
               bNF,ar,q0,ak,← qv hc,aq,aT,bTA]
             exact ab
           . simp only [qk,↓reduceIte,lLC,lLA] at am;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aQ hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl az rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=an l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=jq hc hsub'
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (t2:=0) (ka:=false) (kb:=false) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have ar:=k2 hc aK
               have ⟨br,bm⟩:=y4 hc _ _ _ ar
               simp only [aj,q0,↓reduceIte];apply q5
               simp only [ag,q0,br,bm,bTA,bTOR,← qc,aq];exact ab
             . have cX:=jf hc (by omega:((joinF a' b',0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [ag,q0,← qc,cX,bOTR,bTA,aq];exact ab
               . simp only [ag,q0,← qc,cX,bTA,aq];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             have aa:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aK:=qf hsub' aa
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (aK u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               rw [kv] at aK;exact zp hc aK
             have ak:=vq hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have dR:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [aj,q0,↓reduceIte];apply q4;apply q4
             simp only [q2 aX,bNF,bm,q0,ak,← qc,aq,bTA,dR];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have aa:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aK:=qf hsub' aa
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (aK u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have br:=zp hc aK
             have ak:=vq hc hs hsub' aa
             have ab:=ba _ htc hsub'
             have cg:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [aj,q0,↓reduceIte];apply q4;apply q5
             simp only [q2 ax,bNF,br,q0,ak,← qc,aq,bTA,cg];exact ab
           . simp only [qk,↓reduceIte,lLC,lLA] at am;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aD hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have am:=hsub'.len_le;have bq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl az rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=an l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q4;apply q5
           have cT:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=wq hc hsub'
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (t2:=0) (ka:=false) (kb:=false) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have ar:=yt hc aK
               have ⟨br,bm⟩:=vw hc _ _ _ ar
               simp only [aj,q0,↓reduceIte];apply q5
               simp only [ag,q0,br,bm,bTA,bTOR,← q9,aq,cT];exact ab
             . have cX:=jf hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [ag,q0,← q9,cX,bOTR,bTA,aq,cT];exact ab
               . simp only [ag,q0,← q9,cX,bTA,aq,cT];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aK:=qf hsub' aa
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (aK u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               rw [ku] at aK;exact zn hc aK
             have ak:=vf hc hs hsub' aa
             have ab:=ba _ htc hsub'
             simp only [aj,q0,↓reduceIte];apply q4;apply q4
             rw [cT];simp only [qz aW,bm,q0,ak,← q9,aq,bTA];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aK:=qf hsub' aa
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (aK u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have br:=zn hc aK
             have ak:=vf hc hs hsub' aa
             have ab:=ba _ htc hsub'
             simp only [aj,q0,↓reduceIte];apply q4;apply q5
             rw [cT];simp only [qz aB,br,q0,ak,← q9,aq,bTA];exact ab
           . simp only [qk,↓reduceIte,lLC,lLA] at am;omega
     | succ slack'' =>
       cases slack'' with
       | zero=>
         have ac:ws_b.length=s'+1:=by simp at eD;omega
         simp only [bOT]
         rcases aU.inv_succ with
           ⟨a,ta,r,save,hp,ax,bS,cg,h0,h1,hna,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩
         . left
           obtain ⟨l1,l2,hws,bJ,aq,htc,hsub'⟩:=bA hp ax bS cg h0 h1 hna aJ ad
           have bq:l1.length+l2.length+1=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q128 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 0 0 pl az rfl rfl rfl rfl
           intro pl2 hpl2;unfold w6;dsimp only;rw [hpl2.Zc,q18];apply q5
           have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
           have h1v0:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
           have h1v1:Nat.add (va c ([]++eW rp c l1)) (va c (eW rp c l2))=va c (eW rp c (l1++l2)):=by rw [← y6];simp [encWs]
           simp only [h1c,h1u,h1v0,h1v1,lANil,lRR,q2 ax,q2 bS,
             bOS,bFT,↓reduceIte,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aa:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+1:=by simp;omega
             have ag:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have eQ:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at eQ;rw [q7];exact eQ
             have fj:(Nat.beq (Nat.lor (v4 c (eW rp c (l1++l2))) (land (wC c (eL rp c a)) (wi c (eL rp c a)))) c.lok||
                 z3 c (Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))))=true:=by
               rcases qh hsub' aa with aK | hcs
               . have h0u:=q6 hc aK
                 simp only [qy,vo,qv hc,q168 hc] at h0u
                 rw [q7] at h0u;rw [h0u,q0];rfl
               . have h1s:=vt hc (by omega:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length<=11) hcs
                 simp only [qy,w1,qv hc,q200 hc] at h1s
                 have eS:Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))=
                     Nat.add (wV1 c (eL rp c a)) (va c (eW rp c (l1++l2))):=by simp;omega
                 rw [eS,h1s];simp
             have ab:=ba _ htc hsub'
             have aT:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [ag,q0,fj,← qv hc,aq,aT,← kj,bTA];exact ab
           . right;have aB:=bJ rfl;simp only [qk,↓reduceIte,aB] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl
             rw [h03] at htc hsub'
             have aa:((invF a,0)::(a,0)::(l1++l2)).length=s'+2:=by simp;omega
             have ar:Nat.lor (v4 c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have h0u:=q6 hc (qf hsub' aa)
               simp only [qy,vo,qv hc] at h0u
               rw [← qq,q78 hc,q7] at h0u;exact h0u
             have ak:=q15 hc hs hsub' aa
             have ab:=ba _ htc hsub'
             simp only [aB,q0,ar,ak,← qv hc,aq,← kj,bTA];exact ab
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aQ hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have bq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl az rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,hU,_,hV1,hR⟩:=an l1 mid l2;rw [hC,hU,hV1,hR]
           apply q5
           have aT:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
           have bL:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ag:=jq hc hsub';have ab:=ba _ htc hsub'
             split <;> simp only [ag,q0,← qc,aq,bTA,bOT]
             . left;left;left;exact ab
             . left;left;exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             have aa:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=zx hc hsub';rw [q41,q169 hc] at ag
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
                 rw [kv] at aK;exact zp hc aK
               simp only [aj,q0,↓reduceIte,bOT];left;right
               simp only [q2 aX,bNF,ag,bm,q0,bTOR,← qc,aq,bL,bTA]
               exact ab
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [q2 aX,bNF,ag,q0,← qc,h2s,bOTR,aq,bL,bTA];exact ab
               . right;simp only [q2 aX,bNF,ag,q0,← qc,h2s,aq,bL,bTA];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have aa:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=zx hc hsub';rw [q41,q169 hc] at ag
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have br:=zp hc aK
               simp only [aj,q0,↓reduceIte,bOT];left;left;right
               simp only [q2 ax,bNF,ag,br,q0,bTOR,← qc,aq,aT,bTA]
               exact ab
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [q2 ax,bNF,ag,q0,← qc,h2s,bOTR,aq,aT,bTA];exact ab
               . left;right;simp only [q2 ax,bNF,ag,q0,← qc,h2s,aq,aT,bTA];exact ab
           . simp only [qk,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             have aa:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (ka:=true) (kb:=true) (qf hsub' aa u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have dS:zf c (eW rp c ((a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)))=zf c (eW rp c ws_b):=by
               have h1:zf c (eW rp c ws_b)=zf c (eW rp c ((a',ta')::(b',tb')::(l1++mid++l2))):=by
                 rw [hws];exact vu c ((ql l1 mid l2 _ _).map _)
               rw [h1];rfl
             have ak:=kr hc hs hsub' aa;rw [dS] at ak
             have ab:=ba _ htc hsub'
             simp only [aj,q0,↓reduceIte,bOT];right
             simp only [q2 ax,q2 aX,bNF,ak,← qc,aq,aT,bL,bTA]
             exact ab
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aD hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have bq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl az rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,hU,_,hV1,hR⟩:=an l1 mid l2;rw [hC,hU,hV1,hR]
           apply q4;apply q5
           have cT:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           have aY:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ag:=wq hc hsub';have ab:=ba _ htc hsub'
             split <;> simp only [ag,q0,← q9,aq,bTA,bOT,aY]
             . left;left;left;exact ab
             . left;left;exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=zx hc hsub';rw [q40,q121 hc] at ag
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have bm:land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
                 rw [ku] at aK;exact zn hc aK
               simp only [aj,q0,↓reduceIte,bOT];left;right
               rw [aY];simp only [qz aW,ag,bm,q0,bTOR,← q9,aq,bTA];exact ab
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [aY,qz aW,ag,q0,← q9,h2s,bOTR,aq,bTA];exact ab
               . right;simp only [aY,qz aW,ag,q0,← q9,h2s,aq,bTA];exact ab
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have aa:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have ag:=zx hc hsub';rw [q40,q121 hc] at ag
             have ab:=ba _ htc hsub'
             rcases qh hsub' aa with aK | hcs
             . have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (aK u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have br:=zn hc aK
               simp only [aj,q0,↓reduceIte,bOT];left;left;right
               rw [aY];simp only [qz aB,ag,br,q0,bTOR,← q9,aq,bTA];exact ab
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [aY,qz aB,ag,q0,← q9,h2s,bOTR,aq,bTA];exact ab
               . left;right;simp only [aY,qz aB,ag,q0,← q9,h2s,aq,bTA];exact ab
           . have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             simp only [qk,↓reduceIte,aB,aW] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have aa:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have aj:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=>by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (ka:=true) (kb:=true) (qf hsub' aa u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have ap:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,aB,aW];exact (ql l1 mid l2 _ _).symm
             have ak:=k8 hc hs (Zf.perm ap hsub') (by rw [← ap.length_eq];exact aa)
             have ab:=ba _ (htc.perm ap) (Zf.perm ap hsub')
             simp only [aj,q0,↓reduceIte,bOT];right
             simp only [aB,aW,q0,ak,← q9,aq,bTA];exact ab
       | succ _=>
         simp only [bOT]
         rcases aU.inv_succ with
           ⟨a,ta,r,save,hp,ax,bS,cg,h0,h1,hna,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,bz,ay,hka,hkb,h0,h1,hna,hnb,aJ,ad⟩
         . left
           obtain ⟨l1,l2,hws,bJ,aq,htc,hsub'⟩:=bA hp ax bS cg h0 h1 hna aJ ad
           have az:Za c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q126 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 pl az rfl
           intro pl2 hpl2;unfold w5;dsimp only;rw [hpl2.Zc,q18];apply q5
           have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           simp only [h1c,lANil,lRR,q2 ax,q2 bS,
             bNF,bTA,← qv hc,aq,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ag:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have eQ:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at eQ;rw [q7];exact eQ
             have ab:=ba _ htc hsub'
             have aT:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [ag,q0,bTA,aT,← kj];exact ab
           . right;have aB:=bJ rfl;simp only [qk,↓reduceIte,aB] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl;rw [h03] at htc hsub'
             have ap:((invF a,0)::(a,0)::(l1++l2)).Perm ((invF a,0)::ws_b):=
               lPC _ (by rw [hws,aB];exact List.perm_middle.symm)
             have ab:=ba _ (htc.perm ap) (Zf.perm ap hsub')
             simp only [aB,q0,bTA];exact ab
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aQ hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl az rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,_,_,_,hR⟩:=an l1 mid l2;rw [hC,hR]
           apply q5
           have aT:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
           have bL:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bNF,bTA,← qc,aq,bOT]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [jq hc hsub',q0,bTA];exact ba _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             have ag:=zx hc hsub';rw [q41,q169 hc] at ag
             left;right;simp only [q2 aX,bNF,ag,q0,bL,bTA];exact ba _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have ag:=zx hc hsub';rw [q41,q169 hc] at ag
             left;left;right;simp only [q2 ax,bNF,ag,q0,aT,bTA];exact ba _ htc hsub'
           . simp only [qk,↓reduceIte] at htc hsub'
             have ax:ta'≠1:=fun e=>by have:=hka' e;cases this
             have aX:tb'≠1:=fun e=>by have:=hkb' e;cases this
             right;simp only [q2 ax,q2 aX,bNF,aT,bL,bTA];exact ba _ htc hsub'
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',aq,htc,hsub'⟩:=
             aD hp bz ay hka hkb h0 h1 hna hnb aJ ad
           have az:Za c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl az rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.Zc]
           obtain ⟨hC,_,_,_,hR⟩:=an l1 mid l2;rw [hC,hR]
           apply q4;apply q5
           have aY:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bNF,bTA,← q9,aq,bOT,aY]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [wq hc hsub',q0,bTA];exact ba _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             have ag:=zx hc hsub';rw [q40,q121 hc] at ag
             left;right;simp only [qz aW,q0,ag,bTA];exact ba _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have ag:=zx hc hsub';rw [q40,q121 hc] at ag
             left;left;right;simp only [qz aB,q0,ag,bTA];exact ba _ htc hsub'
           . have aB:ta'=0:=Classical.byContradiction fun ai=>by have:=hka' ai;cases this
             have aW:tb'=0:=Classical.byContradiction fun ai=>by have:=hkb' ai;cases this
             simp only [qk,↓reduceIte,aB,aW] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have ap:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,aB,aW];exact (ql l1 mid l2 _ _).symm
             right;simp only [aB,aW,q0,bTA]
             exact ba _ (htc.perm ap) (Zf.perm ap hsub')
lemma wj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:Ll (BFn n × Nat)}
   (htags:Zb ws_b)
   (aU:TR f (s+1) ws_b):
   Zi c s (eW rp c ws_b)=true:=by
 rw [wu]
 exact q17 hc hs htags aU (fun _=>true) (fun _ _ _=>rfl)
def ki {n:Nat}:Nat->Ll (BFn n × Nat)->BFn n × Nat
 | _,[]=>((fun _=>false),0)
 | 0,a::_=>a
 | k+1,_::rest=>ki k rest
def yl {n:Nat}:Nat->Ll (BFn n × Nat)->Ll (BFn n × Nat)
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::yl k rest
def q136 {n:Nat} (code:Nat) (ws:Ll (BFn n × Nat)):Ll (BFn n × Nat):=
 if Nat.ble code 32 then
   let c:=Nat.sub code 1;let i:=shiftRight c 1;let save:=Nat.beq (land c 1) 1
   let (a,ta):=ki i ws;let wt:=if Nat.beq ta 3 then 2 else 0
   let w:=invF a;let r:=yl i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   let rem:=Nat.sub code 33
   let kb:=Nat.beq (land rem 1) 1
   let ka:=Nat.beq (land (shiftRight rem 1) 1) 1
   let conj:=Nat.beq (land (shiftRight rem 2) 1) 1
   let (i,j):=q42 (shiftRight rem 3) 16 1
   let (a,ta):=ki i ws;let (b,tb):=ki j ws
   let r:=yl i (yl j ws)
   if conj then
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (meetF a b,wt)::r2
   else
     let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
     (joinF a b,0)::r2
def q31 {n:Nat} (xs_b:Ll (BFn n × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->Ll (BFn n × Nat)
 | 0,_,_=>xs_b
 | d+1,s,j=>
   let e:=q192 (PT s) j;let code:=land e 1023
   if Nat.beq code 0 then xs_b
   else q136 code (q31 xs_b PT d (Nat.add s 1) (land (shiftRight e 10) 8191))
def RgenB {n:Nat} (cap:Nat) (xs_b:Ll (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):Ll (BFn n × Nat):=
 q31 xs_b PT (Nat.sub cap s) s j
lemma q27 {n:Nat} (rows:Ll Nat) (i:Nat) (ws:Ll (BFn n × Nat)):
   jw i (encWs rows ws)=(encL rows (ki i ws).1,(ki i ws).2):=by
 induction i generalizing ws with
 | zero=>cases ws with | nil=>simp [jw,ki,encWs,q39] | cons _ _=>rfl
 | succ k ih=>cases ws with | nil=>simp [jw,ki,encWs,q39] | cons _ t=>exact ih t
lemma q28 {n:Nat} (rows:Ll Nat) (i:Nat) (ws:Ll (BFn n × Nat)):
   q38 i (encWs rows ws)=encWs rows (yl i ws):=by
 induction i generalizing ws with
 | zero=>cases ws <;> rfl
 | succ k ih=>cases ws with | nil=>rfl | cons p t=>simp only [qy,q38,yl,ih]
lemma q153 {n:Nat} (rows:Ll Nat) (code:Nat) (ws:Ll (BFn n × Nat)):
   q203 (2 ^ rows.length - 1) code (encWs rows ws)=encWs rows (q136 code ws):=by
 unfold q203 q136;simp only [v5]
 split
 . simp only [q27,q28];split <;> simp [encWs,q145]
 . simp only [q27,q28]
   split
   . cases Nat.beq (land (Nat.sub code 33) 1) 1 <;> cases Nat.beq (land (shiftRight (Nat.sub code 33) 1) 1) 1 <;> simp [encWs,q9]
   . cases Nat.beq (land (Nat.sub code 33) 1) 1 <;> cases Nat.beq (land (shiftRight (Nat.sub code 33) 1) 1) 1 <;> simp [encWs,qc]
lemma q119 {n:Nat} (rows:Ll Nat) (xs_b:Ll (BFn n × Nat)) (PT:Nat->Nat) (d s j:Nat):
   q120 (2 ^ rows.length - 1) (encWs rows xs_b) PT d s j=encWs rows (q31 xs_b PT d s j):=by
 induction d generalizing s j with
 | zero=>rfl
 | succ d ih=>simp only [q120,q31,v5];split;rfl;rw [ih,q153]
lemma q102 {n:Nat} (rows:Ll Nat) (cap:Nat) (xs_b:Ll (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):
   Rgen (2 ^ rows.length - 1) cap (encWs rows xs_b) PT s j=encWs rows (RgenB cap xs_b PT s j):=
 q119 rows xs_b PT (Nat.sub cap s) s j
lemma q150 {n:Nat} (cap:Nat) (xs_b:Ll (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):
   Rgen (2 ^ (2 ^ n) - 1) cap (Ze n xs_b) PT s j=Ze n (RgenB cap xs_b PT s j):=by
 have ac:(List.range (2 ^ n)).length=2 ^ n:=List.length_range
 simpa [Ze,encWs,encTT,ac] using q102 (List.range (2 ^ n)) cap xs_b PT s j
lemma wm {n:Nat} (i:Nat) (ws:Ll (BFn n × Nat)):(yl i ws).Sublist ws:=by
 induction i generalizing ws with
 | zero=>cases ws with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih=>cases ws with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Bb) (x:α × Nat) (l:Ll (α × Nat))
   (hx:x.2<=3) (hl:Zb l):Zb (if b then x::l else l):=by
 intro p hp;cases b
 . exact hl p hp
 . rcases List.mem_cons.1 hp with rfl | h'
   . exact hx
   . exact hl p h'
lemma vn {α:Type} (x:α × Nat) (l:Ll (α × Nat))
   (hx:x.2<=3) (hl:Zb l):Zb (x::l):=by
 intro p hp;rcases List.mem_cons.1 hp with rfl | h';exact hx;exact hl p h'
lemma q43 {n:Nat} (code:Nat) {ws:Ll (BFn n × Nat)} (h:Zb ws):
   Zb (q136 code ws):=by
 unfold q136
 have fH:∀ i,Zb (yl i ws):=fun i p hp=>h p ((wm i ws).subset hp)
 have eY:∀ i j,Zb (yl i (yl j ws)):=fun i j p hp=>fH j p ((wm i _).subset hp)
 split
 . dsimp only;split
   . exact vn _ _ (by split <;> omega) (vn _ _ (by omega) (fH _))
   . exact vn _ _ (by split <;> omega) (fH _)
 . dsimp only;split
   . exact vn _ _ (by split <;> omega)
       (vj _ _ _ (by omega) (vj _ _ _ (by omega) (eY _ _)))
   . exact vn _ _ (by omega)
       (vj _ _ _ (by split <;> omega) (vj _ _ _ (by split <;> omega) (eY _ _)))
lemma q59 {n:Nat} (cap:Nat) {xs_b:Ll (BFn n × Nat)} (h:Zb xs_b)
   (PT:Nat->Nat) (s j:Nat):Zb (RgenB cap xs_b PT s j):=by
 unfold RgenB;generalize Nat.sub cap s=d
 induction d generalizing s j with
 | zero=>exact h
 | succ d ih=>simp only [q31];split;exact h;exact q43 _ (ih _ _)
lemma q195 (T h fuel lo hi:Nat) (hlo:lo < hi):q167 T h fuel lo hi < hi:=by
 induction fuel generalizing lo hi with
 | zero=>exact hlo
 | succ fuel ih=>
   simp only [q167,v5];split
   . rename_i am;have et:lo+2<=hi:=Eq.mp Nat.ble_eq am
     have bR:Nat.div (Nat.add lo hi) 2=(lo+hi)/2:=rfl
     have cM:Nat.div (Nat.add lo hi) 2 < hi:=by rw [bR];omega
     have cz:lo < Nat.div (Nat.add lo hi) 2:=by rw [bR];omega
     split;exact ih _ hi cM;exact lt_trans (ih lo _ cz) cM
   . exact hlo
lemma j8 (NN FL HT:Nat->Nat) (s h:Nat) (ai:q85 NN FL HT s h≠999999):
   q85 NN FL HT s h < NN s:=by
 unfold q85 at ai ⊢;simp only [v5] at ai ⊢
 cases hz:Nat.beq (NN s) 0
 . rw [hz] at ai;simp only [bFT,↓reduceIte] at ai ⊢
   have eA:0 < NN s:=by have:=y3 hz;omega
   cases hm:Nat.beq (q205 (HT s) (q167 (HT s) h (FL s) 0 (NN s))) h
   . rw [hm] at ai;simp only [bFT,↓reduceIte] at ai;exact absurd rfl ai
   . simp only [↓reduceIte];exact q195 (HT s) h (FL s) 0 (NN s) eA
 . rw [hz] at ai;exact absurd rfl ai
lemma q181 (a b:Nat × Nat):twEq a b=true ↔ a=b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp [twEq,Nat.beq_eq]
lemma q142 (x:Nat × Nat) (bs bs':Ll (Nat × Nat)) (h:jy x bs=some bs'):bs.Perm (x::bs'):=by
 induction bs generalizing bs' with
 | nil=>simp [jy] at h
 | cons a t ih=>
   simp only [jy] at h;split at h
   . rename_i aF;cases h;rw [(q181 x a).1 aF]
   . cases he:jy x t with
     | none=>rw [he] at h;cases h
     | some r=>rw [he] at h;cases h;exact (lPC a (ih r he)).trans (List.Perm.swap x a r)
lemma y5 (xs ys:Ll (Nat × Nat)) (h:jk xs ys=true):xs.Perm ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>exact List.Perm.nil | cons _ _=>simp [jk] at h
 | cons a t ih=>
   simp only [jk] at h
   cases he:jy a ys with
   | none=>rw [he] at h;cases h
   | some ys' => rw [he] at h;exact (lPC a (ih ys' h)).trans (q142 a ys ys' he).symm
lemma q113 (x:Nat × Nat) (xs:Ll (Nat × Nat)):(q62 x xs).Perm (x::xs):=by
 induction xs with | nil=>exact lPR _ | cons a t ih=>simp only [q62];split;exact lPR _;exact (lPC a ih).trans (List.Perm.swap x a t)
lemma q64 (xs:Ll (Nat × Nat)):(q125 xs).Perm xs:=by
 induction xs with | nil=>exact List.Perm.nil | cons a t ih=>exact (q113 a (q125 t)).trans (lPC a ih)
lemma kg {n:Nat} (rp shTT:Nat) (ws:Ll (BFn n × Nat)):
   q72 shTT (encWs (Zd n rp shTT) ws)=Ze n ws:=by
 induction ws with
 | nil=>rfl
 | cons p t ih=>
   rcases p with ⟨g,tg⟩;simp only [qy,q49,q72,v5,ih]
   have eC:=q116 (n:=n) (q106 rp shTT) g
   rw [jj rp shTT] at eC;rw [Zd,eC]
lemma yk {n:Nat} {f:BFn n} {g:Ll (Nat × Nat × Nat × Nat)} (hg:vh f g) (ws:Ll (BFn n × Nat)):
   ∃ π:(Ff n->Bb)->(Ff n->Bb),Function.Bijective π/\(∀ x,f (π x)=f x)/\
     wx g (Ze n ws)=Ze n (ws.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 obtain ⟨π,hbij,hfix,happ⟩:=hg;refine ⟨π,hbij,hfix,?_⟩
 induction ws with | nil=>rfl | cons p t ih=>rcases p with ⟨h,tg⟩;simp only [q49,lMC,wx,v5,happ,ih]
lemma yv {α β:Type} {f:α->β} (hf:Function.Injective f):
   ∀ {xs ys:Ll α},(xs.map f).Perm (ys.map f)->xs.Perm ys
 | [],ys,hp=>by cases ys with | nil=>exact List.Perm.nil | cons _ _=>exact absurd hp.length_eq (by simp)
 | x::xs,ys,hp=>by
   have aV:f x ∈ ys.map f:=hp.subset (by simp)
   obtain ⟨y,hy,aF⟩:=List.mem_map.1 aV
   have ct:y=x:=hf aF;subst ct
   obtain ⟨l1,l2,rfl⟩:=List.append_of_mem hy
   have cv:(f y::xs.map f).Perm (f y::(l1++l2).map f):=
     hp.trans (by simpa [lMA] using (lPM (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
   exact (lPC y (yv hf (List.Perm.cons_inv cv))).trans List.perm_middle.symm
lemma zv {n:Nat} (xs ys:Ll (BFn n × Nat)):(Ze n xs).Perm (Ze n ys) ↔ xs.Perm ys:=by
 constructor
 . intro hp
   have aN:Function.Injective (fun p:BFn n × Nat=>(encTT n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e=>by
     simp only [Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
   exact yv aN hp
 . exact fun hp=>hp.map _
lemma q19 {n:Nat} {f:BFn n} {g:Ll (Nat × Nat × Nat × Nat)} (hg:vh f g)
   (ws:Ll (Nat × Nat)) (ws_b:Ll (BFn n × Nat)) (hp:ws.Perm (Ze n ws_b)):
   ∃ π:(Ff n->Bb)->(Ff n->Bb),Function.Bijective π/\(∀ x,f (π x)=f x)/\
     (q69 g ws).Perm (Ze n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold q69;dsimp only;split
 . obtain ⟨π,hbij,hfix,hmg⟩:=yk hg ws_b;refine ⟨π,hbij,hfix,?_⟩
   have cL:∀ l,wx g l=l.map (fun p=>(ym g p.1,p.2)):=fun l=>by
     induction l with | nil=>rfl | cons p t ih=>simp [wx,v5,ih]
   have fQ:(wx g ws).Perm (wx g (Ze n ws_b)):=by rw [cL,cL];exact hp.map _
   exact (q64 _).trans (fQ.trans (by rw [hmg]))
 . exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa using hp⟩
lemma q20 {n:Nat} {f:BFn n} (gens:Ll (Ll (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws:Ll (Nat × Nat)) (ws_b:Ll (BFn n × Nat)) (hp:ws.Perm (Ze n ws_b)):
   ∃ π:(Ff n->Bb)->(Ff n->Bb),Function.Bijective π/\(∀ x,f (π x)=f x)/\
     (q35 gens ws).Perm (Ze n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 induction gens generalizing ws ws_b with
 | nil=>exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa [q35] using hp⟩
 | cons g rest ih=>
   obtain ⟨π1,hb1,hf1,du⟩:=q19 (hgens g (by simp)) ws ws_b hp
   obtain ⟨π2,hb2,hf2,cv⟩:=ih (fun g' hm=>hgens g' (mem_cons_of_mem g hm)) (q69 g ws) _ du
   exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [q35,lMMp,fCD] using cv⟩
lemma q152 {n:Nat} {f:BFn n} (gens:Ll (Ll (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws_b:Ll (BFn n × Nat)):
   ∃ π:(Ff n->Bb)->(Ff n->Bb),Function.Bijective π/\(∀ x,f (π x)=f x)/\
     (q186 gens (Ze n ws_b)).Perm (Ze n (ws_b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold q186;have fn:=q64 (Ze n ws_b)
 cases gens with
 | nil=>exact ⟨id,Function.bijective_id,fun _=>rfl,by simpa using fn⟩
 | cons g rest=>
   cases rest with
   | nil=>exact q19 (hgens g (by simp)) _ ws_b fn
   | cons g2 rest2=>
     obtain ⟨π1,hb1,hf1,du⟩:=q20 (g::g2::rest2) hgens _ ws_b fn
     obtain ⟨π2,hb2,hf2,cv⟩:=q20 (g::g2::rest2) hgens _ _ du
     exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [lMMp,fCD] using cv⟩
def w2 {n:Nat} (f:BFn n) (rows:Ll Nat) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (findFn:Nat->Ll (Nat × Nat)->Bb):Prop:=
 ∀ s zs_b,findFn s (encWs rows zs_b)=true->
   ∃ j < NN s,∃ π:(Ff n->Bb)->(Ff n->Bb),
     Function.Bijective π/\(∀ x,f (π x)=f x)/\
     (zs_b.map fun p=>((fun x=>p.1 (π x)),p.2)).Perm (R_bfn s j)
lemma q87 {n:Nat} (f:BFn n) (rp shTT salt:Nat) (NN FL HT:Nat->Nat)
   (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (Rtt:Nat->Nat->Ll (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Ze n (R_bfn s j)):
   w2 f (Zd n rp shTT) NN R_bfn (Zr shTT salt Rtt NN FL HT):=by
 intro s zs_b h;unfold Zr at h
 simp only [v5,kg,bAT,bNT,zh] at h
 obtain ⟨ai,be⟩:=h;rw [hRtt] at be
 exact ⟨_,j8 NN FL HT s _ ai,id,Function.bijective_id,fun _=>rfl,
   by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ be)⟩
lemma q86 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (g0:Ll (Nat × Nat × Nat × Nat)) (hg0:vh f g0) (NN FL HT:Nat->Nat)
   (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (Rtt:Nat->Nat->Ll (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Ze n (R_bfn s j)):
   w2 f (Zd n rp shTT) NN R_bfn (Zq shTT salt g0 Rtt NN FL HT):=by
 intro s zs_b h;unfold Zq at h;simp only [v5,kg] at h
 split at h
 . rename_i h0;simp only [bAT,bNT,zh] at h0
   obtain ⟨ai,be⟩:=h0;rw [hRtt] at be
   exact ⟨_,j8 NN FL HT s _ ai,id,Function.bijective_id,fun _=>rfl,
     by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ be)⟩
 . simp only [bAT,bNT,zh] at h
   obtain ⟨ai,be⟩:=h;obtain ⟨π,hbij,hfix,hmg⟩:=yk hg0 zs_b
   rw [hmg] at ai be;rw [hRtt] at be
   exact ⟨_,j8 NN FL HT s _ ai,π,hbij,hfix,(zv _ _).1 (y5 _ _ be)⟩
lemma q37 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (path:Ll (Ll (Nat × Nat × Nat × Nat))) (hpath:∀ g ∈ path,vh f g)
   (NN FL HT:Nat->Nat) (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (Rtt:Nat->Nat->Ll (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Ze n (R_bfn s j)):
   w2 f (Zd n rp shTT) NN R_bfn (Zl shTT salt path Rtt NN FL HT):=by
 have aA:∀ p:Ll (Ll (Nat × Nat × Nat × Nat)),(∀ g ∈ p,vh f g)->∀ s (zs_b:Ll (BFn n × Nat)),
     vm salt Rtt NN FL HT s p (Ze n zs_b)=true->
     ∃ j < NN s,∃ π:(Ff n->Bb)->(Ff n->Bb),Function.Bijective π/\(∀ x,f (π x)=f x)/\
       (zs_b.map fun q=>((fun x=>q.1 (π x)),q.2)).Perm (R_bfn s j):=by
   intro p;induction p with
   | nil=>
     intro _ s zs_b h
     simp only [vm,v5,bAT,bNT,zh] at h
     obtain ⟨ai,be⟩:=h;rw [hRtt] at be
     exact ⟨_,j8 NN FL HT s _ ai,id,Function.bijective_id,fun _=>rfl,
       by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ be)⟩
   | cons g rest ih=>
     intro hp s zs_b h;simp only [vm,v5] at h
     split at h
     . rename_i h0;simp only [bAT,bNT,zh] at h0
       obtain ⟨ai,be⟩:=h0;rw [hRtt] at be
       exact ⟨_,j8 NN FL HT s _ ai,id,Function.bijective_id,fun _=>rfl,
         by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ be)⟩
     . obtain ⟨π1,hb1,hf1,hmg⟩:=yk (hp g (by simp)) zs_b;rw [hmg] at h
       obtain ⟨j,hj,π2,hb2,hf2,aH⟩:=ih (fun g' hm=>hp g' (mem_cons_of_mem g hm)) s _ h
       exact ⟨j,hj,π1 ∘ π2,hb1.comp hb2,fun x=>by simp [hf1,hf2],by simpa [lMMp,fCD] using aH⟩
 intro s zs_b h;unfold Zl at h;rw [kg] at h;exact aA path hpath s zs_b h
lemma q55 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (gens:Ll (Ll (Nat × Nat × Nat × Nat))) (hgens:∀ g ∈ gens,vh f g)
   (aut:Nat->Ll (Nat × Nat × Nat × Nat)) (haut:∀ k,vh f (aut k))
   (NN FL HT PT:Nat->Nat) (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (Rtt:Nat->Nat->Ll (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Ze n (R_bfn s j)):
   w2 f (Zd n rp shTT) NN R_bfn (Zo shTT salt gens aut Rtt NN FL HT PT):=by
 intro s zs_b h;unfold Zo at h;simp only [v5,kg] at h
 split at h;· cases h
 . rename_i hne_b
   have ai:=y3 (Bool.eq_false_iff.2 hne_b)
   set j:=q85 NN FL HT s (q75 salt (q186 gens (Ze n zs_b)))
   have hj:j < NN s:=j8 NN FL HT s _ ai
   set aidx:=shiftRight (q192 (PT s) j) 23
   obtain ⟨π1,hb1,hf1,hori⟩:=q152 gens hgens zs_b
   obtain ⟨π2,hb2,hf2,hmg⟩:=yk (haut aidx) (R_bfn s j)
   rw [hRtt,hmg] at h
   have dL:=(zv _ _).1 (hori.symm.trans (y5 _ _ h))
   obtain ⟨π2_inv,hleft,hright⟩:=Function.bijective_iff_has_inverse.1 hb2
   have dc:Function.Bijective π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,hright,hleft⟩
   have dd:∀ x,f (π2_inv x)=f x:=fun x=>by have:=hf2 (π2_inv x);rw [hright x] at this;exact this.symm
   refine ⟨j,hj,π1 ∘ π2_inv,hb1.comp dc,fun x=>by simp [hf1,dd],?_⟩
   have cq:=dL.map (fun p:BFn n × Nat=>((fun x=>p.1 (π2_inv x)),p.2))
   have fZ:(((R_bfn s j).map fun p=>((fun x=>p.1 (π2 x)),p.2)).map fun p=>((fun x=>p.1 (π2_inv x)),p.2))=R_bfn s j:=by
     rw [lMMp]
     have gF:((fun p:BFn n × Nat=>((fun x=>p.1 (π2_inv x)),p.2)) ∘ fun p:BFn n × Nat=>((fun x=>p.1 (π2 x)),p.2))=id:=by
       funext ⟨g,tg⟩;simp only [fCD,id];congr 1;funext x;exact congrArg g (hright x)
     rw [gF,List.map_id]
   rw [fZ] at cq
   simpa [lMMp,fCD] using cq
lemma span_sound (P:Nat->Bb) (len start:Nat) (h:span P len start=true):
   ∀ i,start<=i->i < start+len->P i=true:=by
 induction len generalizing start with
 | zero=>intro i h1 h2;omega
 | succ m ih=>
   simp only [span,bAT] at h;intro i h1 h2
   by_cases aF:i=start
   . subst aF;exact h.1
   . exact ih (start+1) h.2 i (by omega) (by omega)
lemma q179 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (cap:Nat) (hcap:cap<=11) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->Ll (BFn n × Nat)) (R:Nat->Nat->Ll (Nat × Nat))
   (hR:∀ s j,R s j=eW rp c (R_bfn s j))
   (hTags:∀ s j,Zb (R_bfn s j))
   (findFn:Nat->Ll (Nat × Nat)->Bb)
   (hFind:w2 f (aR n rp c) NN R_bfn findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn R s i=true):
   ∀ s ≤ cap,∀ i < NN s,
     ¬ TR f s (R_bfn s i):=by
 intro s;induction s with
 | zero=>
   intro _ i hi aU;have hb:=hBar 0 (nZL cap) i hi;obtain ⟨tg,aF⟩:=aU.inv_zero
   simp only [bar,hR,aF,encWs,lMC,List.map_nil,hc.goalv_eq,q0] at hb;cases hb
 | succ s ih=>
   intro hs i hi aU
   have fb:=ih (by omega)
   have hb:=hBar (s+1) hs i hi
   simp only [bar,v8] at hb
   have bC:Zp c s (R (s+1) i)
       (fun zs=> !(findFn s zs)&&(Nat.beq s 0||Zi c (Nat.sub s 1) zs))=false:=by simpa using hb
   have cE:Zp c s (eW rp c (R_bfn (s+1) i))
       (fun zs=> !(findFn s zs)&&(Nat.beq s 0||Zi c (Nat.sub s 1) zs))=true:=by
     apply q17 hc (by omega:s<=10) (hTags (s+1) i) aU
     intro zs_b hzt htr_z
     have gL:findFn s (eW rp c zs_b)=false:=by
       cases hf:findFn s (eW rp c zs_b)
       . rfl
       . exfalso;obtain ⟨j,hj,π,hbij,hfix,aH⟩:=hFind s zs_b hf
         exact fb j hj (Zf.perm aH (wp π hbij hfix htr_z))
     simp only [gL,bNF,bTA]
     cases s with
     | zero=>rfl
     | succ s' =>
       simp only [q2 (Nat.succ_ne_zero s'),Bool.false_or]
       exact wj hc (by omega:s'<=10) hzt htr_z
   rw [hR,cE] at bC;cases bC
def Zh (n:Nat) (f:BFn n):Ll (Ll (Nat × Nat × Nat × Nat))->Ll (Ll (Nat × Nat))->Bb
 | [],[]=>true
 | sw::sws,ps::pss=>
   kq n ps&&(q163 n ps==sw)&&(ym sw (encTT n f)==encTT n f)&&Zh n f sws pss
 | _,_=>false
lemma ye (n:Nat) (f:BFn n) (gsw:Ll (Ll (Nat × Nat × Nat × Nat)))
   (gsp:Ll (Ll (Nat × Nat))) (h:Zh n f gsw gsp=true):
   ∀ sw ∈ gsw,vh f sw:=by
 induction gsw generalizing gsp with
 | nil=>intro _ hm;cases hm
 | cons sw sws ih=>
   cases gsp with
   | nil=>simp [Zh] at h
   | cons ps pss=>
     simp only [Zh,bAT,beq_iff_eq] at h
     obtain ⟨⟨⟨hv,hmk⟩,hfix⟩,hrest⟩:=h
     intro g hg;rcases List.mem_cons.1 hg with rfl | hg2
     . rw [← hmk] at hfix ⊢;exact kw f ps hv hfix
     . exact ih pss hrest g hg2
def checkAutFn (n:Nat) (f:BFn n) (aut:Nat->Ll (Nat × Nat × Nat × Nat)) (autp:Ll (Ll (Nat × Nat))):Bb:=
 (List.range autp.length).all fun i=>
   let ps:=autp.getD i []
   kq n ps&&(q163 n ps==aut i)&&(ym (aut i) (encTT n f)==encTT n f)
lemma q58 (n:Nat) (f:BFn n) (aut:Nat->Ll (Nat × Nat × Nat × Nat))
   (autp:Ll (Ll (Nat × Nat))) (h:checkAutFn n f aut autp=true) (hdef:∀ i ≥ autp.length,aut i=[]):
   ∀ i,vh f (aut i):=by
 intro i;by_cases hi:i < autp.length
 . have h1:=List.all_eq_true.1 h i (List.mem_range.2 hi)
   simp only [bAT,beq_iff_eq] at h1
   obtain ⟨⟨hv,hmk⟩,hfix⟩:=h1;rw [← hmk] at hfix ⊢;exact kw f (autp.getD i []) hv hfix
 . rw [hdef i (by omega)];exact q138 f
def w8 (n:Nat) (f:BFn n):Bb:=
 let t:=encTT n f;!(Nat.beq t 0)&&!(Nat.beq t (2 ^ (2 ^ n) - 1))
lemma ju (n:Nat) (f:BFn n) (h:w8 n f=true):
   ∃ y y':Ff n->Bb,f y≠f y':=by
 unfold w8 at h;simp only [bAT,bNT,zh] at h
 obtain ⟨dp,ez⟩:=h
 have fK:∃ r < 2 ^ n,f (q1 n r)=true:=by
   by_contra bb;push Not at bb;apply dp;apply nEQ;intro r
   rw [vr,nZT];split;exact Bool.eq_false_iff.2 (bb r ‹_›);rfl
 have fJ:∃ r < 2 ^ n,f (q1 n r)=false:=by
   by_contra bb;push Not at bb;apply ez;apply nEQ;intro r
   rw [vr,nTB];split
   . rename_i hr;have:f (q1 n r)=true:=by cases hf:f (q1 n r);exact absurd hf (bb r hr);rfl
     simp [hr,this]
   . rename_i hr;simp [hr]
 obtain ⟨r1,_,h1⟩:=fK;obtain ⟨r0,_,h0⟩:=fJ
 exact ⟨q1 n r1,q1 n r0,by rw [h1,h0];decide⟩
def q77 (n:Nat) (f:BFn n):Bb:=
 (List.finRange n).all fun v=>
   (List.range (2 ^ n)).any fun r=>let x:=q1 n r;f (update x v (!x v))!=f x
lemma q44 (n:Nat) (f:BFn n) (h:q77 n f=true):
   ∀ v:Ff n,∃ x:Ff n->Bb,f (update x v (!x v))≠f x:=by
 intro v;have h1:=List.all_eq_true.1 h v (List.mem_finRange v)
 obtain ⟨r,_,hr⟩:=List.any_eq_true.1 h1;exact ⟨q1 n r,bne_iff_ne.1 hr⟩
def q147 (c:Cfg) (findFn:Nat->Ll (Nat × Nat)->Bb) (xs:Ll (Nat × Nat)) (s0:Nat):Bb:=
 findFn s0 xs||!(Nat.beq s0 0||Zi c (Nat.sub s0 1) xs)
def Zk (n cap:Nat) (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (findFn:Nat->Ll (Nat × Nat)->Bb):Bb:=
 let rows:=aR n rp c
 let xs_b:=ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)
 Nat.ble cap 11&&w3 n f rp c&&w8 n f&&q77 n f&&
 ((List.finRange n).all fun i=>Nat.ble (initTags i) 3)&&
 (xs==encWs rows xs_b)&&(xstt==Ze n xs_b)&&
 ((List.range (cap+1)).all fun s0=>Nat.blt (Nat.add s0 1) n||q147 c findFn xs s0)
lemma prove_base {n cap:Nat} (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (NN PT:Nat->Nat) (findFn:Nat->Ll (Nat × Nat)->Bb)
   (hBase:Zk n cap f rp c initTags xs xstt findFn=true)
   (hFind:w2 f (aR n rp c) NN
     (RgenB cap (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)) PT) findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HasCircuitSize n f t->cap+1<=t:=by
 unfold Zk at hBase
 simp only [bAT,Nat.ble_eq,beq_iff_eq] at hBase
 rcases hBase with ⟨⟨⟨⟨⟨⟨⟨hcap,hcfg_b⟩,hnc_b⟩,hdep_b⟩,htags_b⟩,hxs⟩,hxstt⟩,hroots⟩
 have hc:=jn n f rp c hcfg_b
 have aG:=ju n f hnc_b
 have au:=q44 n f hdep_b
 set xs_b:Ll (BFn n × Nat):=ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)
 have cl:Zb xs_b:=fun p hp=>by
   rw [List.mem_ofFn] at hp;obtain ⟨i,rfl⟩:=hp
   exact Eq.mp Nat.ble_eq (List.all_eq_true.1 htags_b i (List.mem_finRange i))
 have bV:=zl n rp c.shTT
 have hR:∀ s j,Rgen c.all1v cap xs PT s j=eW rp c (RgenB cap xs_b PT s j):=fun s j=>by
   rw [hxs,hc.all1v_eq,← bV,q102]
 have ef:=q179 hc cap hcap NN (RgenB cap xs_b PT) (Rgen c.all1v cap xs PT) hR
   (fun s j=>q59 cap cl PT s j) findFn hFind hBar
 intro t hcirc;by_contra av;have am:t<=cap:=by omega
 obtain ⟨s0,fn,aU⟩:=q88 f cap initTags aG au htag t am hcirc
 have ee:=List.all_eq_true.1 hroots s0 (List.mem_range.2 (by omega))
 simp only [bOT] at ee
 rcases ee with hlen_small | hchk
 . have gr:s0+1 < n:=by simpa [Nat.blt_eq,v8] using hlen_small
   have fw:n<=s0+1:=by simpa using aU.len_le
   omega
 . unfold q147 at hchk;simp only [bOT] at hchk
   rcases hchk with hfound | hkill
   . rw [hxs] at hfound;obtain ⟨j,hj,π,hbij,hfix,aH⟩:=hFind s0 xs_b hfound
     exact ef s0 fn j hj (Zf.perm aH (wp π hbij hfix aU))
   . simp only [bNT,Bool.or_eq_false_iff,zh] at hkill
     obtain ⟨hs0_nz,hinl_f⟩:=hkill
     cases s0 with
     | zero=>exact hs0_nz rfl
     | succ s' =>
       rw [hxs] at hinl_f;have eq:=wj hc (by omega:s'<=10) cl aU
       change Zi c s' (eW rp c xs_b)=false at hinl_f
       rw [eq] at hinl_f;cases hinl_f
lemma Rgen_encTTWs_eq {n all1tt cap:Nat} (bb:all1tt=2 ^ 2 ^ n - 1)
   (xs_b:Ll (BFn n × Nat)) (xstt:Ll (Nat × Nat)) (hxs:xstt=Ze n xs_b)
   (PT:Nat->Nat) (s j:Nat):
   Rgen all1tt cap xstt PT s j=Ze n (RgenB cap xs_b PT s j):=by
 rw [bb,hxs];exact q150 cap xs_b PT s j
lemma span_all_sound {P:Nat->Nat->Bb} {cap:Nat} {NN:Nat->Nat}
   (h:(List.range (cap+1)).all (fun s=>span (P s) (NN s) 0)=true):
   ∀ s ≤ cap,∀ i < NN s,P s i=true:=fun s hs i hi=>
 span_sound (P s) (NN s) 0 (List.all_eq_true.1 h s (List.mem_range.2 (by omega))) i (nZL _) (by omega)
lemma fun_eq_of_encTT {n:Nat} (f g:BFn n) (h:Nat.beq (encTT n f) (encTT n g)=true):f=g:=
 yc (Eq.mp Nat.beq_eq h)
lemma prove_base1 {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (NN FL HT PT:Nat->Nat)
   (bb:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Ze n (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)))
   (hBase:Zk n cap f rp c initTags xs xstt
     (Zr c.shTT salt (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Zr c.shTT salt (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HasCircuitSize n f t->cap+1<=t:=
 prove_base f rp c initTags xs xstt NN PT _ hBase
   (q87 f rp c.shTT salt NN FL HT _ _ (Rgen_encTTWs_eq bb _ xstt hxstt PT)) hBar htag
lemma prove_base2 {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (g0:Ll (Nat × Nat × Nat × Nat)) (g0p:Ll (Nat × Nat))
   (NN FL HT PT:Nat->Nat)
   (bb:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Ze n (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)))
   (hg0:Zh n f [g0] [g0p]=true)
   (hBase:Zk n cap f rp c initTags xs xstt
     (Zq c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Zq c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HasCircuitSize n f t->cap+1<=t:=
 prove_base f rp c initTags xs xstt NN PT _ hBase
   (q86 f rp c.shTT salt g0 (ye n f [g0] [g0p] hg0 g0 (by simp))
     NN FL HT _ _ (Rgen_encTTWs_eq bb _ xstt hxstt PT)) hBar htag
lemma prove_basePath {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (gsw path:Ll (Ll (Nat × Nat × Nat × Nat))) (gsp:Ll (Ll (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (bb:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Ze n (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)))
   (cy:Zh n f gsw gsp=true)
   (ad:path.all (fun g=>gsw.contains g)=true)
   (hBase:Zk n cap f rp c initTags xs xstt
     (Zl c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Zl c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HasCircuitSize n f t->cap+1<=t:=by
 have hg:=ye n f gsw gsp cy
 have hp:∀ g ∈ path,vh f g:=fun g hgp=>
   hg g (List.contains_iff_mem.1 (List.all_eq_true.1 ad g hgp))
 exact prove_base f rp c initTags xs xstt NN PT _ hBase
   (q37 f rp c.shTT salt path hp NN FL HT _ _ (Rgen_encTTWs_eq bb _ xstt hxstt PT)) hBar htag
lemma prove_baseGen {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Ff n->Nat)
   (xs xstt:Ll (Nat × Nat)) (gsw:Ll (Ll (Nat × Nat × Nat × Nat))) (gsp:Ll (Ll (Nat × Nat)))
   (aut:Nat->Ll (Nat × Nat × Nat × Nat)) (autp:Ll (Ll (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (bb:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Ze n (ofFn fun i:Ff n=>((fun x:Ff n->Bb=>x i),initTags i)))
   (cy:Zh n f gsw gsp=true)
   (haut:checkAutFn n f aut autp=true)
   (hdef:∀ i ≥ autp.length,aut i=[])
   (hBase:Zk n cap f rp c initTags xs xstt
     (Zo c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Zo c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Ff n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize n (fun x=>f (update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HasCircuitSize n f t->cap+1<=t:=
 prove_base f rp c initTags xs xstt NN PT _ hBase
   (q55 f rp c.shTT salt gsw (ye n f gsw gsp cy)
     aut (q58 n f aut autp haut hdef) NN FL HT PT _ _ (Rgen_encTTWs_eq bb _ xstt hxstt PT)) hBar htag
structure Zj where
 k:Nat
 E:Ll (Ff k × Ff k)
 lb:Nat
def Zm (bs:Ll Zj):Prop:=
 ∀ b ∈ bs,∀ s:Nat,HasCircuitSize b.k (gfn [] b.E) s->b.lb<=s
def q61 {n:Nat}:Ll (Ff n)->Bb
 | []=>true
 | a::t=> !t.contains a&&q61 t
lemma q83 {n:Nat} (l:Ll (Ff n)) (h:q61 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a t ih=>
   simp only [q61,bAT,bNT] at h
   exact List.nodup_cons.2 ⟨by simpa [List.contains_eq_mem] using h.1,ih h.2⟩
inductive GTree (n:Nat) where
 | emp
 | base (idx:Nat) (π:Ll Nat)
 | f0 (p:Ff n) (t:GTree n)
 | f1 (p:Ff n) (t:GTree n)
 | b2 (p:Ff n) (t0 t1:GTree n)
def Zg (bs:Ll Zj) (n:Nat)
   (A:Ll (Ff (n+1))) (E:Ll (Ff (n+1) × Ff (n+1))) (req:Nat):GTree (n+1)->Bb
 | GTree.emp=>E.isEmpty&&q61 A&&Nat.ble req (A.length - 1)
 | GTree.base idx π=>
   match bs[idx]? with
   | none=>false
   | some b=>
     if h:0 < b.k then
       A.isEmpty&&Nat.ble req b.lb&&
       Zt E b.E (fun i=>⟨π.getD i.1 0 % b.k,Nat.mod_lt _ h⟩)
     else false
 | GTree.f0 p t=>
   let A':=fix0A A p;let E':=fix0E E p
   Zn A E p&&(!A'.isEmpty||!E'.isEmpty)&&Zg bs n A' E' (req - 1) t
 | GTree.f1 p t=>
   let A':=fix1A A E p;let E':=fix1E A E p
   Zn A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2)&&
     (!A'.isEmpty||!E'.isEmpty)&&Zg bs n A' E' (req - 1) t
 | GTree.b2 p t0 t1=>
   let A0:=fix0A A p;let E0:=fix0E E p
   let A1:=fix1A A E p;let E1:=fix1E A E p
   Zn A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2)&&
     (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty)&&
     Zg bs n A0 E0 (req - 2) t0&&Zg bs n A1 E1 (req - 2) t1
lemma checkGTree_sound (bs:Ll Zj) (hbs:Zm bs) {n:Nat}
   (t:GTree (n+1)) (A:Ll (Ff (n+1))) (E:Ll (Ff (n+1) × Ff (n+1))) (req:Nat)
   (h:Zg bs n A E req t=true):
   ∀ s:Nat,HasCircuitSize (n+1) (gfn A E) s->req<=s:=by
 induction t generalizing A E req with
 | emp=>
   simp only [Zg,bAT,List.isEmpty_iff] at h
   rcases h with ⟨⟨rfl,cN⟩,am⟩
   intro s hs;have h1:=q176 A (q83 A cN) s hs
   have h2:req<=A.length - 1:=Eq.mp Nat.ble_eq am;omega
 | base idx π=>
   unfold Zg at h
   cases hb:bs[idx]? with
   | none=>rw [hb] at h;cases h
   | some b=>
     rw [hb] at h;dsimp only at h
     split at h
     . rename_i hk
       simp only [bAT,List.isEmpty_iff] at h
       rcases h with ⟨⟨rfl,am⟩,hiso⟩
       have eP:b ∈ bs:=List.mem_of_getElem? hb
       intro s hs
       have h1:=q191 E b.E (fun i=>⟨π.getD i.1 0 % b.k,Nat.mod_lt _ hk⟩) hiso (hbs b eP) s hs
       have h2:req<=b.lb:=Eq.mp Nat.ble_eq am;omega
     . cases h
 | f0 p t ih=>
   simp only [Zg,bAT] at h
   rcases h with ⟨⟨au,aG⟩,ad⟩
   intro s hs;have h1:=q190 A E p (fix0A A p) (fix0E E p) (req - 1) au rfl rfl aG (ih _ _ _ ad) s hs;omega
 | f1 p t ih=>
   simp only [Zg,bAT] at h
   rcases h with ⟨⟨⟨⟨au,hpA⟩,aA⟩,aG⟩,ad⟩
   intro s hs;have h1:=q189 A E p (fix1A A E p) (fix1E A E p) (req - 1) au hpA aA rfl rfl aG (ih _ _ _ ad) s hs;omega
 | b2 p t0 t1 ih0 ih1=>
   simp only [Zg,bAT] at h
   rcases h with ⟨⟨⟨⟨⟨⟨au,hpA⟩,aA⟩,hnc0⟩,hnc1⟩,hsub0⟩,hsub1⟩
   intro s hs
   have h1:=q155 A E p (fix0A A p) (fix0E E p) (fix1A A E p) (fix1E A E p) (req - 2)
     au hpA aA rfl rfl rfl rfl hnc0 hnc1 (ih0 _ _ _ hsub0) (ih1 _ _ _ hsub1) s hs;omega
def checkTags (bs:Ll Zj) (n cap:Nat) (E:Ll (Ff (n+1) × Ff (n+1)))
   (initTags:Ff (n+1)->Nat) (trees:Ll (GTree (n+1))):Bb:=
 (List.finRange (n+1)).all fun v=>
   let tg:=initTags v
   let E0:=fix0E E v
   let tr:=trees.getD v.1 GTree.emp
   Nat.beq tg 0||
   (Nat.beq tg 1&&!E0.isEmpty&&Zg bs n [] E0 (cap - 1) tr)||
   (Nat.beq tg 3&&!E0.isEmpty&&Zg bs n [] E0 (cap - 2) tr)
lemma checkTags_sound (bs:Ll Zj) (hbs:Zm bs) {n cap:Nat}
   (f:BFn (n+1)) (E:Ll (Ff (n+1) × Ff (n+1))) (initTags:Ff (n+1)->Nat)
   (trees:Ll (GTree (n+1)))
   (hf:Nat.beq (encTT (n+1) f) (encTT (n+1) (gfn [] E))=true)
   (h:checkTags bs n cap E initTags trees=true):
   ∀ v:Ff (n+1),initTags v=0 \/
     (initTags v=1/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize (n+1) (fun x=>f (update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (update x v false)≠f (update y v false))/\
       ∀ s',HasCircuitSize (n+1) (fun x=>f (update x v false)) s'->cap - 2<=s'):=by
 have dI:f=gfn [] E:=fun_eq_of_encTT _ _ hf
 intro v
 have hv:=List.all_eq_true.1 h v (List.mem_finRange v)
 simp only [bOT,bAT] at hv
 rcases hv with (h0 | ⟨⟨h1,aG⟩,aU⟩) | ⟨⟨h3,aG⟩,aU⟩
 . exact Or.inl (Eq.mp Nat.beq_eq h0)
 . refine Or.inr (Or.inl ⟨Eq.mp Nat.beq_eq h1,?_,?_⟩)
   . have aS:(fun x=>f (update x v false))=gfn [] (fix0E E v):=by
       rw [dI];exact zo [] E v
     obtain ⟨x,y,ct⟩:=q99 [] (fix0E E v) (by simp [aG])
     exact ⟨x,y,by simpa [congrFun aS] using ct⟩
   . intro s' hs'
     have aS:(fun x=>f (update x v false))=gfn [] (fix0E E v):=by
       rw [dI];exact zo [] E v
     rw [aS] at hs';exact checkGTree_sound bs hbs _ [] (fix0E E v) (cap - 1) aU s' hs'
 . refine Or.inr (Or.inr ⟨Eq.mp Nat.beq_eq h3,?_,?_⟩)
   . have aS:(fun x=>f (update x v false))=gfn [] (fix0E E v):=by
       rw [dI];exact zo [] E v
     obtain ⟨x,y,ct⟩:=q99 [] (fix0E E v) (by simp [aG])
     exact ⟨x,y,by simpa [congrFun aS] using ct⟩
   . intro s' hs'
     have aS:(fun x=>f (update x v false))=gfn [] (fix0E E v):=by
       rw [dI];exact zo [] E v
     rw [aS] at hs';exact checkGTree_sound bs hbs _ [] (fix0E E v) (cap - 2) aU s' hs'
lemma baseTable_cons (b:Zj) (bs:Ll Zj)
   (hb:∀ s:Nat,HasCircuitSize b.k (gfn [] b.E) s->b.lb<=s)
   (hbs:Zm bs):Zm (b::bs):=fun x hx=>by
 rcases List.mem_cons.1 hx with rfl | eM;exact hb;exact hbs x eM
def a1t3:=0xff
def a1t5:=0xffffffff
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
def sw2:Nat×Nat×Nat×Nat:=(4,0xf000f00,0xf000f0,0xf00ff00f)
def sw3:Nat×Nat×Nat×Nat:=(14,0x33330000,0xcccc,0xcccc3333)
def sw4:Nat×Nat×Nat×Nat:=(12,0xf0f0000,0xf0f0,0xf0f00f0f)
def sw5:Nat×Nat×Nat×Nat:=(1,0x44444444,0x22222222,0x99999999)
def sw11:Nat×Nat×Nat×Nat:=(8,0xff000000ff0000,0xff000000ff00,0xff0000ffff0000ff)
def sw12:Nat×Nat×Nat×Nat:=(1,0x4444444444444444,0x2222222222222222,0x9999999999999999)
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
def mk33:=0x3fffffffffffffffffffffffff
def mk34:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk35:=0xffffffffffffffffffffff
def mk36:=0x1041
def mk37:=0x2082
def mk38:=0x1d75d
def mk39:=0x20820
def mk48:=0x1041041041041041041041041
def mk49:=0x1d75d75d75d75d75d75d75d75d
def mk50:=0x20820820820820820820820820
def mk59:=0x7fffffffffffffffffffffffffffffffffff
def mk68:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk69:=0x41041041041041
def mk70:=0x82082082082082
def mk71:=0x75d75d75d75d75d
def mk72:=0x820820820820820
def E0:Ll (Ff 3×Ff 3):=[(0,1),(0,2),(1,2)]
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
def g0_0:=[sw0]
def g0_1:=[sw1]
def gs0:=[g0_0,g0_1]
def pa0:=[g0_0,g0_1,g0_0,g0_1,g0_0]
lemma b0_ok:(List.range 4).all (fun s=>span ((bar c0 (Zl c0.shTT mk0 pa0 (Rgen a1t3 3 xt0 P0) N0 L0 H0) (Rgen c0.all1v 3 x0 P0)) s) (N0 s) 0)=true:=by decide +kernel
lemma lb0:∀ t,HasCircuitSize 3 f0 t->4<=t:=prove_basePath f0 r0 mk0 c0 (fun _=>0) x0 xt0 gs0 pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (span_all_sound b0_ok) (fun _=>Or.inl rfl)
def E1:Ll (Ff 5×Ff 5):=[(0,1),(0,4),(1,2),(2,3),(3,4)]
abbrev f1:=gfn [] E1
def r1:=0x404a162a0c8080a446180404a110c0c404246030c20045180644282123018622606060644c0c0c0c8981818191303030322606060668c982a44e1a30346161c346062c2c3860654991160ca142850a122448912142850a142448912242850a1428a1220281284880508485091008a090a100942440502
def x1:=[(0xaaaaaaaa4cc5404ea8c6318ac446fc0007feb111a0,0),(0xcccccccc9408ca29318c631c119fac1ff80104640b,0),(0xf0f0f0f038a293025318c630a7fb43e0003e2982d0,0),(0xff00ff0001302530c6318c673ee40800ffc1c03902,0),(0xffff00003a530c940c6318c7f90873ff00000e421c,0)]
def xt1:=[(0xaaaaaaaa,0),(0xcccccccc,0),(0xf0f0f0f0,0),(0xff00ff00,0),(0xffff0000,0)]
def c1:Cfg:=⟨50,100,130,136,mk8,0xffeaf8c81c71c71c7ffffffffffffc000000000000,mk9,mk10,mk11,mk12,mk13,mk4,mk7,mk5,mk6⟩
def N1:Nat->Nat
 | 5=>1
 | 6=>1
 | _=>0
def L1:Nat->Nat
 | 5=>0
 | 6=>0
 | _=>0
def H1:Nat->Nat
 | 5=>0x6ed0be
 | 6=>0x6ed0be
 | _=>0
def P1:Nat->Nat
 | 5=>0x0
 | 6=>0x0
 | _=>0
def gs1:=[[sw2,sw3],[sw4,sw5]]
def au1:Nat->Ll (Nat×Nat×Nat×Nat)
 | 0=>[]
 | _=>[]
def ap1:Ll (Ll (Nat×Nat)):=[[]]
lemma b1_ok:(List.range 7).all (fun s=>span ((bar c1 (Zo c1.shTT mk0 gs1 au1 (Rgen a1t5 6 xt1 P1) N1 L1 H1 P1) (Rgen c1.all1v 6 x1 P1)) s) (N1 s) 0)=true:=by decide +kernel
lemma lb1:∀ t,HasCircuitSize 5 f1 t->7<=t:=prove_baseGen f1 r1 mk0 c1 (fun _=>0) x1 xt1 gs1 [[(2,3),(1,4)],[(2,4),(0,1)]] au1 ap1 N1 L1 H1 P1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases exists_eq_add_of_le (show 1<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (span_all_sound b1_ok) (fun _=>Or.inl rfl)
def E6:Ll (Ff 6×Ff 6):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]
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
lemma b6_ok:(List.range 9).all (fun s=>span ((bar c6 (Zq c6.shTT mk0 g6 (Rgen a1t6 8 xt6 P6) N6 L6 H6) (Rgen c6.all1v 8 x6 P6)) s) (N6 s) 0)=true:=by decide +kernel
lemma lb6:∀ t,HasCircuitSize 6 f6 t->9<=t:=prove_base2 f6 r6 mk0 c6 (fun _=>0) x6 xt6 g6 [(3,4),(0,1)] N6 L6 H6 P6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (span_all_sound b6_ok) (fun _=>Or.inl rfl)
def bsCore:Ll Zj:=[⟨3,E0,4⟩,⟨5,E1,7⟩,⟨6,E6,9⟩]
lemma hCore:Zm bsCore:=(baseTable_cons _ _ lb0 (baseTable_cons _ _ lb1 (baseTable_cons _ _ lb6 (fun _ h=>by cases h))))
def E12:Ll (Ff 7×Ff 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(3,6),(4,5)]
def f12:BFn 7:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 3&&x 6)||(x 4&&x 5)
def r12:=0x88061460614101489928344852264a0c1013068c83404052a34c0202021418640208b132a02010418185100522c4a2480248d131240208b012a1084441818544052060a0d20144181852228c12120c20202141861406148062488ca9202891804506061501014a093022090b0064a121c81828348090850619208a9218283046a480a26201841818528092300c4984850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0ee58992a474e3c1e3868c582c54a3a72e3c293464c581a25b3569d172cd8992a4c858a94a83227365ab1a2a64a547060b9b1d6a74a3434c8cf1a2c4c90e0c0f2e3ab161a54674c951a2c4850793264c993264c98b162c58b162c5870e1c3870e1c352a54a952a54a9468d1a3468d1a270e1c3870e1c382850a142850a1470c0c1422a51a070c14224060a1193161c1092224280502c98b0e0a94684485060244485011038b0d185051212228101c986a51a1120a44270c142240604039315489092223860a0c1420202
def x12:=[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa4d34d300e3934c02a34d38ce4e34c0a933804d3001c1c1c1c1c1c1c0840841222daca9447fff80007f807f800001081082445b5952888000,0),(0xcccccccccccccccccccccccccccccccc3a596539300e01300e94e553a8038a4e54c000e4c64646464646464400929a0442537fffd284807f800000007f880125340884a600002509,0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f094e38002502538e0153a502501a94000e9682a5a82828282828282a92921044883ffd2a9ad597f80007f807f8052524208910000a5535ab2,3),(0xff00ff00ff00ff00ff00ff00ff00ff0000000e3804c09404c0000680955a0c0000159400191919191919193e31c017fffc020031006e00000000007ffffc638020000004006200dc,0),(0xffff0000ffff0000ffff0000ffff000000000e4c0380025300000b0002801394000ae0096424242424242431fe3ff87008841c3e08700000007fffff8063fc0000e01108387c10e0,3),(0xffffffff00000000ffffffff0000000000ef8094094038e968a28000000025318a2300032828282828282801fffde780f31860c031807fffff8000000000007bcf01e630c1806300,3),(0xffffffffffffffff0000000000000000b0000000000000000000000030c00002800c3280101010101010103fc03e07ff03e07f003e007fffffffff800003807c0ffe07c0fe007c00,1)]
def xt12:=[(tv6,0),(tv7,0),(tv8,3),(tv9,0),(tv10,3),(tv11,3),(tv12,1)]
def c12:Cfg:=⟨143,286,388,448,mk68,0xffffffe8ffecffe8ffffffe8eeeceae81c71c71c71c71c71c71c71c71c71c71c71c71c71ffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000,mk59,mk33,mk48,mk49,mk50,mk69,mk70,mk71,mk72⟩
def N12:Nat->Nat
 | 5=>1
 | 6=>14
 | 7=>62
 | 8=>185
 | 9=>30
 | 10=>1
 | _=>0
def L12:Nat->Nat
 | 5=>0
 | 6=>4
 | 7=>6
 | 8=>8
 | 9=>5
 | 10=>0
 | _=>0
def H12:Nat->Nat
 | 5=>0xabbcf4
 | 6=>0xfd9644ee0520ec3af6b8f06bb1c310961b578dd4be8b46ef5c6eed55edfd398e2e3566be1db5880c21de
 | 7=>0xea85b8ea4027dd9b21d8badfd87400d63ce8d42c6dd17089cec13acc90dbcafdd7c842e0c615b3bd0202b82e8aaf909eae483da3908c9d60bf9535d293b7f08ff8168f18c587ff2b7deb467c13767bd65a7a8bab79253773df616bd79268deb867f68c644e2d6314315c6eed5bef72547c6e4b87c14a7bcb43e1cd3fde703b62eb3aea473a3df8353cfb3188722d19e12c43922687f623ec91223f3f1f454319a49a17f8d814444f12a39312a1d11234420b600109cd9e046e43
 | 8=>0xfd37a4fbcbdffb7fb6f9dddbf8acdef62538f59073f4144af270aff20ddaf10b1deeb900eb2050ea841eea4027ea2f7eea0ca4e817c4e7c76ee6b6e2e62416e6167ee2148fe0c41adf7d9cdee409deb6abde25c4dc2b13dbfe4cdb2f80db2421da840dda6e41d97758d88031d51216d4ff0fd458cad33db8d18d10d17089d160f1d05bb1d04610cf82facf0a82cea0e8ce82edcdcd3ecbfe65cac509c9dca2c71080c66292c49434c45b10c378ccc3718ac30567c2e63bc19e5bbe5cbabdf320ba490aba3e97b9b4b4b865feb82e8ab6a424b6002bb5df20b35495b1eca7afa00cae483daa0651a8afaba70c53a6febba3f93da34f68a2a034a065d99fef519e14f19d8b649bbd4d9744e893932a91ecaa8db26e8ae37788e66888c23287f4ba87945184403183ce7881440880832b7ffb537d6ff77c11e27aed3b79bb6e785eed77d11575775d741c8c73333a72d17c6c93646c8d496c47216b7da86a72b26a5d296a0c0f65b7c564df9961f8dc610fc060e43a5f62d15efd095d5b375a4104586e49585f78568c7b5604c9547c6e50827d500b4a4fae134f733f4e2b974cdecb4cac034c05fa475df44637d34590cc437f47422c4540fdd540cc3e3fcabe3dc85d3d72f839df8c37af9137325b36157f353cfb35130d318872304f372687f625ab6a2469812271e121f2431fe0891ef2a71bebe51b03ca188cb7159dfa157d0f14444f13d51013aced13a228136ba30e7a390d39eb0b19370a93f30a8a4309bb22097d9f057a55031c98
 | 9=>0xf270afe3f118db2f80d9e775c71080c38c44c2e63bbfbd01baa831ba3e97b6002bafa00caa1aa3a9bc56a651c89e1055872eee84403179bb6e785d59781fd6741c8c5d5b37568c7b42dea63fcabe3e12a0353cfb31887205aeb5
 | 10=>0x318872
 | _=>0
def P12:Nat->Nat
 | 5=>0x3075
 | 6=>0x509d0000684a000064510000682b0000ac7a000068230000943d0000683b0000b4750000489d00000c76000068730000685300008c51
 | 7=>0x2609d0001f0760000649b0001e43d000260d10000649a0002242d000268d10001f855000224d10002a89b00004cc90002503d000218550001dcd900009451000090c90001b4820000649900006453000158550002a8530002389d0002a83a00014cd10000f8cd0000d0760002a839000298c30001b4760001e83d000264c9000104560000643b00011c2d0001b4750000b0550000d8d90000b02d00026cc900016c3d0001b44a000088d10000647a0000642b00006c9b000000000000647300025451000074560002a83b00028c9b00017c5100000c550000e4cd0000d89d00003026000154c3000034a90000882d0002a8730002a82b
 | 8=>0x89c0000103e0000007600003c9a0000207a000074d30000585200004c56000004400000200100004c3b00001cfb0000604a0000702e00005c7600004ccb000054620000603e0000745100001caa00007471000074990000183e0000589a000074c900006cd30000189f0000205600000c3e00006ca20000043c000010760000549a000018010000143e0000583e000058820000705200001c010000543e00004c7100006cd10000104a0000608200000c4a000020720000548200001ca20000503e0000540100005494000064db00000802000004080000740100005c40000060a2000028720000084c0000209a000004c300004c9a00000864000008bc0000642a0000048c00004cd300000056000050d9000034720000042800006062000048a30000082c00000407000010c90000086800007453000074730000749b00005c020000203d0000204a000074cb0000209400002052000020620000285600001862000014560000489b0000287a000034d300000c6200004c99000030a300004c5300000403000074fb0000743900001062000054a2000034d10000086c000008010000040100001c9d000020d30000085800000424000020420000643e00004c3900006cfb00005c78000018aa0000246200000c560000649a00004cc90000643a000010cb000008940000705600005c3c00003c3a0000046c000008ac000064fb00006c010000047c00004c73000018d9000028a20000349a00001482000060760000642e00006c4a0000608c000054fb00004cfb00006c3e00004c01000010d30000743b000048c30000283e000004740000003e000024a200006c7200003cfb0000243e000014760000049b000010820000000000005c2c0000085600001876000068560000683e00005c01000028010000749a00000830000014a2000034fb000030c30000689e0000189d000064c900000c72000050010000547200001c3e00004c9b00002cc300006c6200001c56000028fb000024fb000020fb00004c51
 | 9=>0x40000000040000003c000000940000000800000054000000c300000034000000440000008c0000002800000007000000050000000b00000048000000090000000200000003000000010000004c0000005c000000240000006c0000007c00000064000000740000002c0000009b0000000000000084
 | 10=>0x0
 | _=>0
def tg12:Ff 7->Nat | 0=>0 | 1=>0 | 2=>3 | 3=>0 | 4=>3 | 5=>3 | 6=>1
lemma b12_ok:(List.range 11).all (fun s=>span ((bar c12 (Zr c12.shTT mk0 (Rgen a1t7 10 xt12 P12) N12 L12 H12) (Rgen c12.all1v 10 x12 P12)) s) (N12 s) 0)=true:=by decide +kernel
lemma lb12:∀ t,HasCircuitSize 7 f12 t->11<=t:=prove_base1 f12 r12 mk0 c12 tg12 x12 xt12 N12 L12 H12 P12 rfl (by decide +kernel) (by decide +kernel) (span_all_sound b12_ok) (checkTags_sound bsCore hCore f12 E12 tg12 [.emp,.emp,.f0 6 (.base 1 [0,1,0,4,2,3]),.emp,.f0 5 (.b2 6 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))),.f0 4 (.b2 6 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))),.base 2 [0,1,2,3,4,5]] (by decide +kernel) (by decide))
end PEqualNP.Outside.L_meta_136254.Core

namespace PEqualNP.Outside.L_meta_136254
open PEqualNP.MetaComplexity
abbrev Bb:=Bool
abbrev Ff:=Fin
abbrev Ll:=List
abbrev Lg:=Ll PEqualNP.CircuitLowerBounds.Gate
abbrev Lb:=Ll Bb
open Function (update update_comp_equiv update_of_ne)
open Nat (land shiftRight shiftLeft testBit_eq_decide_div_mod_eq testBit_shiftLeft exists_eq_add_of_le)
open List (ofFn getD_eq_default getD_eq_getElem mem_cons_of_mem map_congr_left)
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Shannon.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
def Zu (gs:Lg) (w:Lb):Lb:=
  gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
theorem wiresFrom_append (gs gs' : Lg) (w:Lb):
    Zu (gs++gs') w=Zu gs' (Zu gs w):=by
  simp [Zu,List.foldl_append]
theorem wiresFrom_prefix (gs:Lg): ∀ w:Lb,
    ∃ t:Lb,Zu gs w=w++t ∧ t.length=gs.length:=by
  induction gs with
  | nil=>intro w;exact ⟨[],by simp [Zu],rfl⟩
  | cons g gs ih=>
    intro w
    obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false) :: t,?_,by simp [hl]⟩
    have:Zu (g :: gs) w
        = Zu gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
    rw [this,ht];simp
theorem length_wiresFrom (gs:Lg) (w:Lb):
    (Zu gs w).length=w.length+gs.length:=by
  obtain ⟨t,ht,hl⟩:=wiresFrom_prefix gs w
  rw [ht];simp [hl]
theorem getD_wiresFrom (gs:Lg) (w:Lb) (i:ℕ) (h:i < w.length):
    (Zu gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩:=wiresFrom_prefix gs w
  rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}: Set GateOp) ∧ g.inputs.length ≤ 2
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Support.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
variable {n:ℕ}
theorem getD_snoc_ne {α:Type} (L:Ll α) (S d:α) (j:ℕ) (h:j ≠ L.length):
    (L++[S]).getD j d=L.getD j d:=by
  by_cases hj:j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [getD_eq_default _ _ (by simp;omega),getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α:Type} (L:Ll α) (S d:α):(L++[S]).getD L.length d=S:=by
  simp
def ZG (L:Ll (Finset (Ff n))) (g:Gate):Finset (Ff n):=
  (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
theorem mem_foldr_union (l:Ll ℕ) (F:ℕ → Finset (Ff n)) (i:Ff n):
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=>simp
  | cons b l ih=>simp [ih]
theorem mem_gateSupp (L:Ll (Finset (Ff n))) (g:Gate) (i:Ff n):
    i ∈ ZG L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅:=
  mem_foldr_union _ _ _
def Zy (gs:Lg) (L:Ll (Finset (Ff n))):Ll (Finset (Ff n)):=
  gs.foldl (fun L g=>L++[ZG L g]) L
def Zv (n:ℕ):Ll (Finset (Ff n)):=ofFn fun i:Ff n=>{i}
def Agree (x y:Ff n → Bb) (L:Ll (Finset (Ff n))) (w w' : Lb):Prop:=
  L.length=w.length ∧ w.length=w'.length ∧
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i) → w.getD j false=w'.getD j false
theorem agree_wiresFrom (x y:Ff n → Bb) (gs:Lg):
    ∀ (L:Ll (Finset (Ff n))) (w w' : Lb),Agree x y L w w' →
      Agree x y (Zy gs L) (Zu gs w) (Zu gs w'):=by
  induction gs with
  | nil=>intro L w w' h;exact h
  | cons g gs ih=>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:=h
    apply ih (L++[ZG L g])
      (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i=>w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2],?_⟩
    intro j hj
    by_cases aV:j=L.length
    · subst aV
      rw [getD_snoc_eq] at hj
      rw [h1,getD_snoc_eq,h2,getD_snoc_eq]
      congr 1
      apply map_congr_left
      intro a ha
      exact h3 a (fun i hi=>hj i ((mem_gateSupp L g i).2 ⟨a,ha,hi⟩))
    · rw [getD_snoc_ne _ _ _ _ aV] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega),getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj
theorem agree_inputs (x y:Ff n → Bb):
    Agree x y (Zv n) (ofFn x) (ofFn y):=by
  refine ⟨by simp [Zv],by simp,?_⟩
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [Zv,hjn])
    simp [hjn,hx]
  · rw [getD_eq_default _ _ (by simp;omega),getD_eq_default _ _ (by simp;omega)]
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Elim.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
def ZF (g:Gate):Gate:=
  match g.op with
  | GateOp.not=>⟨GateOp.not,g.inputs.take 1⟩
  | _=>g
theorem normGate_eval (g:Gate) (F:ℕ → Bb):
    (ZF g).op.eval ((ZF g).inputs.map F)=g.op.eval (g.inputs.map F):=by
  obtain ⟨op,inputs⟩:=g
  cases op <;> simp only [ZF]
  cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g ∧ (g.op=GateOp.not → g.inputs.length ≤ 1)
theorem normGate_nok (g:Gate) (h:Ok g):NOk (ZF g):=by
  obtain ⟨op,inputs⟩:=g
  obtain ⟨hop,ad⟩:=h
  rcases hop with h | h | h
  · have:op=GateOp.and:=h
    subst this;exact ⟨⟨Or.inl rfl,ad⟩,by simp [ZF]⟩
  · have:op=GateOp.or:=h
    subst this;exact ⟨⟨Or.inr (Or.inl rfl),ad⟩,by simp [ZF]⟩
  · have:op=GateOp.not:=h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _=> ?_⟩ <;> simp [ZF] <;> omega
theorem wiresFrom_norm (gs:Lg): ∀ w:Lb,
    Zu (gs.map ZF) w=Zu gs w:=by
  induction gs with
  | nil=>intro w;rfl
  | cons g gs ih=>
    intro w
    have s1:Zu ((g :: gs).map ZF) w=Zu (gs.map ZF)
        (w++[(ZF g).op.eval ((ZF g).inputs.map fun i=>w.getD i false)]):=rfl
    have s2:Zu (g :: gs) w
        = Zu gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
    rw [s1,s2,normGate_eval,ih]
inductive Stat:Type
  | const (c:Bb)
  | wire (j:ℕ)
def Stat.val (w:Lb):Stat → Bb
  | Stat.const c=>c
  | Stat.wire j=>w.getD j false
def Stat.Valid (m:ℕ):Stat → Prop
  | Stat.const _=>True
  | Stat.wire j=>j < m
def ZM (m:ℕ):Ll Stat → Option Gate × Stat
  | []=>(none,Stat.const true)
  | Stat.const c :: _=>(none,Stat.const (!c))
  | Stat.wire j :: _=>(some ⟨GateOp.not,[j]⟩,Stat.wire m)
def ZL (m:ℕ):Ll Stat → Option Gate × Stat
  | []=>(none,Stat.const true)
  | [Stat.const c]=>(none,Stat.const c)
  | [Stat.wire j]=>(none,Stat.wire j)
  | [Stat.const c,Stat.const d]=>(none,Stat.const (c&&d))
  | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.and,[j,k]⟩,Stat.wire m)
  | _=>(none,Stat.const false)
def ZO (m:ℕ):Ll Stat → Option Gate × Stat
  | []=>(none,Stat.const false)
  | [Stat.const c]=>(none,Stat.const c)
  | [Stat.wire j]=>(none,Stat.wire j)
  | [Stat.const c,Stat.const d]=>(none,Stat.const (c||d))
  | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.or,[j,k]⟩,Stat.wire m)
  | _=>(none,Stat.const false)
def Zz (op:GateOp) (m:ℕ) (ins:Ll Stat):Option Gate × Stat:=
  match op with
  | GateOp.and=>ZL m ins
  | GateOp.or=>ZO m ins
  | GateOp.not=>ZM m ins
  | _=>(none,Stat.const false)
theorem simplify_ok (op:GateOp) (m:ℕ) (ins:Ll Stat):
    ∀ g ∈ (Zz op m ins).1,Ok g:=by
  intro g hg
  cases op <;> simp only [Zz] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [ZL] at hg <;> (subst hg;simp [Ok])
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [ZO] at hg <;> (subst hg;simp [Ok])
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
      simp [ZM] at hg <;> (subst hg;simp [Ok])
  · simp at hg
  · simp at hg
theorem simplify_count (op:GateOp) (m:ℕ) (ins:Ll Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (ad:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (hc: ∃ c,Stat.const c ∈ ins):
    (Zz op m ins).1=none:=by
  obtain ⟨c,hc⟩:=hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [Zz,ZL]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [Zz,ZO]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [Zz,ZM]
theorem simplify_sound (op:GateOp) (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not)
    (w:Lb) (ins:Ll Stat) (ad:ins.length ≤ 2)
    (hv: ∀ s ∈ ins,s.Valid w.length):
    ((Zz op w.length ins).2).Valid (w.length+(Zz op w.length ins).1.toList.length) ∧
    ((Zz op w.length ins).2).val (Zu (Zz op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)):=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [Zz,ZL,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Zz,ZL,Stat.Valid,Stat.val,GateOp.eval,Zu]
    · cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
        simp_all [Zz,ZL,Stat.Valid,Stat.val,GateOp.eval,Zu]
    · simp at ad
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [Zz,ZO,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Zz,ZO,Stat.Valid,Stat.val,GateOp.eval,Zu]
    · cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
        simp_all [Zz,ZO,Stat.Valid,Stat.val,GateOp.eval,Zu]
    · simp at ad
  · rcases ins with _ | ⟨a,l⟩
    · simp [Zz,ZM,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Zz,ZM,Stat.Valid,Stat.val,GateOp.eval,Zu]
def Zw (n:ℕ) (acc:Ll Stat × Lg) (g:Gate):Ll Stat × Lg:=
  (acc.1++[(Zz g.op (n+acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2],
    acc.2++(Zz g.op (n+acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)
def elim (n:ℕ) (gs:Lg) (acc:Ll Stat × Lg):Ll Stat × Lg:=
  gs.foldl (Zw n) acc
theorem getD_snoc_len {α:Type} (L:Ll α) (S d:α) (k:ℕ) (h:L.length=k):
    (L++[S]).getD k d=S:=by
  subst h;simp
theorem elim_getD (n k:ℕ) (d:Stat) (gs:Lg): ∀ acc:Ll Stat × Lg,
    k < acc.1.length → (elim n gs acc).1.getD k d=acc.1.getD k d:=by
  induction gs with
  | nil=>intro acc _;rfl
  | cons g gs ih=>
    intro acc hk
    have h3:elim n (g :: gs) acc=elim n gs (Zw n acc g):=rfl
    rw [h3,ih (Zw n acc g) (by simp [Zw];omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)
theorem toList_length_le {α:Type} (o:Option α):o.toList.length ≤ 1:=by
  cases o <;> simp
theorem elim_ok (n:ℕ) (gs:Lg): ∀ acc:Ll Stat × Lg,
    (∀ g ∈ acc.2,Ok g) → ∀ g ∈ (elim n gs acc).2,Ok g:=by
  induction gs with
  | nil=>intro acc h;exact h
  | cons g gs ih=>
    intro acc h
    apply ih (Zw n acc g)
    intro g' ab
    rcases List.mem_append.1 ab with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)
theorem elim_len (n:ℕ) (gs:Lg): ∀ acc:Ll Stat × Lg,
    (elim n gs acc).2.length ≤ acc.2.length+gs.length:=by
  induction gs with
  | nil=>intro acc;simp [elim]
  | cons g gs ih=>
    intro acc
    have h1:=ih (Zw n acc g)
    have h2:(Zw n acc g).2.length ≤ acc.2.length+1:=by
      simp only [Zw,List.length_append]
      have:=toList_length_le (Zz g.op (n+acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
      omega
    have h3:elim n (g :: gs) acc=elim n gs (Zw n acc g):=rfl
    rw [h3,List.length_cons];omega
theorem elim_len_lt (n k:ℕ) (gs:Lg): ∀ acc:Ll Stat × Lg,
    (∀ g ∈ gs,NOk g) → k < acc.1.length → (∃ c,acc.1.getD k (Stat.const false)=Stat.const c) →
    (∃ g ∈ gs,k ∈ g.inputs) → (elim n gs acc).2.length+1 ≤ acc.2.length+gs.length:=by
  induction gs with
  | nil=>intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
  | cons g gs ih=>
    intro acc ar hk hc aN
    have h3:elim n (g :: gs) acc=elim n gs (Zw n acc g):=rfl
    rw [h3,List.length_cons]
    by_cases hkg:k ∈ g.inputs
    · obtain ⟨c,hc⟩:=hc
      have ai:=ar g List.mem_cons_self
      have aX:(Zz g.op (n+acc.2.length)
          (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
        apply simplify_count
        · exact ai.1.1
        · simpa using ai.1.2
        · intro h;simpa using ai.2 h
        · exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
      have h2:(Zw n acc g).2.length=acc.2.length:=by
        show (acc.2++(Zz g.op (n+acc.2.length)
          (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
        rw [aX];simp
      have:=elim_len n gs (Zw n acc g)
      omega
    · have co: ∃ g' ∈ gs,k ∈ g'.inputs:=by
        obtain ⟨g',ab,hk'⟩:=aN
        rcases List.mem_cons.1 ab with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g',h,hk'⟩
      have h1:=ih (Zw n acc g) (fun g' ab=>ar g' (mem_cons_of_mem _ ab))
        (by simp [Zw];omega)
        (by
          obtain ⟨c,hc⟩:=hc
          refine ⟨c,?_⟩
          simp only [Zw]
          rw [getD_snoc_ne _ _ _ _ (by omega)];exact hc)
        co
      have h2:(Zw n acc g).2.length ≤ acc.2.length+1:=by
        simp only [Zw,List.length_append]
        have:=toList_length_le (Zz g.op (n+acc.2.length)
          (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
        omega
      omega
theorem Stat.valid_mono {m m' : ℕ} (h:m ≤ m'): ∀ s:Stat,s.Valid m → s.Valid m'
  | Stat.const _,_=>trivial
  | Stat.wire _,hj=>lt_of_lt_of_le hj h
theorem Stat.val_append (w t:Lb): ∀ s:Stat,s.Valid w.length →
    s.val (w++t)=s.val w
  | Stat.const _,_=>rfl
  | Stat.wire _,hj=>List.getD_append _ _ _ _ hj
def Inv (n:ℕ) (y:Lb) (w:Lb) (acc:Ll Stat × Lg):Prop:=
  acc.1.length=w.length ∧ ∀ i:ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n+acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (Zu acc.2 y)=w.getD i false
theorem inv_elim (n:ℕ) (y:Lb) (hy:y.length=n) (gs:Lg):
    ∀ (w:Lb) (acc:Ll Stat × Lg),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Inv n y (Zu gs w) (elim n gs acc):=by
  induction gs with
  | nil=>intro w acc _ h;exact h
  | cons g gs ih=>
    intro w acc ar h
    apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (Zw n acc g)
      (fun g' ab=>ar g' (mem_cons_of_mem _ ab))
    obtain ⟨hl,hi⟩:=h
    set w' := Zu acc.2 y with hw'
    have lw' : w'.length=n+acc.2.length:=by rw [hw',length_wiresFrom,hy]
    set ins:=g.inputs.map fun i=>acc.1.getD i (Stat.const false) with hins
    have aO:=ar g List.mem_cons_self
    have hs:=simplify_sound g.op aO.1 w' ins (by simpa [hins] using aO.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        rw [lw'];exact (hi a).1)
    rw [lw'] at hs
    set r:=Zz g.op (n+acc.2.length) ins with hr
    have cb:ins.map (Stat.val w')=g.inputs.map fun i=>w.getD i false:=by
      rw [hins,List.map_map]
      apply map_congr_left
      intro a _
      exact (hi a).2
    have ao:Zu (acc.2++r.1.toList) y=Zu r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t,ht,bL⟩:=wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [Zw,hl],?_⟩
    intro i
    show ((acc.1++[r.2]).getD i (Stat.const false)).Valid (n+(acc.2++r.1.toList).length) ∧
      ((acc.1++[r.2]).getD i (Stat.const false)).val (Zu (acc.2++r.1.toList) y)=_
    rw [ao,List.length_append,← Nat.add_assoc]
    by_cases hil:i=acc.1.length
    · subst hil
      rw [getD_snoc_eq,hl,getD_snoc_eq]
      exact ⟨hs.1,by rw [hs.2,cb]⟩
    · rw [getD_snoc_ne _ _ _ _ hil,getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1,?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw'];exact (hi i).1)]
      exact (hi i).2
def Zx (n:ℕ) (b:Bb):Ll Stat:=
  ofFn (fun i:Ff n=>Stat.wire i)++[Stat.const b]
theorem inv_init (n:ℕ) (b:Bb) (y:Ff n → Bb):
    Inv n (ofFn y) (ofFn y++[b]) (Zx n b,[]):=by
  refine ⟨by simp [Zx],?_⟩
  intro i
  have l1:(ofFn (fun i:Ff n=>Stat.wire i)).length=n:=by simp
  have l2:(ofFn y).length=n:=by simp
  by_cases hin:i=n
  · subst hin
    simp only [Zx]
    rw [getD_snoc_len _ _ _ _ l1,getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial,rfl⟩
  · simp only [Zx]
    rw [getD_snoc_ne _ _ _ _ (by omega),getD_snoc_ne _ _ _ _ (by omega)]
    by_cases ae:i < n
    · simp [ae,Stat.Valid,Stat.val,Zu]
    · rw [getD_eq_default _ _ (by omega),getD_eq_default _ _ (by omega)]
      exact ⟨trivial,rfl⟩
theorem ofFn_snoc (n:ℕ) (y:Ff n → Bb) (b:Bb):
    ofFn (Fin.snoc y b:Ff (n+1) → Bb)=ofFn y++[b]:=by
  rw [List.ofFn_succ']
  simp
theorem supp_noread (n:ℕ) (gs:Lg): ∀ L:Ll (Finset (Ff (n+1))),
    (∀ g ∈ gs,n ∉ g.inputs) → (∀ j:ℕ,j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j:ℕ,j ≠ n → Fin.last n ∉ (Zy gs L).getD j ∅:= by
  induction gs with
  | nil=>intro L _ h;exact h
  | cons g gs ih=>
    intro L hno h
    apply ih (L++[ZG L g]) (fun g' ab=>hno g' (mem_cons_of_mem _ ab))
    intro j hj
    by_cases aV:j=L.length
    · subst aV
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a,ha,hia⟩:=(mem_gateSupp L g _).1 hmem
      exact h a (fun e=>hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ aV];exact h j hj
theorem inputSupps_getD (m j:ℕ) (h:j < m):
    (Zv m).getD j ∅= {⟨j,h⟩}:= by
  simp [Zv,h]
theorem inputSupps_noread (n:ℕ): ∀ j:ℕ,j ≠ n →
    Fin.last n ∉ (Zv (n+1)).getD j ∅:= by
  intro j hj
  by_cases ae:j < n+1
  · have e:(Zv (n+1)).getD j ∅= {⟨j,ae⟩}:= inputSupps_getD (n+1) j ae
    rw [e,Finset.mem_singleton]
    intro e'
    exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
  · rw [getD_eq_default _ _ (by simp [Zv];omega)];simp
theorem gate_elim (n:ℕ) (f:(Ff (n+1) → Bb) → Bb) (b:Bb) (s:ℕ)
    (ak: ∃ x:Ff (n+1) → Bb,f (update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (aa: ∃ y y' : Ff n → Bb,f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h:HasCircuitSize (n+1) f (s+1)):
    HasCircuitSize n (fun y:Ff n → Bb=>f (Fin.snoc y b)) s:=by
  obtain ⟨C,ok,hsz,hev⟩:=h
  have bZ:C.gates.length ≤ s+1:=hsz
  set gs:=C.gates.map ZF with hgs
  have ai: ∀ g ∈ gs,NOk g:=by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have aB: ∀ x:Ff (n+1) → Bb,(Zu gs (ofFn x)).getD C.output false=f x:=by
    intro x
    rw [hgs,wiresFrom_norm,← hev x];rfl
  set acc:=elim n gs (Zx n b,[]) with hacc
  have an: ∀ y:Ff n → Bb,
      Inv n (ofFn y) (Zu gs (ofFn (Fin.snoc y b:Ff (n+1) → Bb))) acc:=by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg=>(ai g hg).1) (inv_init n b y)
  have ac: ∀ y:Ff n → Bb,
      (acc.1.getD C.output (Stat.const false)).val (Zu acc.2 (ofFn y))
        = f (Fin.snoc y b):=by
    intro y
    rw [((an y).2 C.output).2,aB]
  have aH:(acc.1.getD C.output (Stat.const false)).Valid (n+acc.2.length):=by
    obtain ⟨y,_,_⟩:=aa
    exact ((an y).2 C.output).1
  cases hst:acc.1.getD C.output (Stat.const false) with
  | const c=>
    exfalso
    obtain ⟨y,y',ah⟩:=aa
    apply ah
    rw [← ac y,← ac y',hst];rfl
  | wire j=>
    have ad:acc.2.length ≤ s:=by
      by_cases hread: ∃ g ∈ gs,n ∈ g.inputs
      · have:=elim_len_lt n n gs (Zx n b,[]) ai (by simp [Zx])
          ⟨b,getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl:gs.length=C.gates.length:=by simp [hgs]
        simp only [List.length_nil,zero_add] at this
        omega
      · exfalso
        push Not at hread
        have aE:C.output ≠ n:=by
          intro e
          rw [e,hacc,elim_getD n n _ gs _ (by simp [Zx])] at hst
          have hb:(Zx n b).getD n (Stat.const false)=Stat.const b:=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((Zx n b,([]:Lg))).1=Zx n b from rfl,hb] at hst
          cases hst
        obtain ⟨x,hx⟩:=ak
        apply hx
        have cz:=supp_noread n gs (Zv (n+1)) hread (inputSupps_noread n) C.output aE
        have aI:=(agree_wiresFrom (update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have:k ≠ Fin.last n:=fun e=>cz (e ▸ hk)
            simp [update_of_ne this])
        rw [← aB,← aB]
        exact aI
    refine ⟨⟨acc.2,j⟩,elim_ok n gs _ (by simp),ad,?_⟩
    intro y
    have:=ac y
    rw [hst] at this
    exact this
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Parity.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
theorem elim_cons (n:ℕ) (g:Gate) (gs:Lg) (acc:Ll Stat × Lg):
    elim n (g :: gs) acc=elim n gs (Zw n acc g):=rfl
theorem elim_append (n:ℕ) (pre post:Lg) (acc:Ll Stat × Lg):
    elim n (pre++post) acc=elim n post (elim n pre acc):=by
  simp [elim,List.foldl_append]
theorem elim_fst_len (n:ℕ) (gs:Lg): ∀ acc:Ll Stat × Lg,
    (elim n gs acc).1.length=acc.1.length+gs.length:=by
  induction gs with
  | nil=>intro acc;rfl
  | cons g gs ih=>
    intro acc
    rw [elim_cons,ih]
    simp only [Zw,List.length_append,List.length_cons,List.length_nil]
    omega
theorem initStats_last (n:ℕ) (b:Bb):
    (Zx n b).getD n (Stat.const false)=Stat.const b:=
  getD_snoc_len _ _ _ _ (by simp)
theorem simplify_const (op:GateOp) (m:ℕ) (ins:Ll Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (ad:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (b:Bb)
    (hand:op=GateOp.and → b=false) (hor:op=GateOp.or → b=true)
    (hc:Stat.const b ∈ ins): ∃ c,(Zz op m ins).2=Stat.const c:=by
  rcases hop with rfl | rfl | rfl
  · have:=hand rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [Zz,ZL]
  · have:=hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [Zz,ZO]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [Zz,ZM]
theorem elimStep_none (n:ℕ) (acc:Ll Stat × Lg) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (c:Bb) (hc:acc.1.getD k (Stat.const false)=Stat.const c):
    (Zw n acc g).2.length=acc.2.length:=by
  have aX:(Zz g.op (n+acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h;simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2++(Zz g.op (n+acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
  rw [aX];simp
def ZC (g:Gate):Bb:=
  match g.op with
  | GateOp.or=>true
  | _=>false
theorem elimStep_const (n:ℕ) (acc:Ll Stat × Lg) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (hc:acc.1.getD k (Stat.const false)=Stat.const (ZC g)):
    ∃ c,(Zw n acc g).1.getD acc.1.length (Stat.const false)=Stat.const c:=by
  have e:(Zw n acc g).1.getD acc.1.length (Stat.const false)
      = (Zz g.op (n+acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2:=getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=>by simpa using hg.2 h)
    (ZC g)
  · intro h;simp [ZC,h]
  · intro h;simp [ZC,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩
theorem suppsFrom_append {n:ℕ} (pre post:Lg) (L:Ll (Finset (Ff n))):
    Zy (pre++post) L=Zy post (Zy pre L):=by
  simp [Zy,List.foldl_append]
theorem length_suppsFrom {n:ℕ} (gs:Lg): ∀ L:Ll (Finset (Ff n)),
    (Zy gs L).length=L.length+gs.length:=by
  induction gs with
  | nil=>intro L;rfl
  | cons g gs ih=>
    intro L
    have h:Zy (g :: gs) L=Zy gs (L++[ZG L g]):=rfl
    rw [h,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
theorem supp_noreadD (n:ℕ) (D:ℕ → Prop) (gs:Lg):
    ∀ L:Ll (Finset (Ff (n+1))),
    (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a) → (∀ j:ℕ,¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j:ℕ,¬ D j → Fin.last n ∉ (Zy gs L).getD j ∅:= by
  induction gs with
  | nil=>intro L _ h;exact h
  | cons g gs ih=>
    intro L hno h
    apply ih (L++[ZG L g]) (fun g' ab=>hno g' (mem_cons_of_mem _ ab))
    intro j hj
    by_cases aV:j=L.length
    · subst aV
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a,ha,hia⟩:=(mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ aV];exact h j hj
theorem two_saved (n:ℕ) (gs:Lg) (ai: ∀ g ∈ gs,NOk g) (o:ℕ)
    (ak:Fin.last n ∈ (Zy gs (Zv (n+1))).getD o ∅)
    (aE: ∀ b c,(elim n gs (Zx n b,[])).1.getD o (Stat.const false) ≠ Stat.const c):
    ∃ b,(elim n gs (Zx n b,[])).2.length+2 ≤ gs.length:=by
  have cP:o ≠ n:=by
    intro e
    apply aE false false
    rw [e,elim_getD n n _ gs _ (by simp [Zx])]
    exact initStats_last n false
  by_cases hread: ∃ g ∈ gs,n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (Zv (n+1)) hread (inputSupps_noread n) o cP ak
  obtain ⟨g,hg,hng⟩:=hread
  obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
  have cK:NOk g:=ai g hg
  have bX: ∀ g' ∈ pre,NOk g' := fun g' h=>ai g' (List.mem_append_left _ h)
  have aY: ∀ g' ∈ post,NOk g' :=
    fun g' h=>ai g' (List.mem_append_right _ (mem_cons_of_mem _ h))
  have ay: ∀ b,elim n (pre++g :: post) (Zx n b,[])
      = elim n post (Zw n (elim n pre (Zx n b,[])) g):=
    fun b=>by rw [elim_append,elim_cons]
  have cf: ∀ b,(elim n pre (Zx n b,[])).1.getD n (Stat.const false)=Stat.const b:=by
    intro b
    rw [elim_getD n n _ pre _ (by simp [Zx])]
    exact initStats_last n b
  have ce: ∀ b,(elim n pre (Zx n b,[])).1.length=n+1+pre.length:=by
    intro b
    rw [elim_fst_len]
    simp [Zx]
  have cJ: ∀ b,(elim n pre (Zx n b,[])).2.length ≤ 0+pre.length:=
    fun b=>elim_len n pre (Zx n b,[])
  have cg:=fun b=>elimStep_none n (elim n pre (Zx n b,[])) g cK n hng b (cf b)
  have ch: ∀ b,(Zw n (elim n pre (Zx n b,[])) g).1.length
      = n+1+pre.length+1:=by
    intro b
    simp [Zw,ce b]
  have cW: ∀ b,(Zw n (elim n pre (Zx n b,[])) g).1.getD n (Stat.const false)
      = Stat.const b:=by
    intro b
    show ((elim n pre (Zx n b,[])).1++[_]).getD n _=_
    rw [getD_snoc_ne _ _ _ _ (by rw [ce b];omega)]
    exact cf b
  have hF:=fun b=>elim_len n post (Zw n (elim n pre (Zx n b,[])) g)
  have ad:(pre++g :: post).length=pre.length+post.length+1:=by
    simp only [List.length_append,List.length_cons];omega
  by_cases h1: ∃ g' ∈ pre,n ∈ g'.inputs
  · refine ⟨false,?_⟩
    have a1:(elim n pre (Zx n false,[])).2.length+1 ≤ 0+pre.length:=
      elim_len_lt n n pre (Zx n false,[]) bX (by simp [Zx])
        ⟨false,initStats_last n false⟩ h1
    have:=hF false
    have:=cg false
    rw [ay,ad]
    omega
  by_cases h2: ∃ g' ∈ post,n ∈ g'.inputs
  · refine ⟨false,?_⟩
    have a1:=elim_len_lt n n post (Zw n (elim n pre (Zx n false,[])) g) aY
      (by rw [ch];omega) ⟨false,cW false⟩ h2
    have:=cJ false
    have:=cg false
    rw [ay,ad]
    omega
  obtain ⟨c,hc⟩:=elimStep_const n (elim n pre (Zx n (ZC g),[])) g cK n hng
    (cf (ZC g))
  rw [ce (ZC g)] at hc
  refine ⟨ZC g,?_⟩
  by_cases h3: ∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
  · have a1:=elim_len_lt n (n+1+pre.length) post
      (Zw n (elim n pre (Zx n (ZC g),[])) g) aY
      (by rw [ch];omega) ⟨c,hc⟩ h3
    have:=cJ (ZC g)
    have:=cg (ZC g)
    rw [ay,ad]
    omega
  · exfalso
    have dm:o ≠ n+1+pre.length:=by
      intro e
      apply aE (ZC g) c
      rw [ay,e,elim_getD n _ _ post _ (by rw [ch];omega)]
      exact hc
    push Not at h1 h2 h3
    have hs:Zy (pre++g :: post) (Zv (n+1))
        = Zy post (Zy pre (Zv (n+1))
          ++ [ZG (Zy pre (Zv (n+1))) g]):=by
      rw [suppsFrom_append];rfl
    rw [hs] at ak
    have hL:=supp_noread n pre (Zv (n+1)) h1 (inputSupps_noread n)
    have cY:(Zy pre (Zv (n+1))).length=n+1+pre.length:=by
      rw [length_suppsFrom]
      simp [Zv]
    refine supp_noreadD n (fun j=>j=n ∨ j=n+1+pre.length) post _ ?_ ?_ o
      (by simp [cP,dm]) ak
    · intro g' ab a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' ab ha
      · exact h3 g' ab ha
    · intro j hj
      have bk:j ≠ n ∧ j ≠ n+1+pre.length:=by
        constructor
        · exact fun e=>hj (Or.inl e)
        · exact fun e=>hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [cY];exact bk.2)]
      exact hL j bk.1
theorem gate_elim_two (n:ℕ) (f:(Ff (n+1) → Bb) → Bb) (s:ℕ)
    (ak: ∃ x:Ff (n+1) → Bb,f (update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (aa: ∀ b:Bb,∃ y y' : Ff n → Bb,f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h:HasCircuitSize (n+1) f s):
    ∃ (b:Bb) (s' : ℕ),s' + 2 ≤ s ∧
      HasCircuitSize n (fun y:Ff n → Bb=>f (Fin.snoc y b)) s' := by
  obtain ⟨C,ok,hsz,hev⟩:=h
  have bZ:C.gates.length ≤ s:=hsz
  set gs:=C.gates.map ZF with hgs
  have hl:gs.length=C.gates.length:=by simp [hgs]
  have ai: ∀ g ∈ gs,NOk g:=by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have aB: ∀ x:Ff (n+1) → Bb,(Zu gs (ofFn x)).getD C.output false=f x:=by
    intro x
    rw [hgs,wiresFrom_norm,← hev x];rfl
  have an: ∀ (b:Bb) (y:Ff n → Bb),
      Inv n (ofFn y) (Zu gs (ofFn (Fin.snoc y b:Ff (n+1) → Bb)))
        (elim n gs (Zx n b,[])):=by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg=>(ai g hg).1) (inv_init n b y)
  have ac: ∀ (b:Bb) (y:Ff n → Bb),
      ((elim n gs (Zx n b,[])).1.getD C.output (Stat.const false)).val
        (Zu (elim n gs (Zx n b,[])).2 (ofFn y))=f (Fin.snoc y b):=by
    intro b y
    rw [((an b y).2 C.output).2,aB]
  have aE: ∀ b c,
      (elim n gs (Zx n b,[])).1.getD C.output (Stat.const false) ≠ Stat.const c:=by
    intro b c hst
    obtain ⟨y,y',ah⟩:=aa b
    apply ah
    rw [← ac b y,← ac b y',hst];rfl
  have bY:Fin.last n ∈ (Zy gs (Zv (n+1))).getD C.output ∅:= by
    by_contra cz
    obtain ⟨x,hx⟩:=ak
    apply hx
    have aI:=(agree_wiresFrom (update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have:k ≠ Fin.last n:=fun e=>cz (e ▸ hk)
        simp [update_of_ne this])
    rw [← aB,← aB]
    exact aI
  obtain ⟨b,hb⟩:=two_saved n gs ai C.output bY aE
  cases hst:(elim n gs (Zx n b,[])).1.getD C.output (Stat.const false) with
  | const c=>exact absurd hst (aE b c)
  | wire j=>
    refine ⟨b,(elim n gs (Zx n b,[])).2.length,by omega,
      ⟨(elim n gs (Zx n b,[])).2,j⟩,elim_ok n gs _ (by simp),le_refl _,?_⟩
    intro y
    have:=ac b y
    rw [hst] at this
    exact this
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Parity3.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
def ZK (m:ℕ) (g:Gate):Prop:=
  (g.op=GateOp.not ∧ ∃ j,j < m ∧ g.inputs=[j]) ∨
  ((g.op=GateOp.and ∨ g.op=GateOp.or) ∧ ∃ j k,j < m ∧ k < m ∧ g.inputs=[j,k])
def ZA (m:ℕ) (gs:Lg):Prop:=
  ∀ (p:ℕ) (g:Gate),gs[p]? = some g → ZK (m+p) g
theorem ZK.nok {m:ℕ} {g:Gate} (h:ZK m g):NOk g:=by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inr (Or.inr rfl)
    · rw [h2];simp
    · intro _;rw [h2];simp
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inl rfl
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inr (Or.inl rfl)
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
theorem ZK.lt {m:ℕ} {g:Gate} (h:ZK m g): ∀ a ∈ g.inputs,a < m:=by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha;exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m:ℕ) (gs:Lg) (h:ZA m gs): ∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨p,hp⟩:=List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op:GateOp) (m:ℕ) (ins:Ll Stat) (hv: ∀ s ∈ ins,s.Valid m):
    ∀ g ∈ (Zz op m ins).1,ZK m g:=by
  intro g hg
  cases op <;> simp only [Zz] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [ZL] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl,_,_,?_,?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [ZO] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl,_,_,?_,?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [ZM] at hg
    subst hg
    refine Or.inl ⟨rfl,_,?_,rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α:Type} (o:Option α) (k:ℕ) (a:α)
    (h:o.toList[k]? = some a):k=0 ∧ a ∈ o:=by
  cases o with
  | none=>simp at h
  | some b=>
    cases k with
    | zero=>simp at h;simp [h]
    | succ k=>simp at h
theorem clean_elim (n:ℕ) (y:Lb) (hy:y.length=n) (gs:Lg):
    ∀ (w:Lb) (acc:Ll Stat × Lg),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      ZA n acc.2 → ZA n (elim n gs acc).2:=by
  induction gs with
  | nil=>intro w acc _ _ h;exact h
  | cons g gs ih=>
    intro w acc ar an hcl
    have bR:Inv n y (Zu [g] w) (Zw n acc g):=
      inv_elim n y hy [g] w acc (fun g' ab=>ar g' (by simp at ab;simp [ab])) an
    refine ih _ (Zw n acc g) (fun g' ab=>ar g' (mem_cons_of_mem _ ab)) bR ?_
    intro p g' hp
    have bJ:(acc.2++(Zz g.op (n+acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases ae:p < acc.2.length
    · rw [List.getElem?_append_left ae] at bJ
      exact hcl p g' bJ
    · rw [List.getElem?_append_right (by omega)] at bJ
      obtain ⟨h0,hmem⟩:=toList_getElem? _ _ _ bJ
      have bb:p=acc.2.length:=by omega
      rw [bb]
      exact simplify_clean _ _ _ (fun s hs=>by
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        exact (an.2 a).1) g' hmem
def HasClean (n:ℕ) (f:(Ff n → Bb) → Bb) (s:ℕ):Prop:=
  ∃ (gs:Lg) (o:ℕ),ZA n gs ∧ gs.length ≤ s ∧
    ∀ x:Ff n → Bb,(Zu gs (ofFn x)).getD o false=f x
def ZB (n:ℕ):Ll Stat:=ofFn (fun i:Ff n=>Stat.wire i)
theorem inv_id (n:ℕ) (y:Ff n → Bb):
    Inv n (ofFn y) (ofFn y) (ZB n,[]):=by
  refine ⟨by simp [ZB],?_⟩
  intro i
  by_cases ae:i < n
  · simp [ZB,ae,Stat.Valid,Stat.val,Zu]
  · rw [getD_eq_default _ _ (by simp [ZB];omega),
      getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
theorem clean_of (n:ℕ) (f:(Ff n → Bb) → Bb) (s:ℕ)
    (aa: ∃ y y' : Ff n → Bb,f y ≠ f y') (h:HasCircuitSize n f s):HasClean n f s:=by
  obtain ⟨C,ok,hsz,hev⟩:=h
  have bZ:C.gates.length ≤ s:=hsz
  have ar: ∀ g ∈ C.gates,Ok g:=ok
  set acc:=elim n C.gates (ZB n,[]) with hacc
  have an: ∀ y:Ff n → Bb,
      Inv n (ofFn y) (Zu C.gates (ofFn y)) acc:=
    fun y=>inv_elim n _ (by simp) C.gates _ _ ar (inv_id n y)
  have ac: ∀ y:Ff n → Bb,
      (acc.1.getD C.output (Stat.const false)).val (Zu acc.2 (ofFn y))=f y:=by
    intro y
    rw [((an y).2 C.output).2,← hev y];rfl
  cases hst:acc.1.getD C.output (Stat.const false) with
  | const c=>
    exfalso
    obtain ⟨y,y',ah⟩:=aa
    apply ah
    rw [← ac y,← ac y',hst];rfl
  | wire j=>
    refine ⟨acc.2,j,?_,?_,?_⟩
    · exact clean_elim n (ofFn fun _:Ff n=>false) (by simp) C.gates _ _ ar
        (inv_id n _) (by intro p g hp;simp at hp)
    · have:=elim_len n C.gates (ZB n,[])
      rw [← hacc] at this
      simp only [List.length_nil,zero_add] at this
      omega
    · intro y
      have:=ac y
      rw [hst] at this
      exact this
theorem getD_ofFn {α:Type} (m:ℕ) (F:Ff m → α) (d:α) (j:Ff m):
    (ofFn F).getD j d=F j:=by
  simp
def ZE (n:ℕ) (i:Ff (n+1)) (b:Bb):Ll Stat:=
  ofFn (Fin.insertNth i (Stat.const b) (fun k:Ff n=>Stat.wire k):Ff (n+1) → Stat)
theorem statAt_length (n:ℕ) (i:Ff (n+1)) (b:Bb):(ZE n i b).length=n+1:=by
  simp [ZE]
theorem statAt_at (n:ℕ) (i:Ff (n+1)) (b:Bb):
    (ZE n i b).getD i (Stat.const false)=Stat.const b:=by
  rw [ZE,getD_ofFn,Fin.insertNth_apply_same]
theorem statAt_above (n:ℕ) (i:Ff (n+1)) (b:Bb) (k:Ff n):
    (ZE n i b).getD (i.succAbove k) (Stat.const false)=Stat.wire k:=by
  rw [ZE,getD_ofFn,Fin.insertNth_apply_succAbove]
theorem inv_at (n:ℕ) (i:Ff (n+1)) (b:Bb) (y:Ff n → Bb):
    Inv n (ofFn y) (ofFn (Fin.insertNth i b y:Ff (n+1) → Bb))
      (ZE n i b,[]):=by
  refine ⟨by simp [ZE],?_⟩
  have key: ∀ j:Ff (n+1),
      ((ZE n i b).getD j (Stat.const false)).Valid (n+0) ∧
      ((ZE n i b).getD j (Stat.const false)).val (ofFn y)
        = (ofFn (Fin.insertNth i b y:Ff (n+1) → Bb)).getD j false:=by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [statAt_at,getD_ofFn,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [statAt_above,getD_ofFn,Fin.insertNth_apply_succAbove]
      refine ⟨?_,?_⟩
      · show (k:ℕ) < n+0
        have:=k.isLt
        omega
      · show (ofFn y).getD k false=y k
        exact getD_ofFn n y false k
  intro j
  by_cases ae:j < n+1
  · exact key ⟨j,ae⟩
  · show ((ZE n i b).getD j (Stat.const false)).Valid (n+0) ∧
      ((ZE n i b).getD j (Stat.const false)).val (ofFn y)
        = (ofFn (Fin.insertNth i b y:Ff (n+1) → Bb)).getD j false
    rw [getD_eq_default _ _ (by rw [statAt_length];omega),
      getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
def stF (n:ℕ) (gs:Lg) (i:Ff (n+1)) (b:Bb) (a:ℕ):Stat:=
  (elim n gs (ZE n i b,[])).1.getD a (Stat.const false)
theorem stF_self (n:ℕ) (gs:Lg) (i:Ff (n+1)) (b:Bb):
    stF n gs i b i=Stat.const b:=by
  show (elim n gs (ZE n i b,[])).1.getD i (Stat.const false)=_
  rw [elim_getD n i _ gs _ (by
    show (i:ℕ) < (ZE n i b).length
    rw [statAt_length];exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α:Type}: ∀ (l:Ll α) (p:ℕ) (g:α),l[p]? = some g →
    ∃ pre post,l=pre++g :: post ∧ pre.length=p:=by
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
theorem elim_split_getD (n:ℕ) (pre:Lg) (g:Gate) (post:Lg)
    (acc:Ll Stat × Lg) (a:ℕ) (d:Stat) (h:a ≤ acc.1.length+pre.length):
    (elim n (pre++g :: post) acc).1.getD a d=(Zw n (elim n pre acc) g).1.getD a d:=by
  rw [elim_append,elim_cons,elim_getD n a d post _ (by
    show a < ((elim n pre acc).1++[_]).length
    rw [List.length_append,elim_fst_len,List.length_singleton];omega)]
theorem elim_split_getD_lt (n:ℕ) (pre:Lg) (g:Gate) (post:Lg)
    (acc:Ll Stat × Lg) (a:ℕ) (d:Stat) (h:a < acc.1.length+pre.length):
    (elim n (pre++g :: post) acc).1.getD a d=(elim n pre acc).1.getD a d:=by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1++[_]).getD a d=_
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len];omega)
theorem const_of_read (n:ℕ) (gs:Lg) (acc:Ll Stat × Lg) (p:ℕ) (g:Gate)
    (hp:gs[p]? = some g) (hg:NOk g) (a:ℕ) (ha:a ∈ g.inputs)
    (ae:a < acc.1.length+p)
    (hc:(elim n gs acc).1.getD a (Stat.const false)=Stat.const (ZC g)):
    ∃ c,(elim n gs acc).1.getD (acc.1.length+p) (Stat.const false)=Stat.const c:=by
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ ae] at hc
  obtain ⟨c,hc'⟩:=elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c,?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'
theorem elim_count (n:ℕ) (acc:Ll Stat × Lg): ∀ gs:Lg,
    (∀ g ∈ gs,NOk g) → ∀ S:Finset ℕ,
    (∀ p ∈ S,∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,a < acc.1.length+p ∧
        ∃ c,(elim n gs acc).1.getD a (Stat.const false)=Stat.const c) →
      (elim n gs acc).2.length+S.card ≤ acc.2.length+gs.length:=by
  intro gs
  induction gs using List.reverseRecOn with
  | nil=>
    intro _ S hS
    have hE:S=∅:= by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩:=hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih=>
    intro ar S hS
    have ba:elim n (gs++[g]) acc=Zw n (elim n gs acc) g:=by
      rw [elim_append];rfl
    have aZ: ∀ (a:ℕ) (d:Stat),a < acc.1.length+gs.length →
        (elim n (gs++[g]) acc).1.getD a d=(elim n gs acc).1.getD a d:=
      fun a d h=>elim_split_getD_lt n gs g [] acc a d h
    have cA: ∀ g' ∈ gs,NOk g' := fun g' h=>ar g' (List.mem_append_left _ h)
    have ih' := ih cA (S.erase gs.length) (by
      intro p hp
      obtain ⟨ah,hpS⟩:=Finset.mem_erase.1 hp
      obtain ⟨g',ab,a,ha,ae,c,hc⟩:=hS p hpS
      have bb:p < gs.length:=by
        obtain ⟨h1,_⟩:=List.getElem?_eq_some_iff.1 ab
        rw [List.length_append,List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left bb] at ab
      rw [aZ a _ (by omega)] at hc
      exact ⟨g',ab,a,ha,ae,c,hc⟩)
    rw [ba,List.length_append,List.length_singleton]
    by_cases hin:gs.length ∈ S
    · obtain ⟨g',ab,a,ha,ae,c,hc⟩:=hS _ hin
      have di:g' = g:=by
        rw [List.getElem?_concat_length] at ab
        exact (Option.some.inj ab).symm
      subst di
      rw [aZ a _ ae] at hc
      have h2:=elimStep_none n (elim n gs acc) g' (ar g' (by simp)) a ha c hc
      have au:=Finset.card_erase_of_mem hin
      have bg:1 ≤ S.card:=Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2:(Zw n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length+1:=by
        simp only [Zw,List.length_append]
        have:=toList_length_le (Zz g.op (n+(elim n gs acc).2.length)
          (g.inputs.map fun i=>(elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
def RC (n:ℕ) (gs:Lg) (i:Ff (n+1)) (b:Bb) (p:ℕ):Prop:=
  ∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,∃ c,stF n gs i b a=Stat.const c
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Parity4.lean. -/
namespace Marked.Helpers
open PEqualNP.CircuitLowerBounds
def vl {k:ℕ} (gs:Lg) (u:Ff k → Bb) (j:ℕ):Bb:=
  (Zu gs (ofFn u)).getD j false
theorem vl_input {k:ℕ} (gs:Lg) (u:Ff k → Bb) (j:ℕ) (h:j < k):
    vl gs u j=u ⟨j,h⟩:=by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j,h⟩
theorem vl_gate {k:ℕ} (gs:Lg) (hcl:ZA k gs) (u:Ff k → Bb) (p:ℕ)
    (g:Gate) (hp:gs[p]? = some g):
    vl gs u (k+p)=g.op.eval (g.inputs.map (vl gs u)):=by
  have ae:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  have bM:(Zu pre (ofFn u)).length=k+pre.length:=by
    rw [length_wiresFrom];simp
  have e:Zu (pre++g :: post) (ofFn u)
      = Zu post (Zu pre (ofFn u)++
        [g.op.eval (g.inputs.map fun i=>(Zu pre (ofFn u)).getD i false)]):=by
    rw [wiresFrom_append];rfl
  have full: ∀ j,j < k+pre.length →
      (Zu (pre++g :: post) (ofFn u)).getD j false
        = (Zu pre (ofFn u)).getD j false:=by
    intro j hj
    rw [e,getD_wiresFrom _ _ j (by simp [bM];omega),getD_snoc_ne _ _ _ _ (by omega)]
  have top:(Zu (pre++g :: post) (ofFn u)).getD (k+pre.length) false
      = g.op.eval (g.inputs.map fun i=>(Zu pre (ofFn u)).getD i false):=by
    rw [e,getD_wiresFrom _ _ _ (by simp [bM]),getD_snoc_len _ _ _ _ bM]
  show (Zu (pre++g :: post) (ofFn u)).getD (k+pre.length) false
    = g.op.eval (g.inputs.map fun j=>(Zu (pre++g :: post) (ofFn u)).getD j false)
  rw [top]
  congr 1
  apply map_congr_left
  intro a ha
  exact (full a (ae a ha)).symm
theorem vl_congr {k:ℕ} (gs:Lg) (hcl:ZA k gs) (u u' : Ff k → Bb) (p:ℕ)
    (g:Gate) (hp:gs[p]? = some g) (h: ∀ a ∈ g.inputs,vl gs u a=vl gs u' a):
    vl gs u (k+p)=vl gs u' (k+p):=by
  rw [vl_gate gs hcl u p g hp,vl_gate gs hcl u' p g hp]
  congr 1
  exact map_congr_left h
theorem vl_abs {k:ℕ} (gs:Lg) (hcl:ZA k gs) (u:Ff k → Bb) (p:ℕ) (g:Gate)
    (hp:gs[p]? = some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (w:ℕ)
    (hw:w ∈ g.inputs) (hv:vl gs u w=ZC g):vl gs u (k+p)=ZC g:=by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf:ZC g=false:=by simp [ZC,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id=false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf:ZC g=true:=by simp [ZC,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id=true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
theorem agree_B {k:ℕ} (gs:Lg) (hcl:ZA k gs) (u u' : Ff k → Bb)
    (B:ℕ → Prop) (L:ℕ) (hin: ∀ j,j < k → ¬ B j → vl gs u j=vl gs u' j)
    (ba: ∀ p g,gs[p]? = some g → k+p < L → ¬ B (k+p) → (∃ a ∈ g.inputs,B a) →
      (∀ j,j < k+p → ¬ B j → vl gs u j=vl gs u' j) → vl gs u (k+p)=vl gs u' (k+p)):
    ∀ j,j < L → ¬ B j → vl gs u j=vl gs u' j:=by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih=>
    intro hjL hB
    by_cases bl:j < k
    · exact hin j bl hB
    · obtain ⟨p,rfl⟩: ∃ p,j=k+p:=⟨j - k,by omega⟩
      cases hp:gs[p]? with
      | none=>
        have ad:gs.length ≤ p:=List.getElem?_eq_none_iff.1 hp
        have h1: ∀ v:Ff k → Bb,vl gs v (k+p)=false:=by
          intro v
          unfold vl
          exact getD_eq_default _ _ (by rw [length_wiresFrom];simp;omega)
        rw [h1,h1]
      | some g=>
        by_cases hr: ∃ a ∈ g.inputs,B a
        · exact ba p g hp hjL hB hr (fun j' bk bN=>ih j' bk (by omega) bN)
        · exact vl_congr gs hcl u u' p g hp (fun a ha=>
            ih a ((hcl p g hp).lt a ha) (by have:=(hcl p g hp).lt a ha;omega)
              (fun hBa=>hr ⟨a,ha,hBa⟩))
theorem gate_eq {gs:Lg} {p q:ℕ} {g g' : Gate} (h:gs[p]? = some g)
    (h' : gs[q]? = some g') (e:p=q):g=g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m:ℕ} {g:Gate} (hg:ZK m g) (a b w:ℕ) (ha:a ∈ g.inputs)
    (hb:b ∈ g.inputs) (hab:a ≠ b) (hw:w ∈ g.inputs):w=a ∨ w=b:=by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem drop_core (k:ℕ) (pre:Lg) (g:Gate) (post:Lg)
    (hcl:ZA k (pre++g :: post)) (o:ℕ) (S:Stat)
    (hS: ∀ y:Ff k → Bb,S.Valid (k+(elim k pre (ZB k,[])).2.length) ∧
      S.val (Zu (elim k pre (ZB k,[])).2 (ofFn y))
        = vl (pre++g :: post) y (k+pre.length))
    (aa: ∃ y y' : Ff k → Bb,vl (pre++g :: post) y o ≠ vl (pre++g :: post) y' o):
    ∃ gs' o',ZA k gs' ∧ gs'.length+1 ≤ (pre++g :: post).length ∧
      ∀ y:Ff k → Bb,vl gs' y o' = vl (pre++g :: post) y o:=by
  have ar: ∀ g' ∈ pre++g :: post,Ok g' := fun g' ab=>(clean_nok _ _ hcl g' ab).1
  have ax: ∀ g' ∈ pre,Ok g' := fun g' h=>ar g' (List.mem_append_left _ h)
  have aL: ∀ g' ∈ post,Ok g' :=
    fun g' h=>ar g' (List.mem_append_right _ (mem_cons_of_mem _ h))
  have inv1: ∀ y:Ff k → Bb,Inv k (ofFn y) (Zu pre (ofFn y))
      (elim k pre (ZB k,[])):=
    fun y=>inv_elim k _ (by simp) pre _ _ ax (inv_id k y)
  have bM: ∀ y:Ff k → Bb,(Zu pre (ofFn y)).length=k+pre.length:=by
    intro y;rw [length_wiresFrom];simp
  have bh: ∀ y:Ff k → Bb,Zu (pre++g :: post) (ofFn y)
      = Zu post (Zu pre (ofFn y)++
        [g.op.eval (g.inputs.map fun a=>(Zu pre (ofFn y)).getD a false)]):=by
    intro y;rw [wiresFrom_append];rfl
  have ct: ∀ y:Ff k → Bb,vl (pre++g :: post) y (k+pre.length)
      = g.op.eval (g.inputs.map fun a=>(Zu pre (ofFn y)).getD a false):=by
    intro y
    show (Zu (pre++g :: post) (ofFn y)).getD (k+pre.length) false=_
    rw [bh,getD_wiresFrom _ _ _ (by simp [bM y]),getD_snoc_len _ _ _ _ (bM y)]
  have inv2: ∀ y:Ff k → Bb,Inv k (ofFn y)
      (Zu pre (ofFn y)++
        [g.op.eval (g.inputs.map fun a=>(Zu pre (ofFn y)).getD a false)])
      ((elim k pre (ZB k,[])).1++[S],(elim k pre (ZB k,[])).2):=by
    intro y
    obtain ⟨hl,hi⟩:=inv1 y
    refine ⟨by simp [hl],?_⟩
    intro a
    show (((elim k pre (ZB k,[])).1++[S]).getD a (Stat.const false)).Valid
        (k+(elim k pre (ZB k,[])).2.length) ∧
      (((elim k pre (ZB k,[])).1++[S]).getD a (Stat.const false)).val
        (Zu (elim k pre (ZB k,[])).2 (ofFn y))=_
    by_cases hal:a=(elim k pre (ZB k,[])).1.length
    · rw [hal,getD_snoc_eq,hl,getD_snoc_eq]
      exact ⟨(hS y).1,by rw [(hS y).2,ct]⟩
    · rw [getD_snoc_ne _ _ _ _ hal,getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3: ∀ y:Ff k → Bb,Inv k (ofFn y)
      (Zu (pre++g :: post) (ofFn y))
      (elim k post ((elim k pre (ZB k,[])).1++[S],(elim k pre (ZB k,[])).2)):=by
    intro y
    rw [bh]
    exact inv_elim k _ (by simp) post _ _ aL (inv2 y)
  have cn:ZA k (elim k pre (ZB k,[])).2:=
    clean_elim k (ofFn fun _:Ff k=>false) (by simp) pre _ _ ax (inv_id k _)
      (by intro p g' hp;simp at hp)
  have dg:ZA k
      (elim k post ((elim k pre (ZB k,[])).1++[S],(elim k pre (ZB k,[])).2)).2:=
    clean_elim k (ofFn fun _:Ff k=>false) (by simp) post _ _ aL (inv2 _) cn
  have ad:(elim k post ((elim k pre (ZB k,[])).1++[S],
      (elim k pre (ZB k,[])).2)).2.length+1 ≤ (pre++g :: post).length:=by
    have h1:(elim k post ((elim k pre (ZB k,[])).1++[S],
        (elim k pre (ZB k,[])).2)).2.length
        ≤ (elim k pre (ZB k,[])).2.length+post.length:=elim_len k post _
    have h2:(elim k pre (ZB k,[])).2.length ≤ 0+pre.length:=
      elim_len k pre (ZB k,[])
    simp only [List.length_append,List.length_cons]
    omega
  have ac: ∀ y:Ff k → Bb,
      ((elim k post ((elim k pre (ZB k,[])).1++[S],
        (elim k pre (ZB k,[])).2)).1.getD o (Stat.const false)).val
        (Zu (elim k post ((elim k pre (ZB k,[])).1++[S],
          (elim k pre (ZB k,[])).2)).2 (ofFn y))
      = vl (pre++g :: post) y o:=fun y=>((inv3 y).2 o).2
  cases hst:(elim k post ((elim k pre (ZB k,[])).1++[S],
      (elim k pre (ZB k,[])).2)).1.getD o (Stat.const false) with
  | const c=>
    exfalso
    obtain ⟨y,y',ah⟩:=aa
    apply ah
    rw [← ac y,← ac y',hst]
    rfl
  | wire j=>
    refine ⟨_,j,dg,ad,?_⟩
    intro y
    have h:=ac y
    rw [hst] at h
    exact h
theorem drop_alias (k:ℕ) (gs:Lg) (hcl:ZA k gs) (o p j:ℕ) (hp:p < gs.length)
    (hj:j < k+p) (heq: ∀ y:Ff k → Bb,vl gs y (k+p)=vl gs y j)
    (aa: ∃ y y' : Ff k → Bb,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',ZA k gs' ∧ gs'.length+1 ≤ gs.length ∧
      ∀ y:Ff k → Bb,vl gs' y o' = vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (ZB k,[])).1.getD j (Stat.const false))
    ?_ aa
  intro y
  have ax: ∀ g' ∈ pre,Ok g' :=
    fun g' h=>(clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1:=inv_elim k (ofFn y) (by simp) pre _ _ ax (inv_id k y)
  refine ⟨(inv1.2 j).1,?_⟩
  rw [(inv1.2 j).2,heq y]
  show (Zu pre (ofFn y)).getD j false
    = (Zu (pre++g :: post) (ofFn y)).getD j false
  rw [wiresFrom_append,getD_wiresFrom (g :: post) (Zu pre (ofFn y)) j
    (by rw [length_wiresFrom];simp;omega)]
theorem drop_const (k:ℕ) (gs:Lg) (hcl:ZA k gs) (o p:ℕ) (c:Bb)
    (hp:p < gs.length) (heq: ∀ y:Ff k → Bb,vl gs y (k+p)=c)
    (aa: ∃ y y' : Ff k → Bb,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',ZA k gs' ∧ gs'.length+1 ≤ gs.length ∧
      ∀ y:Ff k → Bb,vl gs' y o' = vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y=>⟨trivial,(heq y).symm⟩) aa
abbrev ins {n:ℕ} (i:Ff (n+1)) (b:Bb) (y:Ff n → Bb):Ff (n+1) → Bb:=
  Fin.insertNth i b y
def passG (n:ℕ) (gs:Lg) (i:Ff (n+1)) (b:Bb):Lg:=
  (elim n gs (ZE n i b,[])).2
def IsC (n:ℕ) (gs:Lg) (i:Ff (n+1)) (b:Bb) (a:ℕ):Prop:=
  ∃ c,stF n gs i b a=Stat.const c
theorem inv_stF (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1)) (b:Bb)
    (y:Ff n → Bb):
    Inv n (ofFn y) (Zu gs (ofFn (ins i b y))) (elim n gs (ZE n i b,[])):=
  inv_elim n _ (by simp) gs _ _ (fun g hg=>(clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1))
    (b:Bb) (j:ℕ) (c:Bb) (h:stF n gs i b j=Stat.const c) (y:Ff n → Bb):
    vl gs (ins i b y) j=c:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (ZE n i b,[])).1.getD j (Stat.const false)=Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1))
    (b:Bb) (j q:ℕ) (h:stF n gs i b j=Stat.wire q) (y:Ff n → Bb):
    vl gs (ins i b y) j=vl (passG n gs i b) y q:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (ZE n i b,[])).1.getD j (Stat.const false)=Stat.wire q from h] at h1
  exact h1.symm
theorem st_gate (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1)) (b:Bb)
    (p:ℕ) (g:Gate) (hp:gs[p]? = some g):
    ∃ t,stF n gs i b (n+1+p)
      = (Zz g.op (n+t) (g.inputs.map (stF n gs i b))).2:=by
  have ae:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  have hL:(ZE n i b,([]:Lg)).1.length=n+1:=statAt_length n i b
  refine ⟨(elim n pre (ZE n i b,[])).2.length,?_⟩
  have e1:stF n (pre++g :: post) i b (n+1+pre.length)
      = (Zw n (elim n pre (ZE n i b,[])) g).1.getD (n+1+pre.length)
        (Stat.const false):=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2:(Zw n (elim n pre (ZE n i b,[])) g).1.getD (n+1+pre.length)
        (Stat.const false)
      = (Zz g.op (n+(elim n pre (ZE n i b,[])).2.length)
          (g.inputs.map fun a=>(elim n pre (ZE n i b,[])).1.getD a (Stat.const false))).2:=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len,hL])
  have e3:(g.inputs.map fun a=>(elim n pre (ZE n i b,[])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre++g :: post) i b):=
    map_congr_left (fun a ha=>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL];exact ae a ha)).symm)
  rw [e1,e2,e3]
theorem simp_allconst (op:GateOp) (t:ℕ) (ins:Ll Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (ad:ins.length ≤ 2)
    (h: ∀ s ∈ ins,∃ c,s=Stat.const c): ∃ c,(Zz op t ins).2=Stat.const c:=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      obtain ⟨c',rfl⟩:=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at ad
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      obtain ⟨c',rfl⟩:=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at ad
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
theorem st_allconst (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1))
    (b:Bb) (p:ℕ) (g:Gate) (hp:gs[p]? = some g)
    (h: ∀ a ∈ g.inputs,IsC n gs i b a):IsC n gs i b (n+1+p):=by
  obtain ⟨t,ht⟩:=st_gate n gs hcl i b p g hp
  have hn:=(hcl p g hp).nok
  obtain ⟨c,hc⟩:=simp_allconst g.op (n+t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht];exact hc⟩
theorem const_read (n:ℕ) (gs:Lg) (hcl:ZA (n+1) gs) (i:Ff (n+1))
    (b:Bb) (p:ℕ) (g:Gate) (hp:gs[p]? = some g) (a:ℕ) (ha:a ∈ g.inputs)
    (hc:stF n gs i b a=Stat.const (ZC g)):IsC n gs i b (n+1+p):=by
  have hL:(ZE n i b,([]:Lg)).1.length=n+1:=statAt_length n i b
  have h:=const_of_read n gs (ZE n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL];exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
section readerBlock1
variable {n:ℕ} {gs:Lg} {o:ℕ}
end readerBlock1
end Marked.Helpers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/PermInputs.lean. -/
namespace Marked.Helpers.PermInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wmap (n m:ℕ) (π:Ff n → Ff m) (w:ℕ):ℕ:=
  if h:w < n then (π ⟨w,h⟩:ℕ) else w - n+m
def ZN (n m:ℕ) (π:Ff n → Ff m) (g:Gate):Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩
def relabel (n m:ℕ) (π:Ff n → Ff m) (C:Circuit):Circuit:=
  ⟨C.gates.map (ZN n m π),wmap n m π C.output⟩
def step (w:Lb) (g:Gate):Lb:=
  w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def Rel (n m:ℕ) (π:Ff n → Ff m) (W W' : Lb):Prop:=
  n ≤ W.length ∧ W'.length+n=W.length+m ∧
    ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false
theorem rel_step (n m:ℕ) (π:Ff n → Ff m) (W W' : Lb) (g:Gate)
    (h:Rel n m π W W'):Rel n m π (step W g) (step W' (ZN n m π g)):=by
  obtain ⟨h1,h2,h3⟩:=h
  have hv:(ZN n m π g).op.eval
      ((ZN n m π g).inputs.map fun i=>W'.getD i false)
      = g.op.eval (g.inputs.map fun i=>W.getD i false):=by
    simp only [ZN,List.map_map]
    congr 1
    apply map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have ae:wmap n m π w < W'.length:=by
      unfold wmap
      split
      · have:=(π ⟨w,by assumption⟩).2;omega
      · omega
    rw [List.getD_append _ _ _ _ ae,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he:wmap n m π w=W'.length:=by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,getD_snoc_eq,getD_snoc_eq]
  · have cs:W'.length+1 ≤ wmap n m π w:=by
      unfold wmap
      split
      · omega
      · omega
    rw [getD_eq_default _ _ (by simp;omega),getD_eq_default _ _ (by simp;omega)]
theorem rel_fold (n m:ℕ) (π:Ff n → Ff m) (gs:Lg):
    ∀ W W' : Lb,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (ZN n m π)).foldl step W'):=by
  induction gs with
  | nil=>intro W W' h;exact h
  | cons g gs ih=>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)
theorem rel_init (n m:ℕ) (π:Ff n → Ff m) (x:Ff m → Bb):
    Rel n m π (ofFn (x ∘ π)) (ofFn x):=by
  refine ⟨by simp,by simp;omega,?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [getD_eq_getElem _ _ (by simp),getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [getD_eq_default _ _ (by simp),getD_eq_default _ _ (by simp;omega)]
theorem relabel_size {n m:ℕ} (π:Ff n → Ff m) (h:(Ff n → Bb) → Bb) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=>h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩:=hc
  refine ⟨relabel n m π C,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [ZN] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _=h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:=(rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
theorem snoc_swap (n:ℕ) (p:Ff (n+1)) (x:Ff (n+1) → Bb) (b:Bb):
    (Fin.snoc (fun j:Ff n=>x (Equiv.swap p (Fin.last n) j.castSucc)) b:
        Ff (n+1) → Bb) ∘ (Equiv.swap p (Fin.last n))
      = update x p b:=by
  funext j
  simp only [Function.comp_apply]
  by_cases hj:j=p
  · subst hj
    rw [Equiv.swap_apply_left,Fin.snoc_last,Function.update_self]
  · have hl:Equiv.swap p (Fin.last n) j ≠ Fin.last n:=by
      intro e
      apply hj
      have:=congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
    obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
    rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,update_of_ne hj]
theorem gate_elim_at (n:ℕ) (f:(Ff (n+1) → Bb) → Bb) (p:Ff (n+1)) (s:ℕ)
    (ak: ∃ x:Ff (n+1) → Bb,f (update x p (!x p)) ≠ f x)
    (aa: ∀ b:Bb,∃ x y:Ff (n+1) → Bb,
      f (update x p b) ≠ f (update y p b))
    (h:HasCircuitSize (n+1) f s):
    ∃ (b:Bb) (s' : ℕ),s' + 2 ≤ s ∧
      HasCircuitSize (n+1) (fun x=>f (update x p b)) s' := by
  set σ:Equiv.Perm (Ff (n+1)):=Equiv.swap p (Fin.last n) with hσ
  have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) s:=relabel_size (⇑σ) f s h
  have cG: ∀ x:Ff (n+1) → Bb,(x ∘ σ) ∘ σ=x:=by
    intro x;funext j;simp [hσ,Equiv.swap_apply_self]
  have cF:σ.symm (Fin.last n)=p:=by
    rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
  have aT: ∃ x:Ff (n+1) → Bb,
      (fun x=>f (x ∘ σ)) (update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x=>f (x ∘ σ)) x:=by
    obtain ⟨x0,hx0⟩:=ak
    refine ⟨x0 ∘ σ,?_⟩
    simp only
    rw [update_comp_equiv,cF,cG]
    have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by
      simp [hσ,Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have aD: ∀ b:Bb,∃ y y' : Ff n → Bb,
      (fun x=>f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
    intro b
    obtain ⟨x,y,hxy⟩:=aa b
    refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
    simp only
    rw [snoc_swap,snoc_swap]
    exact hxy
  obtain ⟨b,s',hs,h'⟩:=gate_elim_two n _ s aT aD hg
  refine ⟨b,s',hs,?_⟩
  have h'' := relabel_size (fun j:Ff n=>σ j.castSucc) _ s' h'
  have e:(fun x:Ff (n+1) → Bb=>
      (fun y:Ff n → Bb=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j:Ff n=>σ j.castSucc))
      = fun x=>f (update x p b):=by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Marked.Helpers.PermInputs
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/ForestElim.lean. -/
namespace Marked.Helpers.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Marked.Helpers.PermInputs
theorem one_gate_at (n:ℕ) (f:(Ff (n+1) → Bb) → Bb) (p:Ff (n+1)) (b:Bb)
    (s:ℕ)
    (ak: ∃ x:Ff (n+1) → Bb,f (update x p (!x p)) ≠ f x)
    (aa: ∃ x y:Ff (n+1) → Bb,
      f (update x p b) ≠ f (update y p b))
    (h:HasCircuitSize (n+1) f (s+1)):
    HasCircuitSize (n+1) (fun x=>f (update x p b)) s:=by
  set σ:Equiv.Perm (Ff (n+1)):=Equiv.swap p (Fin.last n) with hσ
  have hg:HasCircuitSize (n+1) (fun x=>f (x ∘ σ)) (s+1):=relabel_size (⇑σ) f _ h
  have cG: ∀ x:Ff (n+1) → Bb,(x ∘ σ) ∘ σ=x:=by
    intro x;funext j;simp [hσ,Equiv.swap_apply_self]
  have cF:σ.symm (Fin.last n)=p:=by
    rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
  have aT: ∃ x:Ff (n+1) → Bb,
      (fun x=>f (x ∘ σ)) (update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x=>f (x ∘ σ)) x:=by
    obtain ⟨x0,hx0⟩:=ak
    refine ⟨x0 ∘ σ,?_⟩
    simp only
    rw [update_comp_equiv,cF,cG]
    have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by
      simp [hσ,Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have aD: ∃ y y' : Ff n → Bb,
      (fun x=>f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x=>f (x ∘ σ)) (Fin.snoc y' b):=by
    obtain ⟨x,y,hxy⟩:=aa
    refine ⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
    simp only
    rw [snoc_swap,snoc_swap]
    exact hxy
  have h' := Marked.Helpers.gate_elim n _ b s aT aD hg
  have h'' := relabel_size (fun j:Ff n=>σ j.castSucc) _ s h'
  have e:(fun x:Ff (n+1) → Bb=>
      (fun y:Ff n → Bb=>(fun x=>f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j:Ff n=>σ j.castSucc))
      = fun x=>f (update x p b):=by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Marked.Helpers.Forest
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/Readers.lean. -/
namespace Marked.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.PermInputs
def Dep {m:ℕ} (f:(Ff m → Bb) → Bb) (p:Ff m):Prop:=
  ∃ x:Ff m → Bb,f (update x p (!x p)) ≠ f x
abbrev set2 {m:ℕ} (x:Ff m → Bb) (p:Ff m) (a:Bb) (q:Ff m) (b:Bb):
    Ff m → Bb:=
  update (update x p a) q b
def PairFunnel {m:ℕ} (f:(Ff m → Bb) → Bb) (p q:Ff m):Prop:=
  ∃ a b:Bb,∀ x:Ff m → Bb,
    f (set2 x p (!a) q b)=f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b))=f (set2 x p (!a) q (!b))
def Drop {m:ℕ} (f:(Ff m → Bb) → Bb) (y:Ff m) (b:Bb) (k s:ℕ):Prop:=
  ∃ s' : ℕ,s' + k ≤ s ∧ HasCircuitSize m (fun x=>f (update x y b)) s'
def Pays {m:ℕ} (f:(Ff m → Bb) → Bb) (y:Ff m) (s:ℕ):Prop:=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)
structure Least (m:ℕ) (f:(Ff m → Bb) → Bb) (gs:Lg) (o:ℕ):Prop where
  hcl:ZA m gs
  hev: ∀ x:Ff m → Bb,vl gs x o=f x
  hmin: ∀ (gs' : Lg) (o' : ℕ),ZA m gs' → (∀ x:Ff m → Bb,vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs:Lg) (p w:ℕ):Prop:= ∃ g,gs[p]? = some g ∧ w ∈ g.inputs
theorem Drop.mono {m:ℕ} {f:(Ff m → Bb) → Bb} {y:Ff m} {b:Bb} {k s k' s' : ℕ}
    (h:Drop f y b k s) (hk:k' ≤ k) (hs:s ≤ s'):Drop f y b k' s' := by
  obtain ⟨t,ht,hc⟩:=h
  exact ⟨t,by omega,hc⟩
theorem has_of_clean (k:ℕ) (gs:Lg) (o:ℕ) (hcl:ZA k gs):
    HasCircuitSize k (fun y=>vl gs y o) gs.length:=by
  refine ⟨⟨gs,o⟩,?_,le_refl _,fun y=>rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem reads_lt {k:ℕ} {gs:Lg} (hcl:ZA k gs) {q w:ℕ} (h:Reads gs q w):
    w < k+q:=by
  obtain ⟨g,hg,hw⟩:=h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs:Lg} {q w:ℕ} (h:Reads gs q w):q < gs.length:=by
  obtain ⟨g,hg,_⟩:=h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem vl_beyond {k:ℕ} (gs:Lg) (u:Ff k → Bb) (w:ℕ) (h:k+gs.length ≤ w):
    vl gs u w=false:=by
  unfold vl
  exact getD_eq_default _ _ (by rw [length_wiresFrom];simp;omega)
theorem vl_not {k:ℕ} (gs:Lg) (hcl:ZA k gs) (u:Ff k → Bb) (q:ℕ) (g:Gate)
    (hq:gs[q]? = some g) (j:ℕ) (hop:g.op=GateOp.not) (hin:g.inputs=[j]):
    vl gs u (k+q)= !vl gs u j:=by
  rw [vl_gate gs hcl u q g hq,hop,hin]
  rfl
theorem exists_least (m:ℕ) (f:(Ff m → Bb) → Bb) (s:ℕ)
    (aa: ∃ x y:Ff m → Bb,f x ≠ f y) (h:HasCircuitSize m f s):
    ∃ (gs:Lg) (o:ℕ),Least m f gs o ∧ gs.length ≤ s:=by
  classical
  have hc:=clean_of m f s aa h
  have aN: ∃ t,HasClean m f t:=⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩:=Nat.find_spec aN
  have dy:Nat.find aN ≤ s:=Nat.find_min' aN hc
  refine ⟨gs,o,⟨hcl,hev,?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:=Nat.find_min' aN ⟨gs',o',hc',le_refl _,he'⟩
  omega
theorem drop_dead (k:ℕ) (gs:Lg) (hcl:ZA k gs) (o p:ℕ) (hp:p < gs.length)
    (ho:o ≠ k+p) (hno: ∀ q,¬ Reads gs q (k+p))
    (aa: ∃ y y' : Ff k → Bb,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',ZA k gs' ∧ gs'.length+1 ≤ gs.length ∧
      ∀ y:Ff k → Bb,vl gs' y o' = vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:=⟨gs[p],List.getElem?_eq_getElem hp⟩
  have bg:0 < k+p:=by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩ <;> omega
  let g0:Gate:=⟨GateOp.and,[0,0]⟩
  let gs' := gs.set p g0
  have ad:gs'.length=gs.length:=by simp [gs']
  have aU:gs'[p]? = some g0:=by simp [gs',hp]
  have aJ: ∀ r,r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs',Ne.symm hr]
  have ag:ZA k gs' := by
    intro r g' aP
    by_cases az:r=p
    · subst az
      rw [aU] at aP
      cases aP
      exact Or.inr ⟨Or.inl rfl,0,0,bg,bg,rfl⟩
    · rw [aJ r az] at aP
      exact hcl r g' aP
  have aA: ∀ y:Ff k → Bb,∀ w,w ≠ k+p → vl gs' y w=vl gs y w:=by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih=>
      intro hw
      by_cases hwk:w < k
      · rw [vl_input gs' y w hwk,vl_input gs y w hwk]
      · obtain ⟨r,rfl⟩: ∃ r,w=k+r:=⟨w - k,by omega⟩
        have az:r ≠ p:=fun e=>hw (by rw [e])
        cases hr:gs[r]? with
        | none=>
          have hl:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega),vl_beyond gs y _ (by omega)]
        | some g' =>
          have aP:gs'[r]? = some g' := by rw [aJ r az];exact hr
          rw [vl_gate gs' ag y r g' aP,vl_gate gs hcl y r g' hr]
          congr 1
          apply map_congr_left
          intro a ha
          have ae:=(hcl r g' hr).lt a ha
          exact ih a ae (fun e=>hno r ⟨g',hr,e ▸ ha⟩)
  have bv: ∀ y:Ff k → Bb,vl gs' y (k+p)=vl gs' y 0:=by
    intro y
    rw [vl_gate gs' ag y p g0 aU]
    simp [g0,GateOp.eval]
  have aD: ∃ y y' : Ff k → Bb,vl gs' y o ≠ vl gs' y' o:=by
    obtain ⟨y,y',h⟩:=aa
    exact ⟨y,y',by rw [aA y o ho,aA y' o ho];exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩:=
    drop_alias k gs' ag o p 0 (by omega) bg bv aD
  exact ⟨gs'',o'',hc'',by omega,fun y=>by rw [he'' y,aA y o ho]⟩
section readerBlock2
variable {m:ℕ} {f:(Ff m → Bb) → Bb} {gs:Lg} {o:ℕ}
theorem Least.ncv (L:Least m f gs o) (aa: ∃ x y:Ff m → Bb,f x ≠ f y):
    ∃ y y' : Ff m → Bb,vl gs y o ≠ vl gs y' o:=by
  obtain ⟨x,y,h⟩:=aa
  exact ⟨x,y,by rw [L.hev,L.hev];exact h⟩
theorem Least.no_const (L:Least m f gs o) (aa: ∃ x y:Ff m → Bb,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (c:Bb): ¬ ∀ u:Ff m → Bb,vl gs u (m+p)=c:=by
  intro aQ
  obtain ⟨gs',o',hc',bf,he'⟩:=drop_const m gs L.hcl o p c hp aQ (L.ncv aa)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
theorem Least.no_alias (L:Least m f gs o) (aa: ∃ x y:Ff m → Bb,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (j:ℕ) (hj:j < m+p):
    ¬ ∀ u:Ff m → Bb,vl gs u (m+p)=vl gs u j:=by
  intro aQ
  obtain ⟨gs',o',hc',bf,he'⟩:=drop_alias m gs L.hcl o p j hp hj aQ (L.ncv aa)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
theorem Least.live (L:Least m f gs o) (aa: ∃ x y:Ff m → Bb,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (ho:o ≠ m+p): ∃ q,p < q ∧ Reads gs q (m+p):=by
  by_contra hno
  have cy: ∀ q,¬ Reads gs q (m+p):=by
    intro q hq
    by_cases hpq:p < q
    · exact hno ⟨q,hpq,hq⟩
    · have:=reads_lt L.hcl hq
      omega
  obtain ⟨gs',o',hc',bf,he'⟩:=drop_dead m gs L.hcl o p hp ho cy (L.ncv aa)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
end readerBlock2
theorem upd_ins {n:ℕ} (i:Ff (n+1)) (b:Bb) (x:Ff (n+1) → Bb):
    update x i b=ins i b (Fin.removeNth i x):=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n:ℕ} {f:(Ff (n+1) → Bb) → Bb} {gs:Lg} {o:ℕ}
    (hcl:ZA (n+1) gs) (hev: ∀ x:Ff (n+1) → Bb,vl gs x o=f x)
    (i:Ff (n+1)) (b c:Bb) (h:stF n gs i b o=Stat.const c) (x:Ff (n+1) → Bb):
    f (update x i b)=c:=by
  rw [upd_ins,← hev]
  exact st_val_const n gs hcl i b o c h _
theorem save (n:ℕ) (f:(Ff (n+1) → Bb) → Bb) (gs:Lg) (o:ℕ)
    (hcl:ZA (n+1) gs) (hev: ∀ x:Ff (n+1) → Bb,vl gs x o=f x)
    (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=by
  have hL:(ZE n i b,([]:Lg)).1.length=n+1:=statAt_length n i b
  have aw:=elim_count n (ZE n i b,[]) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g,hg,a,ha,c,hc⟩:=hS p hp
    refine ⟨g,hg,a,ha,?_,c,hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil,zero_add] at aw
  cases hst:stF n gs i b o with
  | const c=>
    exfalso
    obtain ⟨x,y,hxy⟩:=aa
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j=>
    have hc:ZA n (passG n gs i b):=
      clean_elim n (ofFn fun _:Ff n=>false) (by simp) gs _ _
        (fun g hg=>(clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp;simp at hp)
    have h2:=relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e:(fun x:Ff (n+1) → Bb=>f (update x i b))
        = fun x=>vl (passG n gs i b) (x ∘ Fin.succAbove i) j:=by
      funext x
      rw [upd_ins,← hev,st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length,aw,?_⟩
    rw [e]
    exact h2
section readerBlock3
variable {n:ℕ} {f:(Ff (n+1) → Bb) → Bb} {gs:Lg} {o:ℕ}
theorem Least.save (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=
  Marked.Helpers.Readers.save n f gs o L.hcl L.hev i b aa S hS
theorem Least.save2 (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p1 p2:ℕ) (h12:p1 ≠ p2) (h1:RC n gs i b p1) (h2:RC n gs i b p2):
    Drop f i b 2 gs.length:=by
  have:=L.save i b aa {p1,p2} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p1 p2 p3:ℕ) (h12:p1 ≠ p2) (h13:p1 ≠ p3) (h23:p2 ≠ p3)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3):
    Drop f i b 3 gs.length:=by
  have:=L.save i b aa {p1,p2,p3} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this
theorem Least.save4 (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p1 p2 p3 p4:ℕ) (h12:p1 ≠ p2) (h13:p1 ≠ p3) (h14:p1 ≠ p4)
    (h23:p2 ≠ p3) (h24:p2 ≠ p4) (h34:p3 ≠ p4)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3) (h4:RC n gs i b p4):
    Drop f i b 4 gs.length:=by
  have:=L.save i b aa {p1,p2,p3,p4} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have au:({p1,p2,p3,p4}: Finset ℕ).card=4:=by
    rw [Finset.card_insert_of_notMem (by simp [h12,h13,h14]),
      Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
  rwa [au] at this
theorem rc_input {gs:Lg} {q:ℕ} {i:Ff (n+1)} (b:Bb) (h:Reads gs q i):
    RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩:=h
  exact ⟨g,hg,i,hin,b,stF_self n gs i b⟩
theorem rc_of_reads {gs:Lg} {q w:ℕ} {i:Ff (n+1)} {b:Bb} (h:Reads gs q w)
    (hc:IsC n gs i b w):RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩:=h
  obtain ⟨c,hc⟩:=hc
  exact ⟨g,hg,w,hin,c,hc⟩
theorem Least.next (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p:ℕ) (hp:p < gs.length) (hc:IsC n gs i b (n+1+p)):
    ∃ q,p < q ∧ Reads gs q (n+1+p) ∧ RC n gs i b q:=by
  have af: ∃ x y:Ff (n+1) → Bb,f x ≠ f y:=by
    obtain ⟨x,y,h⟩:=aa
    exact ⟨_,_,h⟩
  have ho:o ≠ n+1+p:=by
    intro e
    obtain ⟨c,hc'⟩:=hc
    obtain ⟨x,y,hxy⟩:=aa
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q,hpq,hr⟩:=L.live af p hp ho
  exact ⟨q,hpq,hr,rc_of_reads hr hc⟩
end readerBlock3
end Marked.Helpers.Readers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/ReadersPat.lean. -/
namespace Marked.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
theorem gate_cases {k:ℕ} (gs:Lg) (hcl:ZA k gs) (q:ℕ) (g:Gate)
    (hq:gs[q]? = some g) (a:ℕ) (ha:a ∈ g.inputs):
    (g.op=GateOp.not ∧ g.inputs=[a] ∧ ∀ u:Ff k → Bb,vl gs u (k+q)= !vl gs u a) ∨
    ∃ w,(g.inputs=[a,w] ∨ g.inputs=[w,a]) ∧
      ((g.op=GateOp.and ∧ ∀ u:Ff k → Bb,vl gs u (k+q)=(vl gs u a&&vl gs u w)) ∨
       (g.op=GateOp.or ∧ ∀ u:Ff k → Bb,vl gs u (k+q)=(vl gs u a||vl gs u w))):=by
  rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
  · left
    have e:a=j:=by rw [hin] at ha;simpa using ha
    subst e
    exact ⟨hop,hin,fun u=>vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e:a=j ∨ a=j' := by rw [hin] at ha;simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j',Or.inl hin,?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop,fun u=>by rw [vl_gate gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop,fun u=>by rw [vl_gate gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
    · subst e
      refine ⟨j,Or.inr hin,?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop,fun u=> ?_⟩
        rw [vl_gate gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop,fun u=> ?_⟩
        rw [vl_gate gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
          Bool.or_false]
        exact Bool.or_comm _ _
section readerBlock4
variable {m:ℕ} {f:(Ff m → Bb) → Bb} {gs:Lg} {o:ℕ}
theorem Least.no_tri (L:Least m f gs o) (aa: ∃ x y:Ff m → Bb,f x ≠ f y) (p q a:ℕ)
    (hpa:Reads gs p a) (hqa:Reads gs q a) (cE:Reads gs q (m+p)):False:=by
  obtain ⟨gp,hgp,hap⟩:=hpa
  obtain ⟨gq,hgq,haq⟩:=hqa
  obtain ⟨gq',hgq',hpq⟩:=cE
  have e:gq' = gq:=by rw [hgq] at hgq';exact (Option.some.inj hgq').symm
  subst e
  have cN:a < m+p:=(L.hcl p gp hgp).lt a hap
  have bn:m+p < m+q:=(L.hcl q gq' hgq).lt _ hpq
  have av:q < gs.length:=(List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw:w=m+p:=by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
      · exact L.no_const aa q av false (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> rfl)
      · exact L.no_const aa q av true (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> rfl)
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩ <;> rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
      · exact L.no_alias aa q av (m+p) bn (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias aa q av a (by omega) (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias aa q av a (by omega) (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias aa q av (m+p) bn (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
end readerBlock4
section readerBlock5
variable {n:ℕ} {f:(Ff (n+1) → Bb) → Bb} {gs:Lg} {o:ℕ}
theorem isC_reader (hcl:ZA (n+1) gs) (i:Ff (n+1)) (p:ℕ) (gp:Gate)
    (hgp:gs[p]? = some gp) (hip:(i:ℕ) ∈ gp.inputs) (b:Bb)
    (h:gp.op=GateOp.not ∨ b=ZC gp):IsC n gs i b (n+1+p):=by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha,← hip]
      exact ⟨b,stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i)
    (hc:IsC n gs i b (n+1+p)):Drop f i b 3 gs.length:=by
  have af: ∃ x y:Ff (n+1) → Bb,f x ≠ f y:=by
    obtain ⟨x,y,h⟩:=aa
    exact ⟨_,_,h⟩
  obtain ⟨J,hJp,hJr,hJrc⟩:=L.next i b aa p (reads_len hp) hc
  have cX:J ≠ q:=by
    rintro rfl
    exact L.no_tri af p J i hp hq hJr
  exact L.save3 i b aa p q J hpq (by omega) (Ne.symm cX) (rc_input b hp) (rc_input b hq) hJrc
theorem Least.fourth (L:Least (n+1) f gs o) (i:Ff (n+1)) (b:Bb)
    (aa: ∃ x y:Ff (n+1) → Bb,f (update x i b) ≠ f (update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i)
    (bG:IsC n gs i b (n+1+p)) (hcq:IsC n gs i b (n+1+q)):
    Drop f i b 4 gs.length:=by
  have af: ∃ x y:Ff (n+1) → Bb,f x ≠ f y:=by
    obtain ⟨x,y,h⟩:=aa
    exact ⟨_,_,h⟩
  obtain ⟨J1,h1p,h1r,h1rc⟩:=L.next i b aa p (reads_len hp) bG
  obtain ⟨J2,h2q,h2r,h2rc⟩:=L.next i b aa q (reads_len hq) hcq
  have h1q:J1 ≠ q:=by
    rintro rfl
    exact L.no_tri af p J1 i hp hq h1r
  have h2p:J2 ≠ p:=by
    rintro rfl
    exact L.no_tri af q J2 i hq hp h2r
  by_cases h12:J1=J2
  · have h2r' : Reads gs J1 (n+1+q):=by rw [h12];exact h2r
    have h2q' : q < J1:=by rw [h12];exact h2q
    obtain ⟨gJ,hgJ,hinp⟩:=h1r
    obtain ⟨gJ',hgJ',hinq⟩:=h2r'
    have e:gJ' = gJ:=gate_eq hgJ' hgJ rfl
    subst e
    have dh:IsC n gs i b (n+1+J1):=st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha=>by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n+1+p) (n+1+q) a hinp hinq (by omega) ha
        with e | e
      · rw [e];exact bG
      · rw [e];exact hcq)
    obtain ⟨K,hKJ,_,hKrc⟩:=L.next i b aa J1 (List.getElem?_eq_some_iff.1 hgJ).1 dh
    exact L.save4 i b aa p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b aa p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc
theorem Least.two_readers (L:Least (n+1) f gs o) (i:Ff (n+1))
    (aa: ∀ b:Bb,∃ x y:Ff (n+1) → Bb,
      f (update x i b) ≠ f (update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i):Pays f i gs.length:=by
  obtain ⟨gp,hgp,hip⟩:=hp
  obtain ⟨gq,hgq,hiq⟩:=hq
  have hp:Reads gs p i:=⟨gp,hgp,hip⟩
  have hq:Reads gs q i:=⟨gq,hgq,hiq⟩
  have cp:=isC_reader L.hcl i p gp hgp hip
  have cq:=isC_reader L.hcl i q gq hgq hiq
  by_cases hnp:gp.op=GateOp.not
  · exact Or.inl ⟨L.third i false (aa false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (aa true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq:gq.op=GateOp.not
  · exact Or.inl ⟨L.third i false (aa false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (aa true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb:ZC gp=ZC gq
  · cases hc:ZC gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (aa false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb,hc]))),
        L.save2 i true (aa true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (aa false) p q hpq (rc_input false hp)
        (rc_input false hq),L.fourth i true (aa true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb,hc])))⟩)
  · have key: ∀ b,Drop f i b 3 gs.length:=by
      intro b
      by_cases hb:b=ZC gp
      · exact L.third i b (aa b) p q hpq hp hq (cp b (Or.inr hb))
      · have dd:b=ZC gq:=by
          revert hb hfb
          cases b <;> cases ZC gp <;> cases ZC gq <;> simp
        exact L.third i b (aa b) q p (Ne.symm hpq) hq hp (cq b (Or.inr dd))
    exact Or.inl ⟨key false,key true⟩
theorem Least.not_two_readers (L:Least (n+1) f gs o) (i:Ff (n+1))
    (aa: ∀ b:Bb,∃ x y:Ff (n+1) → Bb,
      f (update x i b) ≠ f (update y i b))
    (r:ℕ) (g:Gate) (hr:gs[r]? = some g) (hop:g.op=GateOp.not)
    (hin:(i:ℕ) ∈ g.inputs) (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p (n+1+r))
    (hq:Reads gs q (n+1+r)):Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length:=by
  have key: ∀ b,Drop f i b 3 gs.length:=by
    intro b
    have hc:=isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have cR:=reads_lt L.hcl hp
    have dD:=reads_lt L.hcl hq
    exact L.save3 i b (aa b) r p q (by omega) (by omega) hpq (rc_input b ⟨g,hr,hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false,key true⟩
end readerBlock5
end Marked.Helpers.Readers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/ReadersFunnel.lean. -/
namespace Marked.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
theorem set2_p {m:ℕ} (x:Ff m → Bb) {p q:Ff m} (h:p ≠ q) (a b:Bb):
    set2 x p a q b p=a:=by
  simp [set2,update_of_ne h]
theorem set2_q {m:ℕ} (x:Ff m → Bb) (p q:Ff m) (a b:Bb):
    set2 x p a q b q=b:=by
  simp [set2]
theorem set2_o {m:ℕ} (x:Ff m → Bb) (p q:Ff m) (a b:Bb) (i:Ff m) (hp:i ≠ p)
    (hq:i ≠ q):set2 x p a q b i=x i:=by
  simp [set2,update_of_ne hp,update_of_ne hq]
section readerBlock6
variable {n:ℕ} {f:(Ff (n+1) → Bb) → Bb} {gs:Lg} {o:ℕ}
end readerBlock6
end Marked.Helpers.Readers
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnPlan.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
def rd (N p a w:ℕ):ℕ:=if w < N+p then w else if w=N+p then a else w - 1
def rdel (N p a:ℕ) (gs:Lg):Lg:=
  gs.take p++(gs.drop (p+1)).map fun g=>⟨g.op,g.inputs.map (rd N p a)⟩
def ZQ (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg) (j:ℕ):Prop:=
  ∃ g,gs[j]? = some g ∧ (g.op=GateOp.not ∨
    (g.op=GateOp.or ∧ ∀ x:Ff N → Bb,vl gs x (N+j)=true → F x=true))
def ZH (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg) (t:ℕ):Prop:=
  t ≤ gs.length ∧ ∀ j,gs.length ≤ j+t → j < gs.length → ZQ N F gs j
def StmtLift:Prop:=
  ∀ (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg) (o p l h:ℕ) (g:Gate),
    Least N F gs o → (∃ x y:Ff N → Bb,F x ≠ F y) →
    gs[p]? = some g → g.op=GateOp.or → (g.inputs=[l,h] ∨ g.inputs=[h,l]) →
    (∀ x:Ff N → Bb,vl gs x h=true → F x=true) →
    Least N F (rdel N p l gs++[⟨GateOp.or,[rd N p l o,h]⟩]) (N+(gs.length - 1)) ∧
    (¬ ZQ N F gs p → ∀ t,ZH N F gs t →
      ZH N F (rdel N p l gs++[⟨GateOp.or,[rd N p l o,h]⟩]) (t+1))
def StmtXMove:Prop:=
  ∀ (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg) (o p p' l q h:ℕ) (g g' : Gate),
    Least N F gs o → (∃ x y:Ff N → Bb,F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op=GateOp.and → (g.inputs=[l,h] ∨ g.inputs=[h,l]) →
    gs[p']? = some g' → g'.op=GateOp.and → (g'.inputs=[q,h] ∨ g'.inputs=[h,q]) →
    (∀ x:Ff N → Bb,vl gs x h=false → F x=true) →
    ∃ (gs' : Lg) (o' : ℕ),Least N F gs' o' ∧
      ∀ t,ZH N F gs t → ZH N F gs' (t+2)
def StmtExch:Prop:=
  ∀ (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg) (o h:ℕ) (T:Finset ℕ),
    ZA N gs → (∀ x:Ff N → Bb,vl gs x o=F x) → (∃ x y:Ff N → Bb,F x ≠ F y) →
    (∀ x:Ff N → Bb,vl gs x h=false → F x=true) →
    (∀ t ∈ T,Reads gs t h ∨ ∃ (r:ℕ) (g:Gate),gs[r]? = some g ∧
      (g.op=GateOp.or ∨ g.op=GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N+r)) →
    ∃ (gs' : Lg) (o' : ℕ),ZA N gs' ∧ (∀ x:Ff N → Bb,vl gs' x o' = F x) ∧
      gs'.length+T.card ≤ gs.length+2
def zeroOn {N:ℕ} (D:Finset (Ff N)) (x:Ff N → Bb):Ff N → Bb:=
  fun i=>if i ∈ D then false else x i
structure DeepHyp {N:ℕ} (F:(Ff N → Bb) → Bb) (D:Finset (Ff N)):Prop where
  nc: ∀ y ∈ D,∀ b:Bb,∃ x x' : Ff N → Bb,
    F (update x y b) ≠ F (update x' y b)
  nf: ∀ y ∈ D,∀ y' ∈ D,y ≠ y' → ¬ PairFunnel F y y'
  win: ∀ y ∈ D,∀ x:Ff N → Bb,F (zeroOn D x)=false →
    ∃ x' : Ff N → Bb,(∀ i,i ∉ D → x' i=x i) ∧ x' y=false ∧ F x' = false ∧
      F (update x' y true)=true
  mono: ∀ x:Ff N → Bb,F (zeroOn D x)=true → F x=true
  zero:F (fun _=>false)=false
def IsLit (N:ℕ) (gs:Lg) (y:Ff N) (l:ℕ):Prop:=
  l=(y:ℕ) ∨ ∃ pn,l=N+pn ∧ gs[pn]? = some ⟨GateOp.not,[(y:ℕ)]⟩
def DFree {N:ℕ} (D:Finset (Ff N)) (gs:Lg) (h:ℕ):Prop:=
  ∀ y ∈ D,y ∉ (Zy gs (Zv N)).getD h ∅
def ZJ {N:ℕ} (D:Finset (Ff N)) (gs:Lg):Prop:=
  (∀ y ∈ D,∀ p q:ℕ,Reads gs p (y:ℕ) → Reads gs q (y:ℕ) → p=q) ∧
  (∀ y ∈ D,∀ pn:ℕ,gs[pn]? = some ⟨GateOp.not,[(y:ℕ)]⟩ →
    ∀ p q:ℕ,Reads gs p (N+pn) → Reads gs q (N+pn) → p=q)
def Front {N:ℕ} (D:Finset (Ff N)) (gs:Lg) (p:ℕ) (g:Gate) (y:Ff N)
    (l h:ℕ):Prop:=
  gs[p]? = some g ∧ (g.op=GateOp.and ∨ g.op=GateOp.or) ∧
    (g.inputs=[l,h] ∨ g.inputs=[h,l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def ZP:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (D:Finset (Ff (n+1))) (gs:Lg)
    (o:ℕ),DeepHyp F D → D.Nonempty → Least (n+1) F gs o → ZJ D gs →
    ∃ (p:ℕ) (g:Gate) (y:Ff (n+1)) (l h:ℕ),Front D gs p g y l h ∧ o ≠ n+1+p
def ZR:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (D:Finset (Ff (n+1))) (gs:Lg)
    (o p:ℕ) (g:Gate) (y:Ff (n+1)) (l h:ℕ),
    DeepHyp F D → Least (n+1) F gs o → ZJ D gs → Front D gs p g y l h →
    (g.op=GateOp.or → ∀ x:Ff (n+1) → Bb,vl gs x h=true → F x=true) ∧
    (g.op=GateOp.and →
      (∀ x:Ff (n+1) → Bb,vl gs x h=false → F x=true) ∧ n+1 ≤ h)
def StmtTwo:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (D:Finset (Ff (n+1))) (gs:Lg)
    (o p:ℕ) (g:Gate) (y:Ff (n+1)) (l h:ℕ),
    DeepHyp F D → Least (n+1) F gs o → ZJ D gs → Front D gs p g y l h →
    g.op=GateOp.and → (∃ r,r ≠ p ∧ Reads gs r h) →
    ∃ (r:ℕ) (g' : Gate) (q:ℕ),r ≠ p ∧ gs[r]? = some g' ∧ g'.op=GateOp.and ∧
      (g'.inputs=[q,h] ∨ g'.inputs=[h,q]) ∧
      ∀ t,Reads gs t h → t=p ∨ t=r
def StmtAnd:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (gs:Lg) (o p ph l:ℕ) (g:Gate)
    (y:Ff (n+1)),
    Least (n+1) F gs o →
    (∀ b:Bb,∃ x x' : Ff (n+1) → Bb,
      F (update x y b) ≠ F (update x' y b)) →
    Dep F y → gs[p]? = some g → g.op=GateOp.and →
    (g.inputs=[l,n+1+ph] ∨ g.inputs=[n+1+ph,l]) → IsLit (n+1) gs y l →
    ph < gs.length → (∀ t,Reads gs t (n+1+ph) → t=p) →
    o ≠ n+1+p → o ≠ n+1+ph →
    (l=(y:ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y:ℕ) → Drop F y true 4 gs.length)
def StmtExt:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (D:Finset (Ff (n+1))) (s:ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n+1) F s →
    ∃ (gs:Lg) (o:ℕ),Least (n+1) F gs o ∧ gs.length ≤ s ∧
      (¬ ZJ D gs ∨
        ∃ (p:ℕ) (g:Gate) (y:Ff (n+1)) (l h:ℕ),Front D gs p g y l h ∧
          g.op=GateOp.and ∧ n+1 ≤ h ∧ o ≠ n+1+p ∧ ∀ t,Reads gs t h → t=p)
def StmtML:Prop:=
  ∀ (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (D:Finset (Ff (n+1))) (s:ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n+1) F s →
    ∃ y ∈ D,
      (∃ s' : ℕ,s' + 3 ≤ s ∧
        HasCircuitSize (n+1) (fun x=>F (update x y false)) s') ∨
      (∃ s' : ℕ,s' + 4 ≤ s ∧
        HasCircuitSize (n+1) (fun x=>F (update x y true)) s')
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnModel.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem rdel_length (N p a:ℕ) (gs:Lg) (hp:p < gs.length):
    (rdel N p a gs).length+1=gs.length:=by
  simp [rdel];omega
theorem rdel_get_lt (N p a:ℕ) (gs:Lg) (hp:p < gs.length) (j:ℕ) (hj:j < p):
    (rdel N p a gs)[j]? = gs[j]? := by
  unfold rdel
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_take_of_lt hj]
theorem rdel_get_ge (N p a:ℕ) (gs:Lg) (hp:p < gs.length) (j:ℕ) (hj:p ≤ j):
    (rdel N p a gs)[j]? =
      (gs[j+1]?).map fun g=>(⟨g.op,g.inputs.map (rd N p a)⟩:Gate):=by
  unfold rdel
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_take,List.getElem?_map,List.getElem?_drop]
  congr 2
  omega
theorem vl_append_lt {N:ℕ} (gs gs' : Lg) (x:Ff N → Bb) (w:ℕ)
    (hw:w < N+gs.length):vl (gs++gs') x w=vl gs x w:=by
  unfold vl
  rw [wiresFrom_append,getD_wiresFrom _ _ w (by rw [length_wiresFrom];simp;omega)]
theorem rd_lt (N p a w:ℕ) (hw:w < N+p):rd N p a w=w:=by
  simp [rd,hw]
theorem rd_eq (N p a:ℕ):rd N p a (N+p)=a:=by
  simp [rd]
theorem rd_gt (N p a w:ℕ) (hw:N+p < w):rd N p a w=w - 1:=by
  unfold rd
  split_ifs <;> omega
theorem rdel_clean (N p a:ℕ) (gs:Lg) (hcl:ZA N gs) (hp:p < gs.length)
    (ha:a < N+p):ZA N (rdel N p a gs):=by
  intro j g hj
  by_cases hjp:j < p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0,hg0,rfl⟩:=Option.map_eq_some_iff.1 hj
    have hc:=hcl (j+1) g0 hg0
    have bC: ∀ i,i < N+(j+1) → rd N p a i < N+j:=by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
    · exact Or.inl ⟨h1,rd N p a i,bC i hi,by simp [h2]⟩
    · exact Or.inr ⟨h1,rd N p a i,rd N p a k,bC i hi,bC k hk,by simp [h2]⟩
theorem rdel_prefix (N p a:ℕ) (gs:Lg) (hcl:ZA N gs) (hp:p < gs.length)
    (ha:a < N+p) (x:Ff N → Bb):
    ∀ w:ℕ,w < N+p → vl (rdel N p a gs) x w=vl gs x w:=by
  have ag:=rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    intro hw
    by_cases hwN:w < N
    · rw [vl_input _ x w hwN,vl_input _ x w hwN]
    · obtain ⟨j,rfl⟩: ∃ j,w=N+j:=⟨w - N,by omega⟩
      have hj:j < p:=by omega
      obtain ⟨g,hg⟩: ∃ g,gs[j]? = some g:=⟨gs[j],List.getElem?_eq_getElem (by omega)⟩
      have ab:(rdel N p a gs)[j]? = some g:=by rw [rdel_get_lt N p a gs hp j hj,hg]
      rw [vl_gate _ ag x j g ab,vl_gate _ hcl x j g hg]
      congr 1
      apply map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have:=(hcl j g hg).lt i hi;omega)
theorem rdel_all (N p a:ℕ) (gs:Lg) (hcl:ZA N gs) (hp:p < gs.length)
    (ha:a < N+p) (x:Ff N → Bb) (hx:vl gs x (N+p)=vl gs x a):
    ∀ w:ℕ,vl (rdel N p a gs) x (rd N p a w)=vl gs x w:=by
  have ag:=rdel_clean N p a gs hcl hp ha
  have ad:=rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    rcases lt_trichotomy w (N+p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact rdel_prefix N p a gs hcl hp ha x w hw
    · rw [rd_eq,hx]
      exact rdel_prefix N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j,rfl⟩: ∃ j,w=N+(j+1):=⟨w - N - 1,by omega⟩
      have e:N+(j+1) - 1=N+j:=by omega
      rw [e]
      by_cases aV:j+1 < gs.length
      · obtain ⟨g,hg⟩: ∃ g,gs[j+1]? = some g:=⟨gs[j+1],List.getElem?_eq_getElem aV⟩
        have ab:(rdel N p a gs)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
          rw [rdel_get_ge N p a gs hp j (by omega),hg];rfl
        rw [vl_gate _ ag x j _ ab,vl_gate _ hcl x (j+1) g hg]
        simp only [List.map_map]
        congr 1
        apply map_congr_left
        intro i hi
        exact ih i ((hcl (j+1) g hg).lt i hi)
      · rw [vl_beyond _ x _ (by omega),vl_beyond _ x _ (by omega)]
theorem ZH.zero (N:ℕ) (F:(Ff N → Bb) → Bb) (gs:Lg):ZH N F gs 0:=
  ⟨Nat.zero_le _,fun j h1 h2=>absurd h2 (by omega)⟩
theorem ZH.le {N:ℕ} {F:(Ff N → Bb) → Bb} {gs:Lg} {t:ℕ}
    (h:ZH N F gs t):t ≤ gs.length:=h.1
theorem ZH.lt_of_not {N:ℕ} {F:(Ff N → Bb) → Bb} {gs:Lg} {t p:ℕ}
    (h:ZH N F gs t) (hp:p < gs.length) (hn: ¬ ZQ N F gs p):p+t < gs.length:=by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem tailGE_rdel_app (N:ℕ) (F:(Ff N → Bb) → Bb) (gs new:Lg) (p a t:ℕ)
    (S:(Ff N → Bb) → Prop) (hcl:ZA N gs) (hp:p < gs.length) (ha:a < N+p)
    (ht:ZH N F gs t) (bE:p+t < gs.length)
    (hS: ∀ x,S x → vl gs x (N+p)=vl gs x a) (hF: ∀ x,¬ S x → F x=true)
    (ao: ∀ i,i < new.length → ZQ N F (rdel N p a gs++new) (gs.length - 1+i)):
    ZH N F (rdel N p a gs++new) (t+new.length):=by
  have ad:=rdel_length N p a gs hp
  have bf:(rdel N p a gs++new).length=gs.length - 1+new.length:=by
    simp;omega
  refine ⟨by rw [bf];omega,?_⟩
  intro j h1 h2
  rw [bf] at h1 h2
  by_cases hj:gs.length - 1 ≤ j
  · have:=ao (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1+(j - (gs.length - 1))=j by omega] at this
  · have ar:=ht.2 (j+1) (by omega) (by omega)
    obtain ⟨g,hg,hop⟩:=ar
    have bk:(rdel N p a gs++new)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
      rw [List.getElem?_append_left (by omega),rdel_get_ge N p a gs hp j (by omega),hg];rfl
    refine ⟨_,bk,?_⟩
    rcases hop with hop | ⟨hop,aj⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop,fun x hx=> ?_⟩
      by_cases hSx:S x
      · apply aj x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N+(j+1)),
          rd_gt N p a _ (by omega),show N+(j+1) - 1=N+j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N+j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N:ℕ} {F:(Ff N → Bb) → Bb} {gs gs0:Lg} {o o0:ℕ}
    (h0:Least N F gs0 o0) (hcl:ZA N gs) (hev: ∀ x,vl gs x o=F x)
    (hle:gs.length ≤ gs0.length):Least N F gs o:=
  ⟨hcl,hev,fun gs' o' hc he=>le_trans hle (h0.hmin gs' o' hc he)⟩
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnExt.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem deepHyp_nc {N:ℕ} {F:(Ff N → Bb) → Bb} {D:Finset (Ff N)}
    (hD:DeepHyp F D) (ah:D.Nonempty): ∃ x y:Ff N → Bb,F x ≠ F y:=by
  obtain ⟨y,hy⟩:=ah
  obtain ⟨x,x',h⟩:=hD.nc y hy false
  exact ⟨_,_,h⟩
theorem deepHyp_dep {N:ℕ} {F:(Ff N → Bb) → Bb} {D:Finset (Ff N)}
    (hD:DeepHyp F D) {y:Ff N} (hy:y ∈ D):Dep F y:=by
  have h0:F (zeroOn D (fun _=>false))=false:=by
    have:zeroOn D (fun _:Ff N=>false)=fun _=>false:=by
      funext i;simp [zeroOn]
    rw [this];exact hD.zero
  obtain ⟨x',-,hx'y,hF,hF'⟩:=hD.win y hy _ h0
  refine ⟨x',?_⟩
  rw [hx'y,hF,show (!false)=true from rfl,hF']
  simp
theorem least_len {N:ℕ} {F:(Ff N → Bb) → Bb} {gs gs' : Lg} {o o' : ℕ}
    (L:Least N F gs o) (L' : Least N F gs' o'):gs.length=gs'.length:=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem vl_bin {N:ℕ} (gs:Lg) (hcl:ZA N gs) (x:Ff N → Bb) (p l h:ℕ)
    (g:Gate) (hg:gs[p]? = some g) (hin:g.inputs=[l,h] ∨ g.inputs=[h,l]):
    (g.op=GateOp.or → vl gs x (N+p)=(vl gs x l||vl gs x h)) ∧
    (g.op=GateOp.and → vl gs x (N+p)=(vl gs x l&&vl gs x h)):=by
  rw [vl_gate gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval,Bool.or_comm,Bool.and_comm]
theorem not_tailOK_or {n:ℕ} {F:(Ff (n+1) → Bb) → Bb} {D:Finset (Ff (n+1))}
    {gs:Lg} {o p:ℕ} {g:Gate} {y:Ff (n+1)} {l h:ℕ}
    (hD:DeepHyp F D) (L:Least (n+1) F gs o) (hf:Front D gs p g y l h)
    (hop:g.op=GateOp.or): ¬ ZQ (n+1) F gs p:=by
  obtain ⟨hg,-,hin,hy,hlit,-⟩:=hf
  rintro ⟨g',ab,hop' | ⟨-,aj⟩⟩
  · rw [hg] at ab;cases ab;rw [hop] at hop';cases hop'
  · rw [hg] at ab;cases ab
    have key: ∀ b:Bb,(∀ x:Ff (n+1) → Bb,x y=b → vl gs x l=true) → False:=by
      intro b hb
      obtain ⟨x,x',ah⟩:=hD.nc y hy b
      have: ∀ z:Ff (n+1) → Bb,F (update z y b)=true:=by
        intro z
        apply aj
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop,hb _ (by simp)]
        rfl
      exact ah (by rw [this,this])
    rcases hlit with rfl | ⟨pn,rfl,hpn⟩
    · apply key true
      intro x hx
      rw [vl_input gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl,vl_input gs x y y.isLt]
      simpa using hx
theorem stmtExt (hLift:StmtLift) (hX:StmtXMove) (hFront:ZP) (hWin:ZR)
    (hTwo:StmtTwo):StmtExt:=by
  classical
  intro n F D s hD ah hs
  have aa:=deepHyp_nc hD ah
  obtain ⟨gs0,o0,L0,bH⟩:=exists_least (n+1) F s aa hs
  let P:ℕ → Prop:=fun t=> ∃ (gs:Lg) (o:ℕ),Least (n+1) F gs o ∧
    ZH (n+1) F gs t
  have cZ:P 0:=⟨gs0,o0,L0,ZH.zero _ _ _⟩
  have bw: ∀ t,P t → t ≤ gs0.length:=by
    rintro t ⟨gs,o,L,ht⟩
    exact (least_len L L0) ▸ ht.le
  set M:=Nat.findGreatest P gs0.length with hM
  obtain ⟨gs,o,L,ht⟩:P M:=Nat.findGreatest_spec (Nat.zero_le _) cZ
  have bU: ∀ t,P t → t ≤ M:=fun t h=>Nat.le_findGreatest (bw t h) h
  refine ⟨gs,o,L,by rw [least_len L L0];exact bH,?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone,hnoand⟩:=hstop
  obtain ⟨p,g,y,l,h,hf,hop⟩:=hFront n F D gs o hD ah L hone
  have hw:=hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg,hor,hin,-,-,-⟩:=id hf
  rcases hor with hand | hor
  ·
    obtain ⟨aj,hhN⟩:=hw.2 hand
    obtain ⟨t,htr,ca⟩:=hnoand p g y l h hf hand hhN hop
    obtain ⟨r,g',q,az,ab,hand',hin',-⟩:=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t,ca,htr⟩
    obtain ⟨gs',o',L',ht'⟩:P (M+2):=by
      rcases lt_or_gt_of_ne az with ae | ae
      · obtain ⟨gs',o',L',ht'⟩:=
          hX (n+1) F gs o r p q l h g' g L aa ae ab hand' hin' hg hand hin aj
        exact ⟨gs',o',L',ht' M ht⟩
      · obtain ⟨gs',o',L',ht'⟩:=
          hX (n+1) F gs o p r l q h g g' L aa ae hg hand hin ab hand' hin' aj
        exact ⟨gs',o',L',ht' M ht⟩
    have:=bU _ ⟨gs',o',L',ht'⟩
    omega
  ·
    have aj:=hw.1 hor
    obtain ⟨L',ht'⟩:=hLift (n+1) F gs o p l h g L aa hg hor hin aj
    have:=bU _ ⟨_,_,L',ht' (not_tailOK_or hD L hf hor) M ht⟩
    omega
theorem stmtML (hAnd:StmtAnd) (hExt:StmtExt):StmtML:=by
  intro n F D s hD ah hs
  have aa:=deepHyp_nc hD ah
  obtain ⟨gs,o,L,hls,halt⟩:=hExt n F D s hD ah hs
  rcases halt with hone | ⟨p,g,y,l,h,hf,hand,hhN,hop,honly⟩
  · simp only [ZJ,not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y,hy,p,q,hp,hq,hpq⟩ | ⟨y,hy,pn,hpn,p,q,hp,hq,hpq⟩
    · refine ⟨y,hy,?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3,-⟩ | ⟨h4,-⟩ | ⟨-,h4⟩
      · exact Or.inl (h3.mono le_rfl hls)
      · exact Or.inl (h4.mono (by omega) hls)
      · exact Or.inr (h4.mono le_rfl hls)
    · refine ⟨y,hy,Or.inl ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg,-,hin,hy,hlit,hfree⟩:=hf
    refine ⟨y,hy,?_⟩
    have cS:Reads gs p h:=⟨g,hg,by rcases hin with e | e <;> rw [e] <;> simp⟩
    have cv:=reads_lt L.hcl cS
    have dp:=reads_len cS
    have ak:=deepHyp_dep hD hy
    have dl:o ≠ h:=by
      rintro rfl
      obtain ⟨x,hx⟩:=ak
      apply hx
      rw [← L.hev,← L.hev]
      exact (agree_wiresFrom (update x y (!x y)) x gs _ _ _
        (agree_inputs _ _)).2.2 o (by
          intro k hk
          have:k ≠ y:=fun e=>hfree y hy (e ▸ hk)
          simp [update_of_ne this])
    obtain ⟨ph,rfl⟩: ∃ ph,h=n+1+ph:=⟨h - (n+1),by omega⟩
    have hA:=hAnd n F gs o p ph l g y L (hD.nc y hy) ak hg hand hin hlit (by omega)
      honly hop dl
    by_cases hl:l=(y:ℕ)
    · exact Or.inl ((hA.1 hl).mono le_rfl hls)
    · exact Or.inr ((hA.2 hl).mono le_rfl hls)
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/ExchangeElim.lean. -/
namespace Marked.Exchange
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
theorem elim_prefix (n:ℕ) (gs:Lg): ∀ acc:Ll Stat × Lg,
    ∃ t:Lg,(elim n gs acc).2=acc.2++t:=by
  induction gs with
  | nil=>intro acc;exact ⟨[],by simp [elim]⟩
  | cons g gs ih=>
    intro acc
    obtain ⟨t,ht⟩:=ih (Zw n acc g)
    refine ⟨(Zz g.op (n+acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList++t,?_⟩
    have h3:elim n (g :: gs) acc=elim n gs (Zw n acc g):=rfl
    rw [h3,ht]
    simp [Zw]
def ZI (m h:ℕ):Ll Stat:=
  (List.range m).map fun i=>if i=h then Stat.const true else Stat.wire i
theorem startStats_getD (m h i:ℕ):
    (ZI m h).getD i (Stat.const false)=
      if i < m then (if i=h then Stat.const true else Stat.wire i) else Stat.const false:=by
  unfold ZI
  by_cases hi:i < m
  · simp [hi]
  · rw [getD_eq_default _ _ (by simp;omega)];simp [hi]
theorem inv_start (n h:ℕ) (pre:Lg) (y:Lb) (hy:y.length=n)
    (hh:(Zu pre y).getD h false=true):
    Inv n y (Zu pre y) (ZI (n+pre.length) h,pre):=by
  have lw:(Zu pre y).length=n+pre.length:=by rw [length_wiresFrom,hy]
  refine ⟨by simp [ZI,lw],?_⟩
  intro i
  rw [startStats_getD]
  by_cases hi:i < n+pre.length
  · by_cases hih:i=h
    · subst hih;simp only [hi,ite_true];exact ⟨trivial,hh.symm⟩
    · simp only [hi,hih,ite_true,ite_false];exact ⟨hi,rfl⟩
  · simp only [hi,ite_false]
    exact ⟨trivial,by rw [getD_eq_default _ _ (by omega)];rfl⟩
end Marked.Exchange
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnExch.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem exch_startStats_length (m h:ℕ):(Marked.Exchange.ZI m h).length=m:=by
  simp [Marked.Exchange.ZI]
theorem exch_clean_take (N k:ℕ) (gs:Lg) (hcl:ZA N gs):
    ZA N (gs.take k):=by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk:p < k
  · rw [if_pos hpk] at hp;exact hcl p g hp
  · rw [if_neg hpk] at hp;cases hp
theorem exch_const_reader (N:ℕ) (post:Lg) (acc:Ll Stat × Lg)
    (ar: ∀ g ∈ post,NOk g) (h q:ℕ) (g:Gate) (hq:post[q]? = some g)
    (hop:g.op=GateOp.or ∨ g.op=GateOp.not) (hh:h ∈ g.inputs) (ae:h < acc.1.length)
    (hst:acc.1.getD h (Stat.const false)=Stat.const true):
    ∃ c,(elim N post acc).1.getD (acc.1.length+q) (Stat.const false)=Stat.const c:=by
  obtain ⟨pre,post',rfl,rfl⟩:=split_at post q g hq
  rw [elim_split_getD N pre g post' acc _ _ (le_refl _)]
  have aO:NOk g:=ar g (by simp)
  have hl:(elim N pre acc).1.length=acc.1.length+pre.length:=elim_fst_len N pre acc
  simp only [Zw]
  rw [getD_snoc_len _ _ _ _ hl]
  apply simplify_const _ _ _ aO.1.1 (by simpa using aO.1.2)
    (fun h' => by simpa using aO.2 h') true
  · intro h';rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _;rfl
  · refine List.mem_map.2 ⟨h,hh,?_⟩
    rw [elim_getD N h _ pre acc ae];exact hst
theorem stmtExch:StmtExch:=by
  intro N F gs o h T hcl hev aa hcov hT
  have bt: ∀ x:Ff N → Bb,(ofFn x).length=N:=by simp
  have bp: ¬ ∀ x:Ff N → Bb,F x=true:=by
    intro hT'
    obtain ⟨x,y,hxy⟩:=aa
    exact hxy (by rw [hT' x,hT' y])
  have aN: ∃ x0:Ff N → Bb,vl gs x0 h=true:=by
    by_contra ah
    push Not at ah
    exact bp fun x=>hcov x (by simpa using ah x)
  obtain ⟨x0,hx0⟩:=aN
  have dz:h < N+gs.length:=by
    by_contra ae
    rw [vl_beyond gs x0 h (by omega)] at hx0
    cases hx0
  set k:=h+1 - N with hk
  have dB:k ≤ gs.length:=by omega
  have cu:h < N+k:=by omega
  set pre:=gs.take k with aZ
  set post:=gs.drop k with hpost
  have am:pre.length=k:=by simp [aZ];omega
  have cx:post.length=gs.length - k:=by simp [hpost]
  have ai: ∀ g ∈ gs,NOk g:=clean_nok N gs hcl
  have al: ∀ g ∈ post,NOk g:=fun g hg=>ai g (List.mem_of_mem_drop hg)
  have aS:ZA N pre:=exch_clean_take N k gs hcl
  have cU: ∀ y:Lb,Zu gs y=Zu post (Zu pre y):=by
    intro y
    rw [← wiresFrom_append,aZ,hpost,List.take_append_drop]
  have cd: ∀ x:Ff N → Bb,vl gs x h=(Zu pre (ofFn x)).getD h false:=by
    intro x
    show (Zu gs (ofFn x)).getD h false=_
    rw [cU,getD_wiresFrom _ _ _ (by rw [length_wiresFrom,bt,am];exact cu)]
  set acc0:Ll Stat × Lg:=(Marked.Exchange.ZI (N+pre.length) h,pre) with hacc0
  have bH:acc0.1.length=N+k:=by
    rw [hacc0,exch_startStats_length,am]
  set acc:=elim N post acc0 with hacc
  have an: ∀ x:Ff N → Bb,vl gs x h=true →
      Inv N (ofFn x) (Zu gs (ofFn x)) acc:=by
    intro x hx
    rw [cU,hacc]
    exact inv_elim N _ (bt x) post _ _ (fun g hg=>(al g hg).1)
      (Marked.Exchange.inv_start N h pre _ (bt x) (by rw [← cd];exact hx))
  obtain ⟨tl,bL⟩:=Marked.Exchange.elim_prefix N post acc0
  rw [← hacc] at bL
  have dx:acc.2.length=k+tl.length:=by rw [bL];simp [hacc0,am]
  have bz:ZA N acc.2:=
    clean_elim N (ofFn x0) (bt x0) post _ _ (fun g hg=>(al g hg).1)
      (Marked.Exchange.inv_start N h pre _ (bt x0) (by rw [← cd];exact hx0)) aS
  have br:acc0.1.getD h (Stat.const false)=Stat.const true:=by
    rw [hacc0,Marked.Exchange.startStats_getD];simp [am,cu]
  have cH:acc.1.getD h (Stat.const false)=Stat.const true:=by
    rw [hacc,elim_getD N h _ post acc0 (by omega)];exact br
  have cm: ∀ t ∈ T,k ≤ t:=by
    intro t ht
    rcases hT t ht with hr | ⟨r,g,_,_,hrh,htr⟩
    · have:=reads_lt hcl hr;omega
    · have:=reads_lt hcl hrh;have:=reads_lt hcl htr;omega
  have aw:=Marked.Helpers.elim_count N acc0 post al (T.image fun t=>t - k) (by
    intro p hp
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.1 hp
    have dG:=cm t ht
    have bE:post[t - k]? = gs[t]? := by
      rw [hpost,List.getElem?_drop];congr 1;omega
    rcases hT t ht with ⟨g,hg,hhg⟩ | ⟨r,g',ab,hop,hrh,⟨g,hg,hrg⟩⟩
    · refine ⟨g,by rw [bE];exact hg,h,hhg,?_,true,?_⟩
      · have:=(hcl t g hg).lt h hhg;omega
      · rw [← hacc];exact cH
    · refine ⟨g,by rw [bE];exact hg,N+r,hrg,?_,?_⟩
      · have:=(hcl t g hg).lt _ hrg;omega
      · have dE:k ≤ r:=by have:=reads_lt hcl hrh;omega
        obtain ⟨g'',hg'',hhg''⟩:=hrh
        rw [ab] at hg''
        cases hg''
        have cR:post[r - k]? = some g' := by
          rw [hpost,List.getElem?_drop]
          have e:k+(r - k)=r:=by omega
          rw [e];exact ab
        obtain ⟨c,hc⟩:=exch_const_reader N post acc0 al h (r - k) g' cR hop hhg''
          (by omega) br
        refine ⟨c,?_⟩
        have e:acc0.1.length+(r - k)=N+r:=by omega
        rw [e] at hc;exact hc)
  have au:(T.image fun t=>t - k).card=T.card:=by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have:=cm a ha;have:=cm b hb
    simp only at hab;omega
  rw [au,← hacc] at aw
  have cT:acc.2.length+T.card ≤ gs.length:=by
    have:acc0.2.length=k:=by simp [hacc0,am]
    omega
  have cI: ∀ x:Ff N → Bb,(Zu acc.2 (ofFn x)).getD h false=vl gs x h:=by
    intro x
    rw [bL,wiresFrom_append,cd,getD_wiresFrom _ _ _ (by
      rw [length_wiresFrom,bt];simp [hacc0,am];exact cu)]
  have ac: ∀ x:Ff N → Bb,vl gs x h=true →
      (acc.1.getD o (Stat.const false)).val (Zu acc.2 (ofFn x))=F x:=by
    intro x hx
    rw [((an x hx).2 o).2,← hev x];rfl
  have aH:(acc.1.getD o (Stat.const false)).Valid (N+acc.2.length):=
    ((an x0 hx0).2 o).1
  cases hst:acc.1.getD o (Stat.const false) with
  | const c=>
    cases c with
    | true=>
      exfalso
      apply bp
      intro x
      by_cases hx:vl gs x h=true
      · rw [← ac x hx,hst];rfl
      · exact hcov x (by simpa using hx)
    | false=>
      refine ⟨pre++[⟨GateOp.not,[h]⟩],N+k,?_,?_,?_⟩
      · intro p g hp
        by_cases ae:p < pre.length
        · rw [List.getElem?_append_left ae] at hp;exact aS p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have dn:p - pre.length=0:=by
            by_contra ah
            rw [List.getElem?_singleton,if_neg ah] at hp;cases hp
          rw [dn,List.getElem?_singleton,if_pos rfl] at hp
          cases hp
          have bb:p=k:=by omega
          rw [bb]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · intro x
        show (Zu (pre++[⟨GateOp.not,[h]⟩]) (ofFn x)).getD (N+k) false=_
        rw [wiresFrom_append]
        have hl:(Zu pre (ofFn x)).length=N+k:=by
          rw [length_wiresFrom,bt,am]
        show ((Zu pre (ofFn x))++[GateOp.not.eval
          ([h].map fun i=>(Zu pre (ofFn x)).getD i false)]).getD (N+k) false=_
        rw [getD_snoc_len _ _ _ _ hl]
        simp only [List.map_cons,List.map_nil,GateOp.eval,List.headD_cons]
        rw [← cd]
        by_cases hx:vl gs x h=true
        · rw [hx,← ac x hx,hst];rfl
        · rw [hcov x (by simpa using hx)];simpa using hx
      · simp only [List.length_append,List.length_cons,List.length_nil,am]
        omega
  | wire j=>
    rw [hst] at aH
    have hj:j < N+acc.2.length:=aH
    set L:=acc.2.length with hL
    refine ⟨acc.2++[⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N+L]⟩],N+L+1,?_,?_,?_⟩
    · intro p g hp
      by_cases ae:p < L
      · rw [List.getElem?_append_left ae] at hp;exact bz p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0:p - L=0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hp
          subst hp
          have bb:p=L:=by omega
          rw [bb]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
        · by_cases h1:p - L=1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have bb:p=L+1:=by omega
            rw [bb]
            exact Or.inr ⟨Or.inr rfl,j,N+L,by omega,by omega,rfl⟩
          · obtain ⟨d,hd⟩: ∃ d,p - L=d+2:=⟨p - L - 2,by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (Zu (acc.2++[⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N+L]⟩])
        (ofFn x)).getD (N+L+1) false=_
      rw [wiresFrom_append]
      set W:=Zu acc.2 (ofFn x) with hW
      have hl:W.length=N+L:=by rw [hW,length_wiresFrom,bt]
      set W' := W++[GateOp.not.eval ([h].map fun i=>W.getD i false)] with hW'
      have bf:W'.length=N+L+1:=by simp [hW',hl]
      show (W' ++ [GateOp.or.eval ([j,N+L].map fun i=>W'.getD i false)]).getD
        (N+L+1) false=_
      rw [getD_snoc_len _ _ _ _ bf]
      have e1:W'.getD j false=W.getD j false:=List.getD_append _ _ _ _ (by omega)
      have e2:W'.getD (N+L) false= !(W.getD h false):=by
        rw [hW',getD_snoc_len _ _ _ _ hl];simp [GateOp.eval]
      simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
        id,Bool.or_false,e1,e2]
      rw [hW,cI]
      by_cases hx:vl gs x h=true
      · rw [hx,← ac x hx,hst];simp [Stat.val]
      · have cV:vl gs x h=false:=by simpa using hx
        rw [hcov x cV,cV];simp
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnLift.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem out_lt_of_nc {N:ℕ} {F:(Ff N → Bb) → Bb} {gs:Lg} {o:ℕ}
    (hev: ∀ x,vl gs x o=F x) (aa: ∃ x y:Ff N → Bb,F x ≠ F y):
    o < N+gs.length:=by
  by_contra hc
  obtain ⟨x,y,hxy⟩:=aa
  apply hxy
  rw [← hev x,← hev y,vl_beyond _ x o (by omega),vl_beyond _ y o (by omega)]
theorem stmtLift:StmtLift:=by
  intro N F gs o p l h g hle aa hg hop hin aj
  have hcl:=hle.hcl
  have hp:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
  have ad:=rdel_length N p l gs hp
  have ho:=out_lt_of_nc hle.hev aa
  have dk:l < N+p ∧ h < N+p:=by
    rcases hcl p g hg with ⟨h1,_⟩ | ⟨_,j,k,hj,hk,h2⟩
    · rw [hop] at h1;cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl,hh⟩:=dk
  have hS: ∀ x:Ff N → Bb,vl gs x h=false → vl gs x (N+p)=vl gs x l:=by
    intro x hx
    rw [vl_gate _ hcl x p g hg,hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx,GateOp.eval]
  have dF:rd N p l o < N+(gs.length - 1):=by
    unfold rd;split_ifs <;> omega
  set gs2:=rdel N p l gs++[⟨GateOp.or,[rd N p l o,h]⟩] with hgs2
  have ag:=rdel_clean N p l gs hcl hp hl
  have be:ZA N gs2:=by
    intro j g' hj
    by_cases bk:j < (rdel N p l gs).length
    · rw [hgs2,List.getElem?_append_left bk] at hj
      exact ag j g' hj
    · rw [hgs2,List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1,e2⟩:=List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej:j=(rdel N p l gs).length:=by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl,rd N p l o,h,by omega,by omega,rfl⟩
  have bm:(gs2)[gs.length - 1]? = some ⟨GateOp.or,[rd N p l o,h]⟩:=by
    rw [hgs2,List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length=0 by omega];rfl
  have ac: ∀ x:Ff N → Bb,vl gs2 x (N+(gs.length - 1))=F x:=by
    intro x
    rw [vl_gate _ be x _ _ bm]
    have e1:vl gs2 x (rd N p l o)=vl (rdel N p l gs) x (rd N p l o):=
      vl_append_lt _ _ x _ (by omega)
    have e2:vl gs2 x h=vl gs x h:=by
      rw [vl_append_lt _ _ x _ (by omega),rdel_prefix N p l gs hcl hp hl x h hh]
    simp only [List.map,GateOp.eval,e1,e2]
    cases hx:vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o,hle.hev x];simp
    · rw [aj x hx];simp
  refine ⟨least_of hle be ac (by simp [hgs2];omega),?_⟩
  intro hnt t ht
  have bE:=ht.lt_of_not hp hnt
  have:=tailGE_rdel_app N F gs [⟨GateOp.or,[rd N p l o,h]⟩] p l t
    (fun x:Ff N → Bb=>vl gs x h=false) hcl hp hl ht bE hS
    (fun x hx=>aj x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_,by simpa using bm,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
    rw [← ac x];simpa using hx
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnXMove.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem not_tailOK_and {N:ℕ} {F:(Ff N → Bb) → Bb} {gs:Lg} {j:ℕ} {g:Gate}
    (hg:gs[j]? = some g) (hop:g.op=GateOp.and): ¬ ZQ N F gs j:=by
  rintro ⟨g0,hg0,h | ⟨h,_⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem vl_and_true {N:ℕ} (gs:Lg) (hcl:ZA N gs) (x:Ff N → Bb) (p l h:ℕ)
    (g:Gate) (hg:gs[p]? = some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,h] ∨ g.inputs=[h,l]) (hx:vl gs x h=true):
    vl gs x (N+p)=vl gs x l:=by
  rw [vl_gate gs hcl x p g hg,hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval,hx]
theorem stmtXMove:StmtXMove:=by
  intro N F gs o p p' l q h g g' hL aa hpp hg hop hin ab hop' hin' aj
  have hcl:=hL.hcl
  have ap:p' < gs.length:=(List.getElem?_eq_some_iff.1 ab).1
  have hl:l < N+p:=(hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh:h < N+p:=(hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq:q < N+p' := (hcl p' g' ab).lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho:o < N+gs.length:=by
    by_contra hc
    obtain ⟨x,y,hxy⟩:=aa
    apply hxy
    rw [← hL.hev x,← hL.hev y,vl_beyond _ x o (by omega),vl_beyond _ y o (by omega)]
  have aR:=rdel_clean N p' q gs hcl ap hq
  have cL:=rdel_length N p' q gs ap
  have bK:p < (rdel N p' q gs).length:=by omega
  have cr:(rdel N p' q gs)[p]? = some g:=by rw [rdel_get_lt N p' q gs ap p hpp,hg]
  have be:=rdel_clean N p l (rdel N p' q gs) aR bK hl
  have cM:=rdel_length N p l (rdel N p' q gs) bK
  have bI:rd N p l (rd N p' q o) < N+(rdel N p l (rdel N p' q gs)).length:=by
    unfold rd
    split_ifs <;> omega
  have dj:h < N+(rdel N p l (rdel N p' q gs)).length:=by omega
  have bQ: ∀ x:Ff N → Bb,vl gs x h=true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o))=F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h=true:=by
    intro x hx
    have dv:=vl_and_true gs hcl x p' q h g' ab hop' hin' hx
    have dw:vl (rdel N p' q gs) x (N+p)=vl (rdel N p' q gs) x l:=by
      rw [rdel_prefix N p' q gs hcl ap hq x (N+p) (by omega),
        rdel_prefix N p' q gs hcl ap hq x l (by omega)]
      exact vl_and_true gs hcl x p l h g hg hop hin hx
    refine ⟨?_,?_⟩
    · rw [rdel_all N p l _ aR bK hl x dw,rdel_all N p' q gs hcl ap hq x dv,hL.hev x]
    · rw [rdel_prefix N p l _ aR bK hl x h hh,
        rdel_prefix N p' q gs hcl ap hq x h (by omega),hx]
  set gs2:=rdel N p l (rdel N p' q gs) with hgs2
  set o2:=rd N p l (rd N p' q o) with ho2def
  set new:Lg:=[⟨GateOp.not,[h]⟩,⟨GateOp.or,[o2,N+gs2.length]⟩] with ao
  have bi:(gs2++new)[gs2.length]? = some ⟨GateOp.not,[h]⟩:=by simp [ao]
  have bj:(gs2++new)[gs2.length+1]? = some ⟨GateOp.or,[o2,N+gs2.length]⟩:=by
    simp [ao]
  have bx:ZA N (gs2++new):=by
    intro j g0 hj
    by_cases hj2:j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact be j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have aV:j - gs2.length < 2:=by
        have:=(List.getElem?_eq_some_iff.1 hj).1
        simpa [ao] using this
      rcases (by omega:j - gs2.length=0 ∨ j - gs2.length=1) with e | e
      · rw [e] at hj
        simp [ao] at hj
        subst hj
        exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · rw [e] at hj
        simp [ao] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl,o2,N+gs2.length,by omega,by omega,rfl⟩
  have bs: ∀ x:Ff N → Bb,vl (gs2++new) x (N+(gs2.length+1))=F x:=by
    intro x
    have h0:vl (gs2++new) x (N+gs2.length)= !vl gs2 x h:=by
      rw [vl_gate _ bx x _ _ bi]
      simp [GateOp.eval,vl_append_lt gs2 new x h dj]
    rw [vl_gate _ bx x _ _ bj]
    simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
      Bool.or_false]
    rw [h0,vl_append_lt gs2 new x o2 bI]
    by_cases hx:vl gs x h=true
    · obtain ⟨e1,e2⟩:=bQ x hx
      rw [e1,e2]
      simp
    · have hF:=aj x (by simpa using hx)
      have e2:vl gs2 x h=vl gs x h:=by
        rw [hgs2,rdel_prefix N p l _ aR bK hl x h hh,
          rdel_prefix N p' q gs hcl ap hq x h (by omega)]
      rw [hF,e2]
      simp [hx]
  have bS:(gs2++new).length=gs.length:=by simp [ao];omega
  refine ⟨gs2++new,N+(gs2.length+1),
    least_of hL bx bs (le_of_eq bS),?_⟩
  intro t ht
  have cD:p' + t < gs.length:=ht.lt_of_not ap (not_tailOK_and ab hop')
  have hF: ∀ x:Ff N → Bb,¬ (vl gs x h=true) → F x=true:=
    fun x hx=>aj x (by simpa using hx)
  have du:ZH N F (rdel N p' q gs) t:=by
    have:=tailGE_rdel_app N F gs [] p' q t (fun x=>vl gs x h=true) hcl ap hq ht cD
      (fun x hx=>vl_and_true gs hcl x p' q h g' ab hop' hin' hx) hF
      (fun i hi=>absurd hi (by simp))
    simpa using this
  have da: ∀ x:Ff N → Bb,vl gs x h=true →
      vl (rdel N p' q gs) x (N+p)=vl (rdel N p' q gs) x l:=by
    intro x hx
    rw [rdel_prefix N p' q gs hcl ap hq x (N+p) (by omega),
      rdel_prefix N p' q gs hcl ap hq x l (by omega)]
    exact vl_and_true gs hcl x p l h g hg hop hin hx
  have bB:gs2.length=(rdel N p' q gs).length - 1:=by omega
  have:=tailGE_rdel_app N F (rdel N p' q gs) new p l t (fun x=>vl gs x h=true) aR bK hl
    du (by omega) da hF (by
      intro i hi
      have dA:i < 2:=by simpa [ao] using hi
      rw [← bB]
      rcases (by omega:i=0 ∨ i=1) with rfl | rfl
      · exact ⟨_,by simpa using bi,Or.inl rfl⟩
      · refine ⟨_,bj,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
        rw [show N+(gs2.length+1)=N+(gs2.length+1) from rfl,bs x] at hx
        exact hx)
  simpa [ao] using this
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnAnd.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
def ZD (gs:Lg) (ph:ℕ) {N:ℕ} (y:Ff N):Lg:=
  gs.set ph ⟨GateOp.not,[(y:ℕ)]⟩
theorem andSwap_length (gs:Lg) (ph:ℕ) {N:ℕ} (y:Ff N):
    (ZD gs ph y).length=gs.length:=by
  simp [ZD]
theorem andSwap_get_ne (gs:Lg) (ph:ℕ) {N:ℕ} (y:Ff N) (r:ℕ) (hr:r ≠ ph):
    (ZD gs ph y)[r]? = gs[r]? := by
  simp [ZD,Ne.symm hr]
theorem andSwap_get_eq (gs:Lg) (ph:ℕ) {N:ℕ} (y:Ff N) (hph:ph < gs.length):
    (ZD gs ph y)[ph]? = some ⟨GateOp.not,[(y:ℕ)]⟩:=by
  simp [ZD,hph]
theorem andSwap_clean {N:ℕ} (gs:Lg) (ph:ℕ) (y:Ff N) (hcl:ZA N gs)
    (hph:ph < gs.length):ZA N (ZD gs ph y):=by
  intro r g' aP
  by_cases az:r=ph
  · subst az
    rw [andSwap_get_eq gs r y hph] at aP
    cases aP
    exact Or.inl ⟨rfl,y,by omega,rfl⟩
  · rw [andSwap_get_ne gs ph y r az] at aP
    exact hcl r g' aP
theorem andSwap_agree {N:ℕ} (gs:Lg) (hcl:ZA N gs) (p ph l:ℕ) (g:Gate)
    (y:Ff N) (hph:ph < gs.length) (hgp:gs[p]? = some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,N+ph] ∨ g.inputs=[N+ph,l]) (aC:l ≠ N+ph)
    (hone: ∀ t,Reads gs t (N+ph) → t=p) (x:Ff N → Bb) (bo:vl gs x l=false):
    ∀ w,w ≠ N+ph → vl (ZD gs ph y) x w=vl gs x w:=by
  have ag:=andSwap_clean gs ph y hcl hph
  have ad:=andSwap_length gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    intro hw
    by_cases hwk:w < N
    · rw [vl_input _ x w hwk,vl_input gs x w hwk]
    · obtain ⟨r,rfl⟩: ∃ r,w=N+r:=⟨w - N,by omega⟩
      have az:r ≠ ph:=fun e=>hw (by rw [e])
      cases hr:gs[r]? with
      | none=>
        have hl:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hr
        rw [vl_beyond _ x _ (by omega),vl_beyond gs x _ (by omega)]
      | some g' =>
        have aP:(ZD gs ph y)[r]? = some g' := by
          rw [andSwap_get_ne gs ph y r az];exact hr
        rw [vl_gate _ ag x r g' aP,vl_gate gs hcl x r g' hr]
        by_cases hrp' : r=p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have bT:l < N+r:=(hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have bf:vl (ZD gs ph y) x l=false:=by rw [ih l bT aC];exact bo
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval,bf,bo]
        · congr 1
          apply map_congr_left
          intro a ha
          have ae:=(hcl r g' hr).lt a ha
          exact ih a ae (fun e=>hrp' (hone r ⟨g',hr,e ▸ ha⟩))
theorem andUpd_self {N:ℕ} (x:Ff N → Bb) (y:Ff N) (b:Bb):
    update x y b y=b:=Function.update_self y b x
theorem and_core (n:ℕ) (F:(Ff (n+1) → Bb) → Bb) (gs:Lg) (o p ph l:ℕ)
    (g:Gate) (y:Ff (n+1)) (L:Least (n+1) F gs o) (b:Bb)
    (aa: ∃ x x' : Ff (n+1) → Bb,
      F (update x y b) ≠ F (update x' y b))
    (hgp:gs[p]? = some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,n+1+ph] ∨ g.inputs=[n+1+ph,l]) (aC:l ≠ n+1+ph)
    (hph:ph < gs.length) (hone: ∀ t,Reads gs t (n+1+ph) → t=p)
    (bI:o ≠ n+1+ph)
    (bo: ∀ x:Ff (n+1) → Bb,x y=b → vl gs x l=false)
    (S:Finset ℕ) (hS: ∀ q ∈ S,RC n (ZD gs ph y) y b q):
    Drop F y b S.card gs.length:=by
  have ag:=andSwap_clean gs ph y L.hcl hph
  have aI: ∀ x:Ff (n+1) → Bb,
      vl (ZD gs ph y) (update x y b) o=F (update x y b):=by
    intro x
    rw [andSwap_agree gs L.hcl p ph l g y hph hgp hop hin aC hone _
      (bo _ (andUpd_self x y b)) o bI,L.hev]
  have aD: ∃ x x' : Ff (n+1) → Bb,
      vl (ZD gs ph y) (update x y b) o
        ≠ vl (ZD gs ph y) (update x' y b) o:=by
    obtain ⟨x,x',h⟩:=aa
    exact ⟨x,x',by rw [aI,aI];exact h⟩
  obtain ⟨s',hs',hc⟩:=save n (fun x=>vl (ZD gs ph y) x o) (ZD gs ph y) o ag
    (fun _=>rfl) y b aD S hS
  refine ⟨s',by rw [andSwap_length] at hs';exact hs',?_⟩
  have e:(fun x:Ff (n+1) → Bb=>F (update x y b))
      = fun x=>(fun x=>vl (ZD gs ph y) x o) (update x y b):=by
    funext x
    exact (aI x).symm
  rw [e]
  exact hc
theorem stmtAnd:StmtAnd:=by
  intro n F gs o p ph l g y L aa _hdep hgp hop hin hlit hph hone ho1 bI
  have af: ∃ x x' : Ff (n+1) → Bb,F x ≠ F x' := by
    obtain ⟨x,x',h⟩:=aa false
    exact ⟨_,_,h⟩
  have aq:l ∈ g.inputs:=by rcases hin with h | h <;> simp [h]
  have aK:n+1+ph ∈ g.inputs:=by rcases hin with h | h <;> simp [h]
  have hp:p < gs.length:=(List.getElem?_eq_some_iff.1 hgp).1
  have cB:n+1+ph < n+1+p:=(L.hcl p g hgp).lt _ aK
  have bT:l < n+1+p:=(L.hcl p g hgp).lt _ aq
  have aC:l ≠ n+1+ph:=by
    intro e
    apply L.no_alias af p hp (n+1+ph) cB
    intro u
    rw [vl_gate gs L.hcl u p g hgp,hop]
    rcases hin with h | h <;> rw [h,← e] <;> simp [GateOp.eval]
  have ag:=andSwap_clean gs ph y L.hcl hph
  have bA:(ZD gs ph y)[p]? = some g:=by
    rw [andSwap_get_ne gs ph y p (by omega)];exact hgp
  obtain ⟨S,hpS,hSr⟩:=L.live af p hp ho1
  have bO:Reads (ZD gs ph y) S (n+1+p):=by
    obtain ⟨g',ab,hm⟩:=hSr
    exact ⟨g',by rw [andSwap_get_ne gs ph y S (by omega)];exact ab,hm⟩
  have bV:Reads (ZD gs ph y) ph y:=⟨_,andSwap_get_eq gs ph y hph,by simp⟩
  have cQ:Reads (ZD gs ph y) p l:=⟨g,bA,aq⟩
  refine ⟨fun hly=> ?_,fun hly=> ?_⟩
  ·
    subst hly
    have bo: ∀ x:Ff (n+1) → Bb,x y=false → vl gs x y=false:=by
      intro x hx
      rw [vl_input gs x y y.isLt]
      exact hx
    have bG:IsC n (ZD gs ph y) y false (n+1+p):=
      isC_reader ag y p g bA aq false (Or.inr (by simp [ZC,hop]))
    have h3:=and_core n F gs o p ph y g y L false (aa false) hgp hop hin aC hph hone bI bo
      {ph,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact rc_input false bV
        · exact rc_input false cQ
        · exact rc_of_reads bO bG)
    rwa [Finset.card_eq_three.2 ⟨ph,p,S,by omega,by omega,by omega,rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn,rfl,hpn⟩
    · exact absurd e hly
    have dq:pn < p:=by omega
    have bW:pn ≠ ph:=fun e=>aC (by rw [e])
    have bD:(ZD gs ph y)[pn]? = some ⟨GateOp.not,[(y:ℕ)]⟩:=by
      rw [andSwap_get_ne gs ph y pn bW];exact hpn
    have bo: ∀ x:Ff (n+1) → Bb,x y=true → vl gs x (n+1+pn)=false:=by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y:ℕ) rfl rfl,vl_input gs x y y.isLt]
      simp [hx]
    have cC:Reads (ZD gs ph y) pn y:=⟨_,bD,by simp⟩
    obtain ⟨c,hc⟩:=isC_reader ag y pn _ bD (by simp) true (Or.inl rfl)
    have de:c=false:=by
      have h1:=st_val_const n _ ag y true _ c hc (fun _=>false)
      rw [vl_not _ ag _ pn _ bD (y:ℕ) rfl rfl,vl_input _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst de
    have bG:IsC n (ZD gs ph y) y true (n+1+p):=
      const_read n _ ag y true p g bA (n+1+pn) aq (by simp [hc,ZC,hop])
    have h4:=and_core n F gs o p ph (n+1+pn) g y L true (aa true) hgp hop hin aC hph
      hone bI bo {ph,pn,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact rc_input true bV
        · exact rc_input true cC
        · exact rc_of_reads cQ ⟨false,hc⟩
        · exact rc_of_reads bO bG)
    have au:({ph,pn,p,S}: Finset ℕ).card=4:=by
      rw [Finset.card_insert_of_notMem (by simp;omega),
        Finset.card_eq_three.2 ⟨pn,p,S,by omega,by omega,by omega,rfl⟩]
    rwa [au] at h4
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnWin.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem vl_dfree {N:ℕ} {D:Finset (Ff N)} {gs:Lg} {h:ℕ} (hD:DFree D gs h)
    (u u' : Ff N → Bb) (hu: ∀ i,i ∉ D → u i=u' i):vl gs u h=vl gs u' h:=by
  unfold vl
  exact (agree_wiresFrom u u' gs _ _ _ (agree_inputs _ _)).2.2 h (fun i hi=>
    hu i (fun hiD=>hD i hiD hi))
theorem out_ne_lit {N:ℕ} {F:(Ff N → Bb) → Bb} {gs:Lg} {o:ℕ}
    (hcl:ZA N gs) (hev: ∀ x:Ff N → Bb,vl gs x o=F x) (y:Ff N)
    (aa: ∀ b:Bb,∃ x x' : Ff N → Bb,
      F (update x y b) ≠ F (update x' y b))
    (l:ℕ) (hl:IsLit N gs y l):o ≠ l:=by
  intro e
  subst e
  obtain ⟨x,x',ah⟩:=aa false
  apply ah
  rw [← hev,← hev]
  rcases hl with e | ⟨pn,e,hpn⟩
  · rw [e,vl_input _ _ _ y.isLt,vl_input _ _ _ y.isLt]
    simp
  · rw [e,vl_not gs hcl _ pn _ hpn (y:ℕ) rfl rfl,vl_not gs hcl _ pn _ hpn (y:ℕ) rfl rfl,
      vl_input _ _ _ y.isLt,vl_input _ _ _ y.isLt]
    simp
theorem win_core {N:ℕ} {F:(Ff N → Bb) → Bb} {D:Finset (Ff N)} {gs:Lg}
    {o p:ℕ} {g:Gate} {y:Ff N} {l h:ℕ} (H:DeepHyp F D) (hcl:ZA N gs)
    (hev: ∀ x:Ff N → Bb,vl gs x o=F x) (hO:ZJ D gs)
    (hF:Front D gs p g y l h): ∀ x:Ff N → Bb,vl gs x h=ZC g → F x=true:=by
  obtain ⟨hp,hop,hin,hy,hl,hD⟩:=hF
  intro x hx
  cases hFx:F x with
  | true=>rfl
  | false=>
  exfalso
  have hz:F (zeroOn D x)=false:=by
    cases e:F (zeroOn D x) with
    | false=>rfl
    | true=>rw [H.mono x e] at hFx;cases hFx
  obtain ⟨x',hx'D,_,hF0,hF1⟩:=H.win y hy x hz
  have bu: ∀ i,i ∉ D → x i=update x' y true i:=by
    intro i hi
    have cw:i ≠ y:=fun e=>hi (e ▸ hy)
    rw [update_of_ne cw,hx'D i hi]
  have bP: ∀ i,i ∉ D → x i=x' i:=fun i hi=>(hx'D i hi).symm
  have aq:l ∈ g.inputs:=by rcases hin with e | e <;> simp [e]
  have aK:h ∈ g.inputs:=by rcases hin with e | e <;> simp [e]
  have cn:vl gs x' (N+p)=ZC g:=
    vl_abs gs hcl x' p g hp hop h aK (by rw [← vl_dfree hD x x' bP];exact hx)
  have df:vl gs (update x' y true) (N+p)=ZC g:=
    vl_abs gs hcl _ p g hp hop h aK (by rw [← vl_dfree hD x _ bu];exact hx)
  have cO:o ≠ l:=out_ne_lit hcl hev y (H.nc y hy) l hl
  have dC:o ≠ (y:ℕ):=out_ne_lit hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key:=agree_B gs hcl x' (update x' y true) (fun j=>j=(y:ℕ) ∨ j=l)
    (o+1)
    (by
      intro j hj hB
      rw [vl_input _ _ _ hj,vl_input _ _ _ hj]
      have ah:(⟨j,hj⟩:Ff N) ≠ y:=fun e=>hB (Or.inl (by rw [← e]))
      rw [update_of_ne ah])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a,ha,hBa⟩:=hBa
      have aG:Reads gs q a:=⟨g',hq,ha⟩
      have cE:q=p:=by
        rcases hl with el | ⟨pn,el,hpn⟩
        · have dc:a=(y:ℕ):=by
            rcases hBa with e | e
            · exact e
            · rw [e,el]
          exact hO.1 y hy q p (dc ▸ aG) ⟨g,hp,el ▸ aq⟩
        · rcases hBa with e | e
          · exfalso
            have dr:=hO.1 y hy q pn (e ▸ aG) ⟨_,hpn,by simp⟩
            apply hBq
            right
            rw [el,dr]
          · exact hO.2 y hy pn hpn q p (by rw [← el,← e];exact aG)
              ⟨g,hp,el ▸ aq⟩
      rw [cE,cn,df])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev,hev,hF0,hF1] at key
  cases key
theorem stmtWin:ZR:=by
  intro n F D gs o p g y l h H L hO hF
  have core:=win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx=>core x (by simp [ZC,e,hx]),
    fun e=>⟨fun x hx=>core x (by simp [ZC,e,hx]),?_⟩⟩
  by_contra cs
  have ae:h < n+1:=by omega
  have h0:=core (fun _=>false) (by rw [vl_input _ _ _ ae];simp [ZC,e])
  rw [H.zero] at h0
  cases h0
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnTwo.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem vl_update_of_not_supp {N:ℕ} (gs:Lg) (h:ℕ) (y:Ff N)
    (hy:y ∉ (Zy gs (Zv N)).getD h ∅) (x:Ff N → Bb) (b:Bb):
    vl gs (update x y b) h=vl gs x h:=by
  have A:=agree_wiresFrom (update x y b) x gs _ _ _
    (agree_inputs (update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have cw:i ≠ y:=fun e=>hy (e ▸ hi)
  exact update_of_ne cw b x
theorem stmtTwo:StmtExch → ZR → StmtTwo:=by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp,_,hin,hyD,hlit,hfree⟩:=hF
  have hcl:=L.hcl
  have aa: ∃ x x' : Ff (n+1) → Bb,F x ≠ F x' := by
    obtain ⟨x,x',hx⟩:=hD.nc y hyD false
    exact ⟨_,_,hx⟩
  obtain ⟨-,hW⟩:=hWin n F D gs o p g y l h hD L hOne ⟨hgp,Or.inl hand,hin,hyD,hlit,hfree⟩
  obtain ⟨hcov,hhN⟩:=hW hand
  have hT: ∀ T:Finset ℕ,(∀ t ∈ T,Reads gs t h ∨ ∃ (r:ℕ) (g:Gate),gs[r]? = some g ∧
      (g.op=GateOp.or ∨ g.op=GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n+1+r)) →
      T.card ≤ 2:=by
    intro T hTm
    obtain ⟨gs',o',hc',he',ad⟩:=hEx (n+1) F gs o h T hcl L.hev aa hcov hTm
    have:=L.hmin gs' o' hc' he'
    omega
  have aF:Reads gs p h:=⟨g,hgp,by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r,az,hrr⟩:=hsec
  have aQ: ∀ t,Reads gs t h → t=p ∨ t=r:=by
    intro t ht
    by_contra ah
    push_neg at ah
    have:=hT {p,r,t} (by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl aF
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [az.symm,ah.1.symm]),
      Finset.card_insert_of_notMem (by simp [ah.2.symm]),Finset.card_singleton] at this
    omega
  obtain ⟨gr,hgr,hhr⟩:=hrr
  have bq:r < gs.length:=(List.getElem?_eq_some_iff.1 hgr).1
  have cv:h < n+1+r:=reads_lt hcl ⟨gr,hgr,hhr⟩
  rcases hcl r gr hgr with ⟨hnot,j,_,hjin⟩ | ⟨hop,j,k,_,_,bl⟩
  ·
    exfalso
    have hj:j=h:=by rw [hjin] at hhr;simp at hhr;exact hhr.symm
    rw [hj] at hjin
    by_cases ho:o=n+1+r
    ·
      have h0:F (zeroOn D (fun _=>false))=false:=by
        have:zeroOn D (fun _:Ff (n+1)=>false)=fun _=>false:=by
          funext i;simp [zeroOn]
        rw [this];exact hD.zero
      obtain ⟨x',_,hx'y,hFx',hFx''⟩:=hD.win y hyD _ h0
      have e1:=L.hev x'
      have e2:=L.hev (update x' y true)
      rw [ho,vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [vl_update_of_not_supp gs h y (hfree y hyD) x' true] at e2
      have:F x' = F (update x' y true):=by rw [← e1,← e2]
      rw [this,hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t,hrt,htr⟩:=L.live aa r bq ho
      have ca:t ≠ p:=by
        rintro rfl
        obtain ⟨g2,hg2,hmem⟩:=htr
        have:=gate_eq hgp hg2 rfl
        subst this
        have hm:n+1+r=l ∨ n+1+r=h:=by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn,e',hpn⟩
          · have:=y.isLt;omega
          · have bF:r=pn:=by omega
            subst bF
            have:=gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have:=y.isLt;omega
        · omega
      have:=hT {p,r,t} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl aF
        · exact Or.inl ⟨gr,hgr,hhr⟩
        · exact Or.inr ⟨r,gr,hgr,Or.inr hnot,⟨gr,hgr,hhr⟩,htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [az.symm,ca.symm]),
        Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r,gr,(if j=h then k else j),az,hgr,hop,?_,aQ⟩
      rw [bl] at hhr ⊢
      by_cases hjh:j=h
      · subst hjh;right;simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho:o=n+1+r
      ·
        apply aa.elim
        intro x hx
        obtain ⟨x',hxx'⟩:=hx
        have key: ∀ z:Ff (n+1) → Bb,F z=true:=by
          intro z
          cases hz:vl gs z h
          · exact hcov z hz
          · rw [← L.hev z,ho,vl_gate gs hcl z r gr hgr,hop,bl]
            rw [bl] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval,hz]
        exact hxx' (by rw [key x,key x'])
      · obtain ⟨t,hrt,htr⟩:=L.live aa r bq ho
        have ca:t ≠ p:=by
          rintro rfl
          obtain ⟨g2,hg2,hmem⟩:=htr
          have:=gate_eq hgp hg2 rfl
          subst this
          have hm:n+1+r=l ∨ n+1+r=h:=by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn,e',hpn⟩
            · have:=y.isLt;omega
            · have bF:r=pn:=by omega
              subst bF
              have:=gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have:=hT {p,r,t} (by
          intro u hu
          simp only [Finset.mem_insert,Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl aF
          · exact Or.inl ⟨gr,hgr,hhr⟩
          · exact Or.inr ⟨r,gr,hgr,Or.inl hop,⟨gr,hgr,hhr⟩,htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [az.symm,ca.symm]),
          Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
        omega
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnOfFront.lean. -/
namespace Marked
theorem ml_of_front (hFront:ZP):StmtML:=
  stmtML stmtAnd (stmtExt stmtLift stmtXMove hFront stmtWin (stmtTwo stmtExch stmtWin))
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnFront.lean. -/
namespace Marked
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Marked.Helpers
open Marked.Helpers.Readers
theorem front_suppsFrom_prefix {m:ℕ} (gs:Lg):
    ∀ L:Ll (Finset (Ff m)),∃ T,Zy gs L=L++T:=by
  induction gs with
  | nil=>intro L;exact ⟨[],by simp [Zy]⟩
  | cons g gs ih=>
    intro L
    obtain ⟨T,hT⟩:=ih (L++[ZG L g])
    exact ⟨[ZG L g]++T,by
      show Zy gs (L++[ZG L g])=_
      rw [hT,List.append_assoc]⟩
theorem front_supp_input {m:ℕ} (gs:Lg) (i:ℕ) (hi:i < m):
    (Zy gs (Zv m)).getD i ∅= {(⟨i,hi⟩:Ff m)}:= by
  obtain ⟨T,hT⟩:=front_suppsFrom_prefix gs (Zv m)
  rw [hT,List.getD_append _ _ _ _ (by simp [Zv];exact hi)]
  simp [Zv,hi]
theorem front_supp_beyond {m:ℕ} (gs:Lg) (w:ℕ) (hw:m+gs.length ≤ w):
    (Zy gs (Zv m)).getD w ∅= ∅:=
  getD_eq_default _ _ (by rw [length_suppsFrom];simp [Zv];omega)
theorem front_supp_gate {m:ℕ} (gs:Lg) (hcl:ZA m gs) (p:ℕ) (g:Gate)
    (hp:gs[p]? = some g) (i:Ff m):
    i ∈ (Zy gs (Zv m)).getD (m+p) ∅ ↔
      ∃ a ∈ g.inputs,i ∈ (Zy gs (Zv m)).getD a ∅:= by
  have ae:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  set L0:=Zy pre (Zv m) with hL0
  have bH:L0.length=m+pre.length:=by rw [hL0,length_suppsFrom];simp [Zv]
  have e:Zy (pre++g :: post) (Zv m)
      = Zy post (L0++[ZG L0 g]):=by
    rw [suppsFrom_append];rfl
  obtain ⟨T,hT⟩:=front_suppsFrom_prefix post (L0++[ZG L0 g])
  have full: ∀ j,j < m+pre.length →
      (Zy (pre++g :: post) (Zv m)).getD j ∅= L0.getD j ∅:= by
    intro j hj
    rw [e,hT,List.getD_append _ _ _ _ (by simp [bH];omega),getD_snoc_ne _ _ _ _ (by omega)]
  have top:(Zy (pre++g :: post) (Zv m)).getD (m+pre.length) ∅
      = ZG L0 g:=by
    rw [e,hT,List.getD_append _ _ _ _ (by simp [bH]),← bH,getD_snoc_eq]
  rw [top,mem_gateSupp]
  constructor
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [full a (ae a ha)];exact hia⟩
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [← full a (ae a ha)];exact hia⟩
section readerBlock7
variable {n:ℕ} {F:(Ff (n+1) → Bb) → Bb} {D:Finset (Ff (n+1))} {gs:Lg}
  {o:ℕ}
theorem front_nlit (DH:DeepHyp F D) {y:Ff (n+1)} (hy:y ∈ D) (c:Bb):
    ¬ ∀ u,F u=xor (u y) c:=by
  intro h
  obtain ⟨x,x',hx⟩:=DH.nc y hy false
  apply hx
  rw [h,h]
  simp
theorem front_fnc (DH:DeepHyp F D) {y:Ff (n+1)} (hy:y ∈ D):
    ∃ x x' : Ff (n+1) → Bb,F x ≠ F x' := by
  obtain ⟨x,x',hx⟩:=DH.nc y hy false
  exact ⟨_,_,hx⟩
theorem front_dep (DH:DeepHyp F D) (L:Least (n+1) F gs o) {y:Ff (n+1)} (hy:y ∈ D):
    y ∈ (Zy gs (Zv (n+1))).getD o ∅:= by
  have hz:zeroOn D (fun _:Ff (n+1)=>false)=fun _=>false:=by
    funext i;simp [zeroOn]
  obtain ⟨x',-,-,hF0,hF1⟩:=DH.win y hy (fun _=>false) (by rw [hz];exact DH.zero)
  by_contra hno
  have aI:=(agree_wiresFrom (update x' y true) x' gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have:k ≠ y:=fun e=>hno (e ▸ hk)
      simp [update_of_ne this])
  have e:F (update x' y true)=F x' := by
    rw [← L.hev,← L.hev]
    exact aI
  rw [hF0,hF1] at e
  cases e
theorem front_dlit (L:Least (n+1) F gs o) (af: ∃ x x' : Ff (n+1) → Bb,F x ≠ F x')
    (p0:ℕ) (hmin: ∀ r < p0,∀ g,gs[r]? = some g → (g.op=GateOp.and ∨ g.op=GateOp.or) →
      ∀ i ∈ D,i ∉ (Zy gs (Zv (n+1))).getD (n+1+r) ∅):
    ∀ w,w < n+1+p0 → (∃ i ∈ D,i ∈ (Zy gs (Zv (n+1))).getD w ∅) →
      ∃ y ∈ D,∃ c:Bb,(∀ u,vl gs u w=xor (u y) c) ∧
        (w=y ∨ ∃ pn,pn < p0 ∧ w=n+1+pn ∧ gs[pn]? = some ⟨GateOp.not,[(y:ℕ)]⟩):=by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    rintro hw ⟨i,hi,his⟩
    by_cases hwn:w < n+1
    · rw [front_supp_input gs w hwn,Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w,hwn⟩,hi,false,fun u=>by rw [vl_input gs u w hwn];simp,Or.inl rfl⟩
    · obtain ⟨r,rfl⟩: ∃ r,w=n+1+r:=⟨w - (n+1),by omega⟩
      cases hg:gs[r]? with
      | none=>
        have ad:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hg
        rw [front_supp_beyond gs _ (by omega)] at his
        simp at his
      | some g=>
        have ds:r < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop,j,hj,hin⟩ | ⟨hop,_⟩
        · obtain ⟨a,ha,hia⟩:=(front_supp_gate gs L.hcl r g hg i).1 his
          rw [hin,List.mem_singleton] at ha
          subst ha
          obtain ⟨y,hy,c,hv,hs⟩:=ih a (by omega) (by omega) ⟨i,hi,hia⟩
          rcases hs with e | ⟨pn,hpn,e,hgpn⟩
          · have cs:g=⟨GateOp.not,[(y:ℕ)]⟩:=by
              cases g
              simp only at hop hin
              rw [hop,hin,e]
            refine ⟨y,hy,!c,fun u=> ?_,Or.inr ⟨r,by omega,rfl,by rw [← cs];exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin,hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have bb:pn < gs.length:=(List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias af r ds y (by have:=y.isLt;omega) (fun u=> ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin,e,
              vl_not gs L.hcl u pn _ hgpn (y:ℕ) rfl rfl,vl_input gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem front_out (DH:DeepHyp F D) (L:Least (n+1) F gs o) (p:ℕ) (g:Gate)
    (hg:gs[p]? = some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (l:ℕ)
    (hl:l ∈ g.inputs) {y:Ff (n+1)} (hy:y ∈ D) (c:Bb)
    (hv: ∀ u,vl gs u l=xor (u y) c):o ≠ n+1+p:=by
  intro e
  obtain ⟨x,x',hx⟩:=DH.nc y hy (xor (ZC g) c)
  have hc: ∀ z:Ff (n+1) → Bb,F (update z y (xor (ZC g) c))=ZC g:=by
    intro z
    rw [← L.hev,e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc,hc])
theorem front_two (DH:DeepHyp F D) (L:Least (n+1) F gs o) (OR:ZJ D gs) (p:ℕ)
    (g:Gate) (hg:gs[p]? = some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (j k:ℕ)
    (hin:g.inputs=[j,k]) (hj:j < n+1+p) (hk:k < n+1+p)
    (yj:Ff (n+1)) (hyj:yj ∈ D) (cj:Bb) (hvj: ∀ u,vl gs u j=xor (u yj) cj)
    (hsj:j=yj ∨ ∃ pn,pn < p ∧ j=n+1+pn ∧ gs[pn]? = some ⟨GateOp.not,[(yj:ℕ)]⟩)
    (yk:Ff (n+1)) (hyk:yk ∈ D) (ck:Bb) (hvk: ∀ u,vl gs u k=xor (u yk) ck)
    (hsk:k=yk ∨ ∃ pn,pn < p ∧ k=n+1+pn ∧ gs[pn]? = some ⟨GateOp.not,[(yk:ℕ)]⟩):
    False:=by
  have af:=front_fnc DH hyj
  have bL:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
  have ci:Reads gs p j:=⟨g,hg,by rw [hin];simp⟩
  have cl:Reads gs p k:=⟨g,hg,by rw [hin];simp⟩
  have aM: ∀ (w:ℕ) (v:Ff (n+1)),v ∈ D → Reads gs p w →
      (w=v ∨ ∃ pn,pn < p ∧ w=n+1+pn ∧ gs[pn]? = some ⟨GateOp.not,[(v:ℕ)]⟩) →
      ∀ p' a,(a=(v:ℕ) ∨ a=w) → Reads gs p' a → n+1+p' ≠ w → p' = p:=by
    intro w v hv hw hs p' a ha hr ah
    rcases hs with e | ⟨r,_,er,ab⟩
    · have db:a=v:=by
        rcases ha with ha | ha
        · exact ha
        · rw [ha,e]
      rw [db] at hr
      exact OR.1 v hv p' p hr (by rw [← e];exact hw)
    · have dt:Reads gs r v:=⟨_,ab,by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have:=OR.1 v hv p' r hr dt
        exact (ah (by rw [this,er])).elim
      · rw [ha,er] at hr
        rw [er] at hw
        exact OR.2 v hv r ab p' p hr hw
  have cc:yj ≠ yk:=by
    intro e
    have bl:j ≠ k:=by
      intro e'
      subst e'
      exact L.no_alias af p bL j hj (fun u=>by
        rw [vl_gate gs L.hcl u p g hg,hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1,hr1,ej,cr⟩ <;> rcases hsk with ek | ⟨r2,hr2,ek,hg2⟩
    · exact bl (by rw [ej,ek,e])
    · have:=OR.1 yj hyj p r2 (by rw [← ej];exact ci) ⟨_,hg2,by rw [← e];simp⟩
      omega
    · have:=OR.1 yk hyk p r1 (by rw [← ek];exact cl) ⟨_,cr,by rw [e];simp⟩
      omega
    · have:=OR.1 yj hyj r1 r2 ⟨_,cr,by simp⟩ ⟨_,hg2,by rw [← e];simp⟩
      exact bl (by rw [ej,ek,this])
  have KC: ∀ u u' : Ff (n+1) → Bb,(∀ i,i ≠ yj → i ≠ yk → u i=u' i) →
      vl gs u (n+1+p)=vl gs u' (n+1+p) → F u=F u' := by
    intro u u' bu ct
    rw [← L.hev,← L.hev]
    refine agree_B gs L.hcl u u' (fun a=>a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k) (o+1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have bd: ¬ (a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k):=hBa
      rw [vl_input gs u a ha,vl_input gs u' a ha]
      apply bu
      · intro e
        exact bd (Or.inl (congrArg Fin.val e))
      · intro e
        exact bd (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' bJ _ bN hr _
      have bc: ¬ (n+1+p' = (yj:ℕ) ∨ n+1+p' = (yk:ℕ) ∨ n+1+p' = j ∨
          n+1+p' = k):=bN
      obtain ⟨a,ha,hBa⟩:=hr
      have bd:a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k:=hBa
      have hR:Reads gs p' a:=⟨g',bJ,ha⟩
      have bE:p' = p:=by
        rcases bd with e | e | e | e
        · exact aM j yj hyj ci hsj p' a (Or.inl e) hR
            (fun e' => bc (Or.inr (Or.inr (Or.inl e'))))
        · exact aM k yk hyk cl hsk p' a (Or.inl e) hR
            (fun e' => bc (Or.inr (Or.inr (Or.inr e'))))
        · exact aM j yj hyj ci hsj p' a (Or.inr e) hR
            (fun e' => bc (Or.inr (Or.inr (Or.inl e'))))
        · exact aM k yk hyk cl hsk p' a (Or.inr e) hR
            (fun e' => bc (Or.inr (Or.inr (Or.inr e'))))
      rw [bE]
      exact ct
    · intro hB
      have bN:o=(yj:ℕ) ∨ o=(yk:ℕ) ∨ o=j ∨ o=k:=hB
      rcases bN with e | e | e | e
      · exact front_nlit DH hyj false (fun x=>by
          rw [← L.hev,e,vl_input gs x yj yj.isLt];simp)
      · exact front_nlit DH hyk false (fun x=>by
          rw [← L.hev,e,vl_input gs x yk yk.isLt];simp)
      · exact front_nlit DH hyj cj (fun x=>by rw [← L.hev,e,hvj])
      · exact front_nlit DH hyk ck (fun x=>by rw [← L.hev,e,hvk])
  have aI: ∀ (x:Ff (n+1) → Bb) (a b a' b' : Bb),∀ i,i ≠ yj → i ≠ yk →
      set2 x yj a yk b i=set2 x yj a' yk b' i:=by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2,set2_o x yj yk a' b' i e1 e2]
  have ac: ∀ (x:Ff (n+1) → Bb) (a b:Bb),
      vl gs (set2 x yj a yk b) (n+1+p)=g.op.eval [xor a cj,xor b ck]:=by
    intro x a b
    rw [vl_gate gs L.hcl _ p g hg,hin]
    simp only [List.map_cons,List.map_nil]
    rw [hvj,hvk,set2_p x cc,set2_q x]
  apply DH.nf yj hyj yk hyk cc
  rcases hop with hop | hop
  · refine ⟨!cj,!ck,fun x=>⟨KC _ _ (aI x _ _ _ _) ?_,KC _ _ (aI x _ _ _ _) ?_⟩⟩ <;>
      rw [ac,ac,hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj,ck,fun x=>⟨KC _ _ (aI x _ _ _ _) ?_,KC _ _ (aI x _ _ _ _) ?_⟩⟩ <;>
      rw [ac,ac,hop] <;> cases cj <;> cases ck <;> rfl
end readerBlock7
theorem stmtFront:ZP:=by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0,hy0⟩:=hD
  have af:=front_fnc DH hy0
  by_cases aN: ∃ p g,gs[p]? = some g ∧ (g.op=GateOp.and ∨ g.op=GateOp.or) ∧
      ∃ i ∈ D,i ∈ (Zy gs (Zv (n+1))).getD (n+1+p) ∅
  · obtain ⟨g,hg,hop,i,hi,his⟩:=Nat.find_spec aN
    set p:=Nat.find aN with hpdef
    have hmin: ∀ r < p,∀ g',gs[r]? = some g' → (g'.op=GateOp.and ∨ g'.op=GateOp.or) →
        ∀ i ∈ D,i ∉ (Zy gs (Zv (n+1))).getD (n+1+r) ∅:=
      fun r hr g' ab hop' i hi his=>Nat.find_min aN hr ⟨g',ab,hop',i,hi,his⟩
    rcases L.hcl p g hg with ⟨hop2,_⟩ | ⟨_,j,k,hj,hk,hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a,ha,hia⟩:=(front_supp_gate gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have aW: ∀ (w:ℕ) (y:Ff (n+1)),
        (w=y ∨ ∃ pn,pn < p ∧ w=n+1+pn ∧ gs[pn]? = some ⟨GateOp.not,[(y:ℕ)]⟩) →
        IsLit (n+1) gs y w:=by
      rintro w y (e | ⟨pn,_,e,hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn,e,hpn⟩
    by_cases mj: ∃ i ∈ D,i ∈ (Zy gs (Zv (n+1))).getD j ∅ <;>
      by_cases mk: ∃ i ∈ D,i ∈ (Zy gs (Zv (n+1))).getD k ∅
    · exfalso
      obtain ⟨yj,hyj,cj,hvj,hsj⟩:=front_dlit L af p hmin j hj mj
      obtain ⟨yk,hyk,ck,hvk,hsk⟩:=front_dlit L af p hmin k hk mk
      exact front_two DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y,hy,c,hv,hs⟩:=front_dlit L af p hmin j hj mj
      refine ⟨p,g,y,j,k,⟨hg,hop,Or.inl hin,hy,aW j y hs,
        fun y' hy' hm=>mk ⟨y',hy',hm⟩⟩,
        front_out DH L p g hg hop j (by rw [hin];simp) hy c hv⟩
    · obtain ⟨y,hy,c,hv,hs⟩:=front_dlit L af p hmin k hk mk
      refine ⟨p,g,y,k,j,⟨hg,hop,Or.inr hin,hy,aW k y hs,
        fun y' hy' hm=>mj ⟨y',hy',hm⟩⟩,
        front_out DH L p g hg hop k (by rw [hin];simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i,hi,hia⟩
      · exact mk ⟨i,hi,hia⟩
  · exfalso
    have hmin: ∀ r < gs.length,∀ g',gs[r]? = some g' →
        (g'.op=GateOp.and ∨ g'.op=GateOp.or) →
        ∀ i ∈ D,i ∉ (Zy gs (Zv (n+1))).getD (n+1+r) ∅:=
      fun r _ g' ab hop' i hi his=>aN ⟨r,g',ab,hop',i,hi,his⟩
    by_cases cO:o < n+1+gs.length
    · obtain ⟨y,hy,c,hv,_⟩:=front_dlit L af gs.length hmin o cO
        ⟨y0,hy0,front_dep DH L hy0⟩
      exact front_nlit DH hy c (fun u=>by rw [← L.hev,hv])
    · obtain ⟨x,x',hxx⟩:=af
      apply hxx
      rw [← L.hev,← L.hev,vl_beyond gs x o (by omega),vl_beyond gs x' o (by omega)]
end Marked
/- Donor: 60bea6f3ed0e64d839dcb20374cffb03a6e44aa2, lean/PEqualNP/MetaComplexity/Helpers/EdgeFnFinal.lean. -/
namespace Marked
theorem stmtML_final:StmtML:=ml_of_front stmtFront
end Marked
namespace Marked
export Helpers.PermInputs (gate_elim_at relabel_size snoc_swap)
export Helpers.Forest (one_gate_at)
end Marked
end PEqualNP.Outside.L_meta_136254

namespace PEqualNP.Outside.L_meta_136254

open PEqualNP.MetaComplexity

private def targetFn (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 3) ||
  (x 2 && x 8) || (x 3 && x 7) || (x 4 && x 6) || (x 4 && x 8) ||
  (x 5 && x 7) || (x 5 && x 9) || (x 7 && x 9) || (x 8 && x 9)

private def marked : Finset (Fin 10) := {0, 1}
private def mate (p : Fin 10) : Fin 10 := if p = 0 then 1 else 0
private def dark : Fin 10 → Bool := fun _ => false
private def bright : Fin 10 → Bool := fun _ => true
private def point (p : Fin 10) : Fin 10 → Bool := fun j => j == p

private def orig : Fin 7 → Fin 10 := ![9, 7, 5, 8, 3, 2, 4]
private def back : Fin 10 → Fin 7 := ![0, 0, 5, 4, 6, 2, 0, 1, 3, 0]
private def coreFn (x : Fin 10 → Bool) : Bool := Core.f12 (x ∘ orig)

private def attach (b : Bool) (x : Fin 10 → Bool) : Bool :=
  coreFn x || (x 6 && (b || x 4))

private def falseSide (p : Fin 10) (x : Fin 10 → Bool) : Bool :=
  coreFn x || (x 6 && (x (mate p) || x 4))

private def trueSide (p : Fin 10) (x : Fin 10 → Bool) : Bool :=
  coreFn x || (x (mate p) || x 6)

private def loose (p : Fin 10) (x : Fin 10 → Bool) : Bool :=
  coreFn x || x (mate p)

private def pivot (p : Fin 10) (x : Fin 10 → Bool) : Fin 10 → Bool :=
  Function.update (Marked.zeroOn marked x) (mate p) (!x 6)

private abbrev triple (p q : Fin 10) (a b : Bool) (x : Fin 10 → Bool) : Prop :=
    targetFn (Function.update (Function.update x p (!a)) q b) =
        targetFn (Function.update (Function.update x p a) q (!b)) ∧
    targetFn (Function.update (Function.update x p a) q (!b)) =
        targetFn (Function.update (Function.update x p (!a)) q (!b))

private theorem varied : ∀ (p : Fin 10), p ∈ marked → ∀ b : Bool,
    targetFn (Function.update dark p b) ≠ targetFn (Function.update bright p b) := by decide

private theorem noTriple : ∀ (p q : Fin 10) (a b : Bool), p ∈ marked → q ∈ marked → p ≠ q →
    ¬ (triple p q a b dark ∧ triple p q a b (point 6)) := by decide

private theorem pivotStatic : ∀ (p i : Fin 10), p ∈ marked → i ∉ marked →
    ∀ x : Fin 10 → Bool, pivot p x i = x i := by
  intro p i hp hi x
  have hm : mate p ∈ marked := (by decide : ∀ j, j ∈ marked → mate j ∈ marked) p hp
  have hne : i ≠ mate p := by
    intro e
    rw [e] at hi
    exact hi hm
  simp [pivot, Marked.zeroOn, hi, hne]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem pivotTable : ∀ (p : Fin 10), p ∈ marked → ∀ x : Fin 10 → Bool,
    targetFn (Marked.zeroOn marked x) = false →
    pivot p x p = false ∧ targetFn (pivot p x) = false ∧
      targetFn (Function.update (pivot p x) p true) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem markedMono : ∀ x : Fin 10 → Bool,
    targetFn (Marked.zeroOn marked x) = true → targetFn x = true := by decide +kernel

private theorem markedSpec : Marked.DeepHyp targetFn marked := by
  refine ⟨?_, ?_, ?_, markedMono, rfl⟩
  · intro p hp b
    exact ⟨dark, bright, varied p hp b⟩
  · intro p hp q hq hne
    rintro ⟨a, b, hh⟩
    exact noTriple p q a b hp hq hne ⟨hh dark, hh (point 6)⟩
  · intro p hp x hx
    obtain ⟨h0, h1, h2⟩ := pivotTable p hp x hx
    exact ⟨pivot p x, fun i hi => pivotStatic p i hp hi x, h0, h1, h2⟩

private theorem lowCore (s : ℕ) (h : HasCircuitSize 10 coreFn s) : 11 ≤ s := by
  have hc := Marked.relabel_size back coreFn s h
  have he : (fun x => coreFn (x ∘ back)) = Core.f12 := by
    funext x
    rfl
  rw [he] at hc
  exact Core.lb12 s hc

private theorem monoSize {f : (Fin 10 → Bool) → Bool} {s t : ℕ}
    (hst : s ≤ t) (h : HasCircuitSize 10 f s) : HasCircuitSize 10 f t := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, hs.trans hst, he⟩

private theorem lower0 {f g : (Fin 10 → Bool) → Bool} (p : Fin 10) {k : ℕ} (hk : 0 < k)
    (hdep : ∃ x : Fin 10 → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin 10 → Bool, g x ≠ g y)
    (he : (fun x => f (Function.update x p false)) = g)
    (hl : ∀ t, HasCircuitSize 10 g t → k ≤ t) :
    ∀ s, HasCircuitSize 10 f s → k + 1 ≤ s := by
  intro s hs
  have hn : ∃ x y : Fin 10 → Bool, f (Function.update x p false) ≠ f (Function.update y p false) := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨x, y, fun h => hxy ((congrFun he x).symm.trans (h.trans (congrFun he y)))⟩
  have hd := Marked.one_gate_at 9 f p false (s - 1) hdep hn (monoSize (by omega) hs)
  rw [he] at hd
  have := hl (s - 1) hd
  omega

private theorem coreNC : ∃ x y : Fin 10 → Bool, coreFn x ≠ coreFn y :=
  ⟨dark, bright, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem attachEq (b : Bool) : (fun x => attach b (Function.update x 6 false)) = coreFn := by
  cases b
  · funext x
    exact (by decide +kernel : ∀ x, attach false (Function.update x 6 false) = coreFn x) x
  · funext x
    exact (by decide +kernel : ∀ x, attach true (Function.update x 6 false) = coreFn x) x

private theorem lowAttach (b : Bool) : ∀ s, HasCircuitSize 10 (attach b) s → 12 ≤ s :=
  lower0 6 (by decide : 0 < 11) ⟨point 4, by cases b <;> decide⟩ coreNC (attachEq b) lowCore

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem looseEq : ∀ p : Fin 10, p ∈ marked → ∀ x : Fin 10 → Bool,
    loose p (Function.update x (mate p) false) = coreFn x := by decide +kernel

private theorem lowLoose (p : Fin 10) (hp : p ∈ marked) :
    ∀ s, HasCircuitSize 10 (loose p) s → 12 ≤ s :=
  lower0 (mate p) (by decide : 0 < 11)
    ⟨dark, (by decide : ∀ q : Fin 10, q ∈ marked →
      loose q (Function.update dark (mate q) (!dark (mate q))) ≠ loose q dark) p hp⟩
    coreNC (funext (looseEq p hp)) lowCore

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem trueSideEq : ∀ p : Fin 10, p ∈ marked → ∀ x : Fin 10 → Bool,
    trueSide p (Function.update x 6 false) = loose p x := by decide +kernel

private theorem lowTrueSide (p : Fin 10) (hp : p ∈ marked) :
    ∀ s, HasCircuitSize 10 (trueSide p) s → 13 ≤ s :=
  lower0 6 (by decide : 0 < 12)
    ⟨dark, (by decide : ∀ q : Fin 10, q ∈ marked →
      trueSide q (Function.update dark 6 (!dark 6)) ≠ trueSide q dark) p hp⟩
    ⟨dark, bright, (by decide : ∀ q : Fin 10, q ∈ marked → loose q dark ≠ loose q bright) p hp⟩
    (funext (trueSideEq p hp)) (lowLoose p hp)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem falseSideEq : ∀ p : Fin 10, p ∈ marked → ∀ b : Bool, ∀ x : Fin 10 → Bool,
    falseSide p (Function.update x (mate p) b) = attach b x := by decide +kernel

private theorem lowFalseSide (p : Fin 10) (hp : p ∈ marked) (s : ℕ)
    (hs : HasCircuitSize 10 (falseSide p) s) : 14 ≤ s := by
  have hd : ∃ x : Fin 10 → Bool,
      falseSide p (Function.update x (mate p) (!x (mate p))) ≠ falseSide p x :=
    ⟨point 6, (by decide : ∀ q : Fin 10, q ∈ marked →
      falseSide q (Function.update (point 6) (mate q) (Bool.not (point 6 (mate q)))) ≠
        falseSide q (point 6)) p hp⟩
  have hn : ∀ b : Bool, ∃ x y : Fin 10 → Bool,
      falseSide p (Function.update x (mate p) b) ≠ falseSide p (Function.update y (mate p) b) :=
    fun b => ⟨dark, bright, (by decide : ∀ q : Fin 10, q ∈ marked → ∀ b : Bool,
      falseSide q (Function.update dark (mate q) b) ≠ falseSide q (Function.update bright (mate q) b)) p hp b⟩
  obtain ⟨b, s', hsave, hcor⟩ := Marked.gate_elim_at 9 (falseSide p) (mate p) s hd hn hs
  rw [funext (falseSideEq p hp b)] at hcor
  have := lowAttach b s' hcor
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem targetFalse : ∀ p : Fin 10, p ∈ marked → ∀ x : Fin 10 → Bool,
    targetFn (Function.update x p false) = falseSide p x := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem targetTrue : ∀ p : Fin 10, p ∈ marked → ∀ x : Fin 10 → Bool,
    targetFn (Function.update x p true) = trueSide p x := by decide +kernel

lemma finalBound (s : ℕ) (h : HasCircuitSize 10 targetFn s) : 17 ≤ s := by
  obtain ⟨p, hp, hpays⟩ := Marked.stmtML_final 9 targetFn marked s markedSpec ⟨0, by decide⟩ h
  rcases hpays with ⟨s', hsave, hcor⟩ | ⟨s', hsave, hcor⟩
  · rw [funext (targetFalse p hp)] at hcor
    have := lowFalseSide p hp s' hcor
    omega
  · rw [funext (targetTrue p hp)] at hcor
    have := lowTrueSide p hp s' hcor
    omega

end PEqualNP.Outside.L_meta_136254

theorem PEqualNP.Outside.L_meta_136254 :
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 8) || (x 3 && x 7) || (x 4 && x 6) || (x 4 && x 8) || (x 5 && x 7) || (x 5 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 17 ≤ t :=
  PEqualNP.Outside.L_meta_136254.finalBound
