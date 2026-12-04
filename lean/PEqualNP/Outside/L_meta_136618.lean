import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_136618
-- Restricted-cofactor argument from 8c971b5bbba89ea0c2e1f8125d0922d6062c97d5:lean/PEqualNP/Outside/L_meta_8451.lean.
-- Reuse the residual verifier's corresponding relabeling and gate elimination lemmas.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity renaming HasCircuitSize → H
open Bool renaming and_comm → J0,or_comm → J3,or_eq_false_iff → J4,or_false → J5,true_bne → J6
open Fin renaming insertNth → J7,insertNth_apply_succAbove → J8,last → J9,snoc → Ja
open Finset renaming card_insert_of_notMem → Jb,card_singleton → Jc,mem_insert → Jd,mem_singleton → Je
open Function renaming Bijective → Jf,Injective → Jg,bijective_id → Jh,update → Ji,update_apply → Jj,update_comp_equiv → Jk,update_of_ne → Jl
open PEqualNP.CircuitLowerBounds.GateOp renaming and → Jm,eval → Jn,not → Jo,or → Jp
open List renaming any_cons → Jq,any_nil → Jr,append_of_mem → Js,contains_eq_mem → Jt,drop_eq_getElem_cons → Ju,finRange → Jv,foldl_append → Jw,getD_append → Jx,getD_eq_default → Jy,getD_eq_getElem → Jz,getElem?_append_left → Y0,getElem?_append_right → Y1,getElem?_drop → Y2,getElem?_eq_getElem → Y3,getElem?_eq_none → Y4,getElem_drop → Y5,getElem_of_mem → Y6,length → Y7,length_append → Y8,length_cons → Y9,length_nil → Ya,length_singleton → Yb,length_take → Yc,map_congr_left → Yd,map_cons → Ye,map_nil → Yf,mem_append_left → Yg,mem_append_right → Yh,mem_cons_of_mem → Yi,mem_cons_self → Yj,mem_finRange → Yk,mem_of_mem_erase → Yl,mem_singleton → Ym,not_mem_nil → Yn,ofFn → Yo,perm_cons_erase → Yp,perm_ext_iff_of_nodup → Yq,range → Yr,sum_cons → Ys,take_append_drop → Yt,take_of_length_le → Yu,take_succ_eq_append_getElem → Yv
open Nat renaming add → Yw,add_div_right → Yx,add_mul_div_right → Yy,add_sub_cancel' → Yz,beq → V0,beq_eq → V1,ble → V2,ble_eq → V3,div_add_mod → V4,div_div_eq_div_mul → V5,div_eq_of_lt → V6,exists_eq_add_of_le' → V7,find_min' → V8,land → V9,lor → Va,lt_pow_two_of_testBit → Vb,min_eq_left → Vc,mod_lt → Vd,mul_add_div → Ve,mul_comm → Vf,pow_add → Vg,pow_le_pow_right → Vh,pow_succ → Vi,shiftRight → Vj,strong_induction_on → Vk,sub → Vl,sub_add_cancel → Vm,testBit_div_two_pow → Vn,testBit_eq_decide_div_mod_eq → Vo,testBit_lt_two_pow → Vp,testBit_mod_two_pow → Vq,testBit_one_zero → Vr,testBit_shiftLeft → Vs,testBit_succ → Vt,testBit_two_pow → Vu,xor → Vv,zero_lt_succ → Vw
open Or renaming inl → Vx,inr → Vy
open Sum renaming inl → Vz,inr → Z0
-- Ported from 8c971b5bbba89ea0c2e1f8125d0922d6062c97d5:lean/PEqualNP/Outside/L_meta_982.lean,conjunct 31 (lb20).
-- Certificate table indices are renumbered to retain only the entries used here.
namespace Residual
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma bFT:(false=true)=False:=Bool.false_eq_true
lemma bTA {b:Bool}:(true&&b)=b:=Bool.true_and b
lemma bOT {a b:Bool}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma bAT {a b:Bool}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma bNF:(!false)=true:=Bool.not_false
lemma bNT {b:Bool}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma lAA {α:Type _} (l1 l2 l3:List α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma lMC {α β:Type _} {f : α->β} {a : α} {l:List α}:(a::l).map f=f a::l.map f:=Ye
lemma lMM {α:Type _} {a b : α} {l:List α}:a ∈ b::l ↔ a=b\/a ∈ l:=List.mem_cons
lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=Y9
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=Y8
lemma lRC {α:Type _} {a : α} {l:List α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma lFC {α β:Type _} {f : α->β->β} {b : β} {a : α} {l:List α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma lAL {α:Type _} {p : α->Bool} {l:List α}:l.all p=true ↔ ∀ x ∈ l,p x=true:=List.all_eq_true
lemma lAN {α:Type _} {p : α->Bool} {l:List α}:l.any p=true ↔ ∃ x ∈ l,p x=true:=List.any_eq_true
lemma nTB {n i:Nat}:(2 ^ n - 1).testBit i=decide (i < n):=by simp [Nat.testBit_two_pow_sub_one]
lemma nEQ {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma nTO {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp [Nat.testBit_or]
lemma nTA {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp [Nat.testBit_and]
lemma nTX {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^ y.testBit i):=by simp [Nat.testBit_xor]
lemma nTS {x k i:Nat}:(x >>> k).testBit i=x.testBit (k+i):=by simp [Nat.testBit_shiftRight]
lemma nLO {x y:Nat}:Va x y=x|||y:=Nat.lor_eq
lemma nLA {x y:Nat}:V9 x y=x&&&y:=Nat.land_eq
lemma nXO {x y:Nat}:Vv x y=x^^^y:=Nat.xor_eq
lemma nZT {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Ji f a v b=f b:=Jl h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Ji f a v a=v:=Function.update_self a v f
lemma lMA {α β:Type _} {f : α->β} {l1 l2:List α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma lLM {α β:Type _} (f : α->β) {l:List α}:(l.map f).length=l.length:=List.length_map f
lemma lRR {α:Type _} {l:List α}:l.reverse.reverse=l:=List.reverse_reverse l
lemma lANil {α:Type _} {l:List α}:l++[]=l:=List.append_nil l
lemma lCA {α:Type _} {a : α} {l1 l2:List α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma lPM {α:Type _} {a : α} {l₁ l₂:List α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma nAC (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma nAZ {a:Nat}:a+0=a:=Nat.add_zero a
lemma nZL (a:Nat) : 0<=a:=Nat.zero_le a
lemma bOS {a:Bool}:(a||a)=a:=Bool.or_self a
lemma bOTR {a:Bool}:(a||true)=true:=Bool.or_true a
lemma bTOR {a:Bool}:(true||a)=true:=Bool.true_or a
lemma bATR {a:Bool}:(a&&true)=a:=Bool.and_true a
lemma bBT {a:Bool}:(a ^^ true)=!a:=Bool.bne_true a
lemma n2P (n:Nat) : 0 < 2 ^ n:=Nat.two_pow_pos n
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma fCD {α β γ:Type _} (f : β->γ) (g : α->β):f ∘ g=fun x=> f (g x):=Function.comp_def f g
lemma lPR {α:Type _} (l:List α):l.Perm l:=List.Perm.refl l
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=Jy l d h
lemma lPC {α:Type _} (x : α) {l1 l2:List α} (h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
abbrev BFn (n : ℕ):=(Fin n->Bool)->Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g=> w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,Jw]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil=> intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i=> w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
lemma ve (gs:List Gate) (w:List Bool) (i : ℕ) (h:i < w.length) :
   (q3 gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=y1 gs w
 rw [ht,Jx _ _ _ _ h]
def Ok (g:Gate):Prop :=
 g.op ∈ ({Jm,Jp,Jo}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact Jx _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a=> L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil=> simp
 | cons b l ih=> simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g=> L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=Yo fun i:Fin n=> {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil=> intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i=> w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply Yd
     intro a ha
     exact h3 a (fun i hi=> hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (Yo x) (Yo y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def Cnt {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))):Prop :=
 ∀ W:Finset ℕ,(W.biUnion fun j=> L.getD j ∅).card<=t+W.card
lemma q166 {n : ℕ}:Cnt 0 (qr n):=by
 intro W
 refine le_trans Finset.card_biUnion_le ?_
 rw [zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _
 by_cases hjn:j < n
 . simp [qr,hjn]
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q194 {n : ℕ} (t : ℕ) (L:List (Finset (Fin n))) (g:Gate) (hg:g.inputs.length<=2)
   (h:Cnt t L):Cnt (t+1) (L++[yb L g]):=by
 intro W
 by_cases hW:L.length ∈ W
 . have hsub:(W.biUnion fun j=> (L++[yb L g]).getD j ∅)
       ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j=> L.getD j ∅):=by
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
   have hc1:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card - 1)+2:=by
     refine le_trans (Finset.card_union_le _ _) ?_
     rw [Finset.card_erase_of_mem hW]
     exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
   have hWpos : 1<=W.card:=Finset.card_pos.2 ⟨_,hW⟩
   have:=h (W.erase L.length ∪ g.inputs.toFinset)
   have:=Finset.card_le_card hsub
   omega
 . have heq:(W.biUnion fun j=> (L++[yb L g]).getD j ∅)
       = (W.biUnion fun j=> L.getD j ∅):=by
     apply Finset.biUnion_congr rfl
     intro j hj
     exact q8 _ _ _ _ (fun e=> hW (e ▸ hj))
   rw [heq]
   have:=h W
   omega
lemma q118 {n : ℕ} (gs:List Gate):∀ (t : ℕ) (L:List (Finset (Fin n))),
   (∀ g ∈ gs,Ok g)->Cnt t L->Cnt (t+gs.length) (zb gs L):=by
 induction gs with
 | nil=> intro t L _ h;exact h
 | cons g gs ih =>
   intro t L hok h
   have:=ih (t+1) (L++[yb L g]) (fun g' hg' => hok g' (Yi _ hg'))
     (q194 t L g (hok g Yj).2 h)
   rw [lLC,show t+(gs.length+1)=t+1+gs.length by omega]
   exact this
lemma q117 (n : ℕ) (f:(Fin n->Bool)->Bool) (T:Finset (Fin n))
   (hdep:∀ i ∈ T,∃ x:Fin n->Bool,f (Ji x i (!x i))≠f x)
   (s : ℕ) (h:H n f s):T.card<=s+1:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set S:=(zb C.gates (qr n)).getD C.output ∅ with hS
 have hall:T ⊆ S:=by
   intro i hiT
   by_contra hi
   obtain ⟨x,hx⟩:=hdep i hiT
   apply hx
   have hag:=(k6 (Ji x i (!x i)) x C.gates _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠i:=fun e=> hi (e ▸ hk)
       simp [fUN this])
   rw [← hev,← hev]
   exact hag
 have hc:=q118 C.gates 0 (qr n) ok q166 {C.output}
 simp only [Finset.singleton_biUnion,Jc,zero_add] at hc
 rw [← hS] at hc
 have:=Finset.card_le_card hall
 omega
def vg (g:Gate):Gate :=
 match g.op with
 | Jo=> ⟨Jo,g.inputs.take 1⟩
 | _=> g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [Jn]
def NOk (g:Gate):Prop:=Ok g/\(g.op=Jo->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=Jm:=h
   subst this;exact ⟨⟨Vx rfl,hlen⟩,by simp [vg]⟩
 . have:op=Jp:=h
   subst this;exact ⟨⟨Vy (Vx rfl),hlen⟩,by simp [vg]⟩
 . have:op=Jo:=h
   subst this
   refine ⟨⟨Vy (Vy rfl),?_⟩,fun _=> ?_⟩ <;> simp [vg] <;> omega
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil=> intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i=> w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Vz c=> c
 | Z0 j=> w.getD j false
def qn (m : ℕ):Stat->Prop
 | Vz _=> True
 | Z0 j=> j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | []=> (none,Vz true)
 | Vz c::_=> (none,Vz (!c))
 | Z0 j::_=> (some ⟨Jo,[j]⟩,Z0 m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | []=> (none,Vz true)
 | [Vz c]=> (none,Vz c)
 | [Z0 j]=> (none,Z0 j)
 | [Vz c,Vz d]=> (none,Vz (c&&d))
 | [Vz c,Z0 j]=> (none,bif c then Z0 j else Vz false)
 | [Z0 j,Vz c]=> (none,bif c then Z0 j else Vz false)
 | [Z0 j,Z0 k]=> (some ⟨Jm,[j,k]⟩,Z0 m)
 | _=> (none,Vz false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | []=> (none,Vz false)
 | [Vz c]=> (none,Vz c)
 | [Z0 j]=> (none,Z0 j)
 | [Vz c,Vz d]=> (none,Vz (c||d))
 | [Vz c,Z0 j]=> (none,bif c then Vz true else Z0 j)
 | [Z0 j,Vz c]=> (none,bif c then Vz true else Z0 j)
 | [Z0 j,Z0 k]=> (some ⟨Jp,[j,k]⟩,Z0 m)
 | _=> (none,Vz false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | Jm=> ko m ins
 | Jp=> ji m ins
 | Jo=> wr m ins
 | _=> (none,Vz false)
def q161 (m : ℕ) (g:Gate):Prop :=
 (g.op=Jo/\∃ j,j < m/\g.inputs=[j]) \/
 ((g.op=Jm\/g.op=Jp)/\∃ j k,j < m/\k < m/\g.inputs=[j,k])
lemma j2 {m : ℕ} {g:Gate} (h:q161 m g):∀ a ∈ g.inputs,a < m:=by
 rcases h with ⟨_,j,hj,hin⟩ | ⟨_,j,k,hj,hk,hin⟩
 . intro a ha;simp [hin] at ha;omega
 . intro a ha;simp [hin] at ha;rcases ha with rfl | rfl <;> omega
def yq (n : ℕ) (gs:List Gate):Prop :=
 ∀ p g,gs[p]?=some g->q161 (n+p) g
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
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
lemma q80 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hv:∀ s ∈ ins,qn m s) :
   ∀ g ∈ (qg op m ins).1,q161 m g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg
   subst hg
   exact Vy ⟨Vx rfl,_,_,hv (Z0 _) (by simp),hv (Z0 _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg
   subst hg
   exact Vy ⟨Vy rfl,_,_,hv (Z0 _) (by simp),hv (Z0 _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [wr] at hg
   subst hg
   exact Vx ⟨rfl,_,hv (Z0 _) (by simp),rfl⟩
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=Jm\/op=Jp\/op=Jo) (hlen:ins.length<=2)
   (hnot:op=Jo->ins.length<=1) (hc:∃ c,Vz c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=Jm\/op=Jp\/op=Jo)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,Jn]
   . cases a <;> simp_all [qg,ko,qn,ze,Jn,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ko,qn,ze,Jn,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,Jn]
   . cases a <;> simp_all [qg,ji,qn,ze,Jn,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ji,qn,ze,Jn,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,Jn]
   . cases a <;> simp_all [qg,wr,qn,ze,Jn,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=> acc.1.getD i (Vz false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=> acc.1.getD i (Vz false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,Jw]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil=> intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,Ya]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil=> intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil=> intro acc h;exact h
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
 | nil=> intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i=> acc.1.getD i (Vz false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Vz false)=Vz c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil=> intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g Yj
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i=> acc.1.getD i (Vz false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i=> acc.1.getD i (Vz false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (Yi _ hg'))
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
         (g.inputs.map fun i=> acc.1.getD i (Vz false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Vz _,_=> trivial
 | Z0 _,hj=> lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Vz _,_=> rfl
 | Z0 _,hj=> Jx _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Vz false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Vz false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=> intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (Yi _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i=> acc.1.getD i (Vz false) with hins
   have hgok:=hok g Yj
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i=> w.getD i false:=by
     rw [hins,lMMp]
     apply Yd
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Vz false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Vz false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
lemma q100 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,Ok g)->(∀ i,qn (n+acc.2.length) (acc.1.getD i (Vz false))) ->
   yq n acc.2->yq n (elim n gs acc).2:=by
 induction gs with
 | nil=> intro acc _ _ hc;exact hc
 | cons g gs ih =>
   intro acc hok hv hc
   have hstep:=ih (qa n acc g) (fun g' hg' => hok g' (Yi _ hg'))
   apply hstep
   . intro i
     set ins:=g.inputs.map fun i=> acc.1.getD i (Vz false) with hins
     have hgok:=hok g Yj
     have hs:=kn g.op hgok.1 (List.replicate (n+acc.2.length) false) ins
       (by simpa [hins] using hgok.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         simpa using hv a)
     simp only [List.length_replicate] at hs
     show qn (n+(acc.2++_).length) ((acc.1++[_]).getD i (Vz false))
     rw [lLA,← nAA]
     by_cases hil:i=acc.1.length
     . subst hil;rw [z0];exact hs.1
     . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
   . intro p g' hp
     simp only [qa] at hp
     by_cases hlt:p < acc.2.length
     . rw [Y0 hlt] at hp
       exact hc p g' hp
     . rw [Y1 (by omega)] at hp
       set r:=qg g.op (n+acc.2.length)
         (g.inputs.map fun i=> acc.1.getD i (Vz false)) with hr
       cases ho:r.1 with
       | none=> simp [ho] at hp
       | some g0 =>
         rw [ho] at hp
         have hp0:p - acc.2.length=0:=by
           have:=(List.getElem?_eq_some_iff.1 hp).1
           simp at this;omega
         have hpeq:p=acc.2.length:=by omega
         rw [hp0] at hp
         simp at hp
         subst hp
         rw [hpeq]
         exact q80 g.op (n+acc.2.length) _ (by
           intro s hs
           obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
           exact hv a) g0 (by rw [← hr,ho];rfl)
def qd (n : ℕ) (b:Bool):List Stat :=
 Yo (fun i:Fin n=> Z0 (i : ℕ))++[Vz b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Vz false)=Vz b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (Yo y) (Yo y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(Yo (fun i:Fin n=> (Z0 (i : ℕ):Stat))).length=n:=by simp
 have l2:(Yo y).length=n:=by simp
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
   Yo (Ja y b:Fin (n+1)->Bool)=Yo y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->J9 n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->J9 n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=> intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (Yi _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e=> hno g Yj (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   J9 n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Je]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Ji x (J9 n) (!x (J9 n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Ja y b)≠f (Ja y' b))
   (h:H (n+1) f s) :
   ∃ s',s'+1<=s/\H n (fun y:Fin n->Bool=> f (Ja y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (Yo x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (Yo y) (q3 gs (Yo (Ja y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg=> (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (Yo y)) (acc.1.getD C.output (Vz false))
       = f (Ja y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Vz false) with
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
       simp only [Ya,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Vz false)=Vz b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Ji x (J9 n) (!x (J9 n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠J9 n:=fun e=> hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=Jm\/op=Jp\/op=Jo) (hlen:ins.length<=2)
   (hnot:op=Jo->ins.length<=1) (b:Bool)
   (hand:op=Jm->b=false) (hor:op=Jp->b=true)
   (hc:Vz b ∈ ins):∃ c,(qg op m ins).2=Vz c:=by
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
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Vz false)=Vz c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i=> acc.1.getD i (Vz false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i=> acc.1.getD i (Vz false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | Jp=> true
 | _=> false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Vz false)=Vz (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Vz false)=Vz c:=by
 have e:(qa n acc g).1.getD acc.1.length (Vz false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i=> acc.1.getD i (Vz false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=> by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,Jw]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil=> intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,Ya]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->J9 n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->J9 n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=> intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (Yi _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g Yj a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:J9 n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Vz false)≠Vz c) :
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
 obtain ⟨pre,post,rfl⟩:=Js hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h=> hnok g' (Yg _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h=> hnok g' (Yh _ (Yi _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b=> by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Vz false)=Vz b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b=> q29 n pre (qd n b,[])
 have hB2:=fun b=> vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Vz false)
     = Vz b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b=> q29 n post (qa n (elim n pre (qd n b,[])) g)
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
   refine q124 n (fun j=> j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e=> hj (Vx e)
       . exact fun e=> hj (Vy e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Ji x (J9 n) (!x (J9 n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Ja y b)≠f (Ja y' b))
   (h:H (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     H n (fun y:Fin n->Bool=> f (Ja y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (Yo x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (Yo y) (q3 gs (Yo (Ja y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg=> (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (Yo y))
       ((elim n gs (qd n b,[])).1.getD C.output (Vz false))=f (Ja y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Vz false)≠Vz c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:J9 n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Ji x (J9 n) (!x (J9 n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠J9 n:=fun e=> hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Vz false) with
 | inl c=> exact absurd hst (hout b c)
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
 w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i=> W'.getD i false)
     = g.op.eval (g.inputs.map fun i=> W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply Yd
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
   rw [Jx _ _ _ _ hlt,Jx _ _ _ _ hw]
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
 | nil=> intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (Yo (x ∘ π)) (Yo x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [Jz _ _ (by simp),Jz _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:H n h s):H m (fun x=> h (x ∘ π)) s:=by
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
   (Ja (fun j:Fin n=> x (Equiv.swap p (J9 n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (J9 n))
     = Ji x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (J9 n) j≠J9 n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (J9 n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Ji x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Ji x p b)≠f (Ji y p b))
   (h:H (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     H (n+1) (fun x=> f (Ji x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (J9 n) with hσ
 have hg:H (n+1) (fun x=> f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (J9 n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x=> f (x ∘ σ)) (Ji x (J9 n) (!x (J9 n)))
       ≠ (fun x=> f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Jk,hsl,hss]
   have:(x0 ∘ ⇑σ) (J9 n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x=> f (x ∘ σ)) (Ja y b)≠(fun x=> f (x ∘ σ)) (Ja y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j=> x (σ j.castSucc),fun j=> y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n=> σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool=> (fun x=> f (x ∘ σ)) (Ja y b))
       (x ∘ fun j:Fin n=> σ j.castSucc))
     = fun x=> f (Ji x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Ji x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Ji x p b)≠f (Ji y p b))
   (h:H (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     H (n+1) (fun x=> f (Ji x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (J9 n) with hσ
 have hg:H (n+1) (fun x=> f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (J9 n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x=> f (x ∘ σ)) (Ji x (J9 n) (!x (J9 n)))
       ≠ (fun x=> f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Jk,hsl,hss]
   have:(x0 ∘ ⇑σ) (J9 n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x=> f (x ∘ σ)) (Ja y b)≠(fun x=> f (x ∘ σ)) (Ja y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j=> x (σ j.castSucc),fun j=> y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n=> σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool=> (fun x=> f (x ∘ σ)) (Ja y b))
       (x ∘ fun j:Fin n=> σ j.castSucc))
     = fun x=> f (Ji x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
def val (gs:List Gate) (n : ℕ) (a : ℕ):BFn n :=
 fun x=> (q3 gs (Yo x)).getD a false
lemma q172 (gs:List Gate) (n : ℕ) (i:Fin n):val gs n i=fun x=> x i:=by
 funext x
 unfold val
 rw [ve _ _ _ (by simp)]
 simp
lemma q60 {α:Type} (gs:List α) (p : ℕ) (g : α) (hp:gs[p]?=some g) :
   ∃ pre post,gs=pre++g::post/\pre.length=p:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hp).1
 have hget:gs[p]=g:=(List.getElem?_eq_some_iff.1 hp).2
 refine ⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have h1:gs=gs.take p++gs.drop p:=(Yt p gs).symm
 have h2:gs.drop p=gs[p]::gs.drop (p+1):=Ju hlt
 exact h1.trans (by rw [h2,hget])
lemma q103 (n : ℕ) (gs:List Gate) (p : ℕ) (g:Gate) (hp:gs[p]?=some g)
   (hlt:∀ a ∈ g.inputs,a < n+p) (x:Fin n->Bool) :
   val gs n (n+p) x=g.op.eval (g.inputs.map fun a=> val gs n a x):=by
 obtain ⟨pre,post,rfl,hlen⟩:=q60 gs p g hp
 unfold val
 have h1:q3 (pre++g::post) (Yo x)=q3 post
     (q3 pre (Yo x) ++
       [g.op.eval (g.inputs.map fun i=> (q3 pre (Yo x)).getD i false)]):=by
   rw [zd];rfl
 have hl:(q3 pre (Yo x)).length=n+p:=by
   rw [qu];simp [hlen]
 rw [h1,ve _ _ _ (by simp [hl]),z2 _ _ _ _ hl]
 congr 1
 apply Yd
 intro a ha
 have hal:=hlt a ha
 have e1:=ve post (q3 pre (Yo x) ++
       [g.op.eval (g.inputs.map fun i=> (q3 pre (Yo x)).getD i false)]) a
       (by simp [hl];omega)
 rw [e1,Jx _ _ _ _ (by omega)]
def vi (n : ℕ):List Stat:=Yo fun i:Fin n=> Z0 (i : ℕ)
lemma q165 (n : ℕ) (y:Fin n->Bool) :
   Inv n (Yo y) (Yo y) (vi n,[]):=by
 refine ⟨by simp [vi],?_⟩
 intro i
 by_cases hlt:i < n
 . simp [vi,hlt,qn,ze,q3]
 . rw [lGD _ _ (by simp [vi];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma q48 (n : ℕ) (f:BFn n) (s : ℕ)
   (hnc:∃ y y':Fin n->Bool,f y≠f y') (h:H n f s) :
   ∃ gs o,yq n gs/\gs.length<=s/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set acc:=elim n C.gates (vi n,[]) with hacc
 have hinv:∀ y:Fin n->Bool,Inv n (Yo y) (q3 C.gates (Yo y)) acc :=
   fun y=> j7 n _ (by simp) C.gates _ _ ok (q165 n y)
 have hcl:yq n acc.2:=by
   apply q100 n C.gates (vi n,[]) ok
   . intro i
     by_cases hlt:i < n
     . simp [vi,hlt,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
   . intro p g hp;simp at hp
 have hlen:acc.2.length<=s:=by
   have:=q29 n C.gates (vi n,[])
   rw [← hacc] at this
   simp only [Ya,zero_add] at this
   omega
 cases hst:acc.1.getD C.output (Vz false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   have e1:=((hinv y).2 C.output).2
   have e2:=((hinv y').2 C.output).2
   rw [hst] at e1 e2
   have h1:(q3 C.gates (Yo y)).getD C.output false=f y:=hev y
   have h2:(q3 C.gates (Yo y')).getD C.output false=f y':=hev y'
   rw [← h1,← h2,← e1,← e2];rfl
 | inr j =>
   have hj:j < n+acc.2.length:=by
     obtain ⟨y,_,_⟩:=hnc
     have:=((hinv y).2 C.output).1
     rw [hst] at this
     exact this
   refine ⟨acc.2,j,hcl,hlen,hj,?_⟩
   intro x
   have e1:=((hinv x).2 C.output).2
   rw [hst] at e1
   exact e1.trans (hev x)
def qk {α:Type} (b:Bool) (x : α) (xs:List α):List α :=
 if b then x::xs else xs
def Run {α:Type} (inv : α->α) (meet join : α->α->α) (y : α) (t : ℕ) (ws:List α):Prop :=
 ∀ P : ℕ->List α->Prop,P 0 [y] ->
   (∀ {s xs zs},List.Perm xs zs->P s xs->P s zs) ->
   (∀ {s a r} (neg save:Bool),P s ((if neg then inv a else a)::qk save a r) ->
     P (s+1) (a::r)) ->
   (∀ {s a b r} (c ka kb:Bool),
     P s ((if c then meet a b else join a b)::qk ka a (qk kb b r)) ->
     P (s+1) (a::b::r))->P t ws
lemma Run.done {α inv meet join y} : @Run α inv meet join y 0 [y]:=fun _ d _ _ _=> d
lemma Run.perm {α inv meet join y s xs zs} (p:List.Perm xs zs)
   (h : @Run α inv meet join y s xs):Run inv meet join y s zs :=
 fun P d q u b=> q p (h P d q u b)
lemma Run.one {α inv meet join y s a r} (neg save:Bool)
   (h : @Run α inv meet join y s ((if neg then inv a else a)::qk save a r)) :
   Run inv meet join y (s+1) (a::r):=fun P d q u b=> u neg save (h P d q u b)
lemma Run.two {α inv meet join y s a b r} (c ka kb:Bool)
   (h : @Run α inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))) :
   Run inv meet join y (s+1) (a::b::r):=fun P d q u v=> v c ka kb (h P d q u v)
lemma Run.fold {α inv meet join y} {P:∀ t ws,@Run α inv meet join y t ws->Prop}
   (done:P 0 [y] Run.done)
   (perm:∀ {s xs zs} (hp:List.Perm xs zs) (h:Run inv meet join y s xs),
     P s xs h->P s zs (Run.perm hp h))
   (one:∀ {s a r} (neg save:Bool)
     (h:Run inv meet join y s ((if neg then inv a else a)::qk save a r)),
     P _ _ h->P _ _ (Run.one neg save h))
   (two:∀ {s a b r} (c ka kb:Bool)
     (h:Run inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))),
     P _ _ h->P _ _ (Run.two c ka kb h))
   {t ws} (h:Run inv meet join y t ws):P t ws h:=by
 have hex:=h (fun s xs=> ∃ h':Run inv meet join y s xs,P s xs h')
   ⟨Run.done,done⟩
   (fun hp ⟨h',ih⟩=> ⟨Run.perm hp h',perm hp h' ih⟩)
   (fun n k ⟨h',ih⟩=> ⟨Run.one n k h',one n k h' ih⟩)
   (fun c a b ⟨h',ih⟩=> ⟨Run.two c a b h',two c a b h' ih⟩)
 exact hex.elim fun _ hp=> hp
lemma wd {α β:Type} (e : α->β) (b:Bool) (x : α) (xs:List α) :
   (qk b x xs).map e=qk b (e x) (xs.map e):=by cases b <;> simp [qk]
lemma wa {α:Type} (b:Bool) (x a : α) (xs:List α) :
   a ∈ qk b x xs ↔ (b=true/\a=x)\/a ∈ xs:=by cases b <;> simp [qk]
lemma q36 {α:Type} (b:Bool) (x : α) (xs:List α) (h:xs.Nodup) (hx:x ∉ xs) :
   (qk b x xs).Nodup:=by
 cases b
 . simpa [qk] using h
 . simpa [qk] using And.intro hx h
lemma Run.map {α β:Type} (e : α->β) {inv : α->α} {meet join : α->α->α}
   {inv' : β->β} {meet' join' : β->β->β}
   (hi:∀ a,e (inv a)=inv' (e a)) (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
   (hj:∀ a b,e (join a b)=join' (e a) (e b))
   {y : α} {s : ℕ} {ws:List α} (h:Run inv meet join y s ws) :
   Run inv' meet' join' (e y) s (ws.map e):=by
 induction h using Run.fold with
 | done=> exact Run.done
 | perm hp _ ih=> exact Run.perm (hp.map e) ih
 | @one s a rest neg save _ ih =>
   have e1:((if neg then inv a else a)::qk save a rest).map e
       = (if neg then inv' (e a) else e a)::qk save (e a) (rest.map e):=by
     cases neg <;> simp [wd,hi]
   rw [e1] at ih
   exact Run.one neg save ih
 | @two s a b rest conj ka kb _ ih =>
   have e1:((if conj then meet a b else join a b)::qk ka a (qk kb b rest)).map e
       = (if conj then meet' (e a) (e b) else join' (e a) (e b))
           :: qk ka (e a) (qk kb (e b) (rest.map e)):=by
     cases conj <;> simp [wd,hm,hj]
   rw [e1] at ih
   exact Run.two conj ka kb ih
def wn (n : ℕ) (gs:List Gate) (o a : ℕ):Prop :=
 ∀ P : ℕ->Prop,P o ->
   (∀ q g,gs[q]?=some g->P (n+q)->∀ u ∈ g.inputs,P u)->P a
lemma q34 (n : ℕ) (gs:List Gate) (o : ℕ):wn n gs o o :=
 fun _ ho _=> ho
lemma q33 {n : ℕ} {gs:List Gate} {o q u : ℕ} {g:Gate}
   (hq:gs[q]?=some g) (hr:wn n gs o (n+q)) (hu:u ∈ g.inputs) :
   wn n gs o u :=
 fun P ho hs=> hs q g hq (hr P ho hs) u hu
lemma q66 {n : ℕ} {gs:List Gate} {o a : ℕ} (h:wn n gs o a) :
   a=o\/∃ q g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q):=by
 apply h (fun x=> x=o\/∃ q g,gs[q]?=some g/\x ∈ g.inputs/\wn n gs o (n+q))
 . exact Vx rfl
 . intro q g hq hP u hu
   refine Vy ⟨q,g,hq,hu,?_⟩
   rcases hP with rfl | ⟨q',g',hq',hin',hr'⟩
   . exact q34 n gs (n+q)
   . exact q33 hq' hr' hin'
def q11 (n : ℕ) (gs:List Gate) (o p a : ℕ):Prop :=
 a=o\/∃ q,p<=q/\∃ g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def liveList (gs:List Gate) (n o p : ℕ):List ℕ :=
 (Yr (n+p)).filter (fun a=> decide (q11 n gs o p a))
lemma qw (gs:List Gate) (n o p a : ℕ) :
   a ∈ liveList gs n o p ↔ a < n+p/\q11 n gs o p a:=by
 simp [liveList]
lemma vy (gs:List Gate) (n o p : ℕ):(liveList gs n o p).Nodup :=
 List.Nodup.filter _ List.nodup_range
abbrev invF {n : ℕ}:BFn n->BFn n:=fun a x=> !a x
abbrev meetF {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x=> a x&&b x
abbrev joinF {n : ℕ}:BFn n->BFn n->BFn n:=fun a b x=> a x||b x
lemma q73 (n : ℕ) (gs:List Gate) (o : ℕ) (hcl:yq n gs)
   (p : ℕ) (g:Gate) (hg:gs[p]?=some g) (hr:wn n gs o (n+p)) (a : ℕ) :
   a ∈ liveList gs n o (p+1) ↔
     a=n+p\/(a ∈ liveList gs n o p/\(a ∈ g.inputs->q11 n gs o (p+1) a)):=by
 rw [qw,qw]
 constructor
 . rintro ⟨hlt,hl⟩
   by_cases ha:a=n+p
   . exact Vx ha
   . refine Vy ⟨⟨by omega,?_⟩,fun _=> hl⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Vx h
     . exact Vy ⟨q,by omega,g',hg',hin,hrq⟩
 . rintro (rfl | ⟨⟨hlt,hl⟩,himp⟩)
   . refine ⟨by omega,?_⟩
     rcases q66 hr with h | ⟨q,g',hg',hin,hrq⟩
     . exact Vx h
     . refine Vy ⟨q,?_,g',hg',hin,hrq⟩
       have:=j2 (hcl q g' hg') _ hin
       omega
   . refine ⟨by omega,?_⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Vx h
     . by_cases hqp:q=p
       . subst hqp
         rw [hg] at hg'
         cases hg'
         exact himp hin
       . exact Vy ⟨q,by omega,g',hg',hin,hrq⟩
def gfn {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)):BFn n :=
 fun x=> A.any (fun a=> x a)||E.any (fun e=> x e.1&&x e.2)
def j9 {α:Type} [BEq α]:List α->List α->List α
 | [],acc=> acc.reverse
 | a::t,acc=> if acc.contains a then j9 t acc else j9 t (a::acc)
def q206 {α:Type} [BEq α] (l:List α):List α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀ (l acc:List α) (x : α),
   x ∈ j9 l acc ↔ x ∈ l\/x ∈ acc
 | [],acc,x=> by simp [j9]
 | a::t,acc,x=> by
   simp only [j9]
   by_cases h:acc.contains a=true
   . simp only [h,↓reduceIte,ww,lMM]
     have ha:a ∈ acc:=by simpa using h
     constructor
     . rintro (ht | hacc)
       . exact Vx (Vy ht)
       . exact Vy hacc
     . rintro ((rfl | ht) | hacc)
       . exact Vy ha
       . exact Vx ht
       . exact Vy hacc
   . simp only [h,bFT,↓reduceIte,ww,lMM]
     tauto
lemma q23 {α:Type} [DecidableEq α] (l:List α) (x : α) :
   x ∈ q206 l ↔ x ∈ l:=by
 simpa [q206] using ww l [] x
def fix0A {n : ℕ} (A:List (Fin n)) (p:Fin n):List (Fin n) :=
 A.filter (·!=p)
def fix0E {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n) :=
 E.filter (fun e=> e.1!=p&&e.2!=p)
def nbrs {n : ℕ} (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n) :=
 E.filterMap (fun e=> if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def fix1A {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n) :=
 q206 (A++nbrs E p)
def fix1E {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):List (Fin n × Fin n) :=
 let A1:=fix1A A E p
 E.filter (fun e=> e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def depCheck {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n):Bool :=
 A.contains p ||
   (E.all (fun e=> e.1!=e.2) &&
     E.any (fun e=> (e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def isoCheck {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k)) (π:Fin n->Fin k):Bool :=
 E.all (fun e=> Eb.any (fun e' => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1))) &&
 Eb.all (fun e' => E.any (fun e=> (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma q176 {n : ℕ} (A:List (Fin n)) (hnd:A.Nodup) :
   ∀ s : ℕ,H n (gfn A []) s->A.length - 1<=s:=by
 intro s h
 have hd:=q117 n (gfn A []) A.toFinset (by
   intro i hi
   have hiA:i ∈ A:=List.mem_toFinset.1 hi
   refine ⟨fun _=> false,?_⟩
   have h0:gfn A [] (fun _=> false)=false:=by simp [gfn]
   have h1:gfn A [] (Ji (fun _=> false) i true)=true:=by
     simp only [gfn,Jr,J5,lAN]
     exact ⟨i,hiA,by simp⟩
   simpa [h0,h1]) s h
 rw [List.toFinset_card_of_nodup hnd] at hd
 omega
lemma q99 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n))
   (h:(!A.isEmpty||!E.isEmpty)=true) :
   ∃ x y:Fin n->Bool,gfn A E x≠gfn A E y:=by
 refine ⟨fun _=> false,fun _=> true,?_⟩
 have h0:gfn A E (fun _=> false)=false:=by simp [gfn]
 have h1:gfn A E (fun _=> true)=true:=by
   cases A with
   | cons a t=> simp [gfn]
   | nil =>
     cases E with
     | nil=> simp at h
     | cons e t=> simp [gfn]
 rw [h0,h1];decide
lemma q154 {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
   (h:depCheck A E p=true) :
   ∃ x:Fin n->Bool,gfn A E (Ji x p (!x p))≠gfn A E x:=by
 simp only [depCheck,bOT,bAT,Jt,decide_eq_true_eq,
   lAL,lAN,bne_iff_ne,beq_iff_eq,bNT,
   decide_eq_false_iff_not] at h
 rcases h with hpA | ⟨hloop,⟨e,heE,⟨rfl,hqA⟩ | ⟨rfl,hqA⟩⟩⟩
 . refine ⟨fun _=> false,?_⟩
   have h0:gfn A E (fun _=> false)=false:=by simp [gfn]
   have h1:gfn A E (Ji (fun _=> false) p true)=true:=by
     simp only [gfn,bOT,lAN]
     exact Vx ⟨p,hpA,by simp⟩
   simpa [h0,h1]
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i=> decide (i=e.2),?_⟩
   have h0:gfn A E (fun i=> decide (i=e.2))=false:=by
     simp only [gfn,J4,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq=> hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Ji (fun i=> decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Vy ⟨e,heE,?_,?_⟩
     . simp [hne]
     . simp [fUN (Ne.symm hne)]
   rw [h0,h1];decide
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i=> decide (i=e.1),?_⟩
   have h0:gfn A E (fun i=> decide (i=e.1))=false:=by
     simp only [gfn,J4,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq=> hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Ji (fun i=> decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Vy ⟨e,heE,?_,?_⟩
     . simp [fUN hne]
     . simp [Ne.symm hne]
   rw [h0,h1];decide
lemma zo {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n) :
   (fun x=> gfn A E (Ji x p false))=gfn (fix0A A p) (fix0E E p):=by
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix0A,fix0E,bOT,lAN,List.mem_filter,
   bAT,bne_iff_ne]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . by_cases hap:a=p
     . subst hap;simp at hxa
     . exact Vx ⟨a,⟨ha,hap⟩,by simpa [fUN hap] using hxa⟩
   . by_cases h1p:e.1=p
     . rw [h1p,fUS] at h1;cases h1
     . by_cases h2p:e.2=p
       . rw [h2p,fUS] at h2;cases h2
       . exact Vy ⟨e,⟨he,h1p,h2p⟩,
           by simpa [fUN h1p] using h1,
           by simpa [fUN h2p] using h2⟩
 . rintro (⟨a,⟨ha,hap⟩,hxa⟩ | ⟨e,⟨he,h1p,h2p⟩,h1,h2⟩)
   . exact Vx ⟨a,ha,by simpa [fUN hap] using hxa⟩
   . exact Vy ⟨e,he,
       by simpa [fUN h1p] using h1,
       by simpa [fUN h2p] using h2⟩
lemma q109 {n : ℕ} (E:List (Fin n × Fin n)) (p q:Fin n) :
   q ∈ nbrs E p ↔ ∃ e ∈ E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only [nbrs,List.mem_filterMap,beq_iff_eq]
 constructor
 . rintro ⟨e,he,h⟩
   split_ifs at h with h1 h2
   . cases h;exact ⟨e,he,Vx ⟨h1,rfl⟩⟩
   . cases h;exact ⟨e,he,Vy ⟨h1,h2,rfl⟩⟩
 . rintro ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2,h3⟩⟩
   . exact ⟨e,he,by rw [if_pos h1,h2]⟩
   . exact ⟨e,he,by rw [if_neg h1,if_pos h2,h3]⟩
lemma kx {n : ℕ} (A:List (Fin n)) (E:List (Fin n × Fin n)) (p:Fin n)
   (hpA : !A.contains p=true) (hloop:E.all (fun e=> e.1!=e.2)=true) :
   (fun x=> gfn A E (Ji x p true))=gfn (fix1A A E p) (fix1E A E p):=by
 have hpnot:p ∉ A:=by simpa [Jt] using hpA
 have hne:∀ e ∈ E,e.1≠e.2:=by simpa [lAL,bne_iff_ne] using hloop
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix1E,bOT,lAN,bAT,List.mem_filter,
   bne_iff_ne,bNT,Jt,decide_eq_false_iff_not]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . have hap:a≠p:=fun h=> hpnot (h ▸ ha)
     refine Vx ⟨a,?_,by simpa [fUN hap] using hxa⟩
     rw [fix1A,q23];exact Yg _ ha
   . by_cases h1p:e.1=p
     . have h2p:e.2≠p:=fun h=> hne e he (h1p.trans h.symm)
       refine Vx ⟨e.2,?_,by simpa [fUN h2p] using h2⟩
       rw [fix1A,q23];exact Yh _ ((q109 E p e.2).2 ⟨e,he,Vx ⟨h1p,rfl⟩⟩)
     . by_cases h2p:e.2=p
       . refine Vx ⟨e.1,?_,by simpa [fUN h1p] using h1⟩
         rw [fix1A,q23];exact Yh _ ((q109 E p e.1).2 ⟨e,he,Vy ⟨h1p,h2p,rfl⟩⟩)
       . have hx1:x e.1=true:=by simpa [fUN h1p] using h1
         have hx2:x e.2=true:=by simpa [fUN h2p] using h2
         by_cases m1:e.1 ∈ fix1A A E p
         . exact Vx ⟨e.1,m1,hx1⟩
         . by_cases m2:e.2 ∈ fix1A A E p
           . exact Vx ⟨e.2,m2,hx2⟩
           . exact Vy ⟨e,⟨he,⟨⟨h1p,h2p⟩,m1⟩,m2⟩,hx1,hx2⟩
 . rintro (⟨a,ha,hxa⟩ | ⟨e,⟨he,⟨⟨h1p,h2p⟩,_⟩,_⟩,hx1,hx2⟩)
   . rw [fix1A,q23,List.mem_append] at ha
     rcases ha with haA | han
     . have hap:a≠p:=fun h=> hpnot (h ▸ haA)
       exact Vx ⟨a,haA,by simpa [fUN hap] using hxa⟩
     . obtain ⟨e,he,⟨h1,rfl⟩ | ⟨h1,h2,rfl⟩⟩:=(q109 E p a).1 han
       . have h2p:e.2≠p:=fun h=> hne e he (h1.trans h.symm)
         exact Vy ⟨e,he,by simp [h1],by simpa [fUN h2p] using hxa⟩
       . exact Vy ⟨e,he,by simpa [fUN h1] using hxa,by simp [h2]⟩
   . exact Vy ⟨e,he,
       by simpa [fUN h1p] using hx1,
       by simpa [fUN h2p] using hx2⟩
lemma q190 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
   (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
   (hdep:depCheck A E p=true)
   (hA:A'=fix0A A p) (hE:E'=fix0E E p)
   (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,H (n+1) (gfn A' E') s->k<=s) :
   ∀ s,H (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x=> gfn A E (Ji x p false))=gfn A' E':=by
   rw [hA,hE];exact zo A E p
 have hnc':∃ x y,gfn A E (Ji x p false)≠gfn A E (Ji y p false):=by
   obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
   exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p false s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q189 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
   (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1) × Fin (n+1))) (k : ℕ)
   (hdep:depCheck A E p=true)
   (hpA : !A.contains p=true) (hloop:E.all (fun e=> e.1!=e.2)=true)
   (hA:A'=fix1A A E p) (hE:E'=fix1E A E p)
   (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,H (n+1) (gfn A' E') s->k<=s) :
   ∀ s,H (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x=> gfn A E (Ji x p true))=gfn A' E':=by
   rw [hA,hE];exact kx A E p hpA hloop
 have hnc':∃ x y,gfn A E (Ji x p true)≠gfn A E (Ji y p true):=by
   obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
   exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p true s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q155 {n : ℕ} (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1)))
   (p:Fin (n+1))
   (A0:List (Fin (n+1))) (E0:List (Fin (n+1) × Fin (n+1)))
   (A1:List (Fin (n+1))) (E1:List (Fin (n+1) × Fin (n+1))) (k : ℕ)
   (hdep:depCheck A E p=true)
   (hpA : !A.contains p=true) (hloop:E.all (fun e=> e.1!=e.2)=true)
   (hA0:A0=fix0A A p) (hE0:E0=fix0E E p)
   (hA1:A1=fix1A A E p) (hE1:E1=fix1E A E p)
   (hnc0:(!A0.isEmpty||!E0.isEmpty)=true)
   (hnc1:(!A1.isEmpty||!E1.isEmpty)=true)
   (ih0:∀ s,H (n+1) (gfn A0 E0) s->k<=s)
   (ih1:∀ s,H (n+1) (gfn A1 E1) s->k<=s) :
   ∀ s,H (n+1) (gfn A E) s->k+2<=s:=by
 intro s h
 have hres0:(fun x=> gfn A E (Ji x p false))=gfn A0 E0:=by
   rw [hA0,hE0];exact zo A E p
 have hres1:(fun x=> gfn A E (Ji x p true))=gfn A1 E1:=by
   rw [hA1,hE1];exact kx A E p hpA hloop
 have hnc:∀ b:Bool,∃ x y,gfn A E (Ji x p b)≠gfn A E (Ji y p b):=by
   intro b
   cases b with
   | false =>
     obtain ⟨x,y,hxy⟩:=q99 A0 E0 hnc0
     exact ⟨x,y,by simpa [congrFun hres0] using hxy⟩
   | true =>
     obtain ⟨x,y,hxy⟩:=q99 A1 E1 hnc1
     exact ⟨x,y,by simpa [congrFun hres1] using hxy⟩
 obtain ⟨b,s',hs',h'⟩:=q141 n (gfn A E) p s (q154 A E p hdep) hnc h
 cases b with
 | false=> rw [hres0] at h';have:=ih0 s' h';omega
 | true=> rw [hres1] at h';have:=ih1 s' h';omega
lemma q204 {n k : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
   (π:Fin n->Fin k) (hiso:isoCheck E Eb π=true) :
   (fun y:Fin k->Bool=> gfn [] E (y ∘ π))=gfn [] Eb:=by
 simp only [isoCheck,bAT,lAL,lAN,
   bOT,beq_iff_eq] at hiso
 obtain ⟨h1,h2⟩:=hiso
 funext y
 apply Bool.eq_iff_iff.2
 simp only [gfn,Jr,Bool.false_or,lAN,bAT,Function.comp_apply]
 constructor
 . rintro ⟨e,he,hy1,hy2⟩
   obtain ⟨e',he',⟨a,b⟩ | ⟨a,b⟩⟩:=h1 e he
   . exact ⟨e',he',a ▸ hy1,b ▸ hy2⟩
   . exact ⟨e',he',b ▸ hy2,a ▸ hy1⟩
 . rintro ⟨e',he',hy1,hy2⟩
   obtain ⟨e,he,⟨a,b⟩ | ⟨a,b⟩⟩:=h2 e' he'
   . exact ⟨e,he,a.symm ▸ hy1,b.symm ▸ hy2⟩
   . exact ⟨e,he,a.symm ▸ hy2,b.symm ▸ hy1⟩
lemma q191 {n k val : ℕ} (E:List (Fin n × Fin n)) (Eb:List (Fin k × Fin k))
   (π:Fin n->Fin k) (hiso:isoCheck E Eb π=true)
   (hb:∀ s : ℕ,H k (gfn [] Eb) s->val<=s) :
   ∀ s : ℕ,H n (gfn [] E) s->val<=s:=by
 intro s h
 have h':=yn π (gfn [] E) s h
 rw [q204 E Eb π hiso] at h'
 exact hb s h'
lemma q202 {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
   xs.length<=s+1:=by
 induction h using Run.fold with
 | done=> simp
 | perm hp _ ih=> rwa [← hp.length_eq]
 | one neg save h ih=> cases save <;> simp_all [qk] <;> omega
 | two conj ka kb h ih=> cases ka <;> cases kb <;> simp_all [qk] <;> omega
lemma q101 {m : ℕ} {g:Gate} (h:q161 m g):NOk g:=by
 rcases h with ⟨hop,j,_,hin⟩ | ⟨hop,j,k,_,_,hin⟩
 . exact ⟨⟨by simp [hop],by simp [hin]⟩,fun _=> by simp [hin]⟩
 . refine ⟨⟨?_,by simp [hin]⟩,fun hnot=> ?_⟩
   . rcases hop with h1 | h1 <;> simp [h1]
   . rcases hop with h1 | h1 <;> rw [h1] at hnot <;> cases hnot
lemma ja {n : ℕ} {gs:List Gate} (h:yq n gs):∀ g ∈ gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp,rfl⟩:=Y6 hg
 exact q101 (h p gs[p] (Y3 hp))
lemma q157 {n : ℕ} {gs:List Gate} (h:yq n gs) (p : ℕ):yq n (gs.take p):=by
 intro q g hq
 have hlt:q < (gs.take p).length:=(List.getElem?_eq_some_iff.1 hq).1
 have hqp:q < p:=by simp at hlt;omega
 rw [List.getElem?_take_of_lt hqp] at hq
 exact h q g hq
def InvR (R : ℕ->Prop) (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length /\
 (∀ i : ℕ,qn (n+acc.2.length) (acc.1.getD i (Vz false))) /\
 (∀ i : ℕ,R i->ze (q3 acc.2 y) (acc.1.getD i (Vz false))=w.getD i false)
lemma q175 (R : ℕ->Prop) (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) ->
     (∀ q g,gs[q]?=some g->R (acc.1.length+q)->∀ a ∈ g.inputs,R a) ->
     InvR R n y w acc ->
     InvR R n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil=> intro w acc _ _ h;exact h
 | cons g gs ih =>
   intro w acc hok hR h
   apply ih (w++[g.op.eval (g.inputs.map fun i=> w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (Yi _ hg'))
   . intro q g' hq hRq a ha
     have hlen:(qa n acc g).1.length=acc.1.length+1:=by simp [qa]
     rw [hlen] at hRq
     exact hR (q+1) g' (by simpa using hq) (by simpa [nAA,nAC 1 q] using hRq) a ha
   . obtain ⟨hl,hv,he⟩:=h
     set w':=q3 acc.2 y with hw'
     have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
     set ins:=g.inputs.map fun i=> acc.1.getD i (Vz false) with hins
     have hgok:=hok g Yj
     have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         rw [lw'];exact hv a)
     rw [lw'] at hs
     set r:=qg g.op (n+acc.2.length) ins with hr
     have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
       rw [zd]
     obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
     refine ⟨by simp [qa,hl],?_,?_⟩
     . intro i
       show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Vz false))
       rw [lLA,← nAA]
       by_cases hil:i=acc.1.length
       . subst hil;rw [z0];exact hs.1
       . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
     . intro i hi
       show ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Vz false))=_
       rw [hnew]
       by_cases hil:i=acc.1.length
       . subst hil
         rw [z0,hl,z0,hs.2]
         congr 1
         rw [hins,lMMp]
         apply Yd
         intro a ha
         exact he a (hR 0 g rfl (by simpa using hi) a ha)
       . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
         rw [ht,jg _ _ _ (by rw [lw'];exact hv i)]
         exact he i hi
lemma y7 (n : ℕ) (f:BFn n) (pre post:List Gate) (g:Gate) (o : ℕ)
   (hcl:yq n (pre++g::post)) (ho:o < n+(pre++g::post).length)
   (hev:∀ x,val (pre++g::post) n o x=f x)
   (hnc:∃ y y':Fin n->Bool,f y≠f y')
   (st:Stat) (hstV:qn (n+pre.length) st)
   (hcond:(∀ x,ze (q3 pre (Yo x)) st=val (pre++g::post) n (n+pre.length) x) \/
            ¬ wn n (pre++g::post) o (n+pre.length)) :
   ∃ gs' o',yq n gs'/\gs'.length<=pre.length+post.length /\
     o' < n+gs'.length/\∀ x,val gs' n o' x=f x:=by
 set gs:=pre++g::post with hgs
 set p:=pre.length with hp
 set acc0:List Stat × List Gate:=(vi (n+p)++[st],pre) with hacc0
 set acc:=elim n post acc0 with hacc
 have hok_post:∀ g' ∈ post,Ok g':=fun g' hg' =>
   (ja hcl g' (Yh _ (Yi _ hg'))).1
 have hcl_pre:yq n pre:=by
   have:pre=gs.take p:=by simp [hgs,hp]
   rw [this];exact q157 hcl p
 have hv0:∀ i,qn (n+acc0.2.length) (acc0.1.getD i (Vz false)):=by
   intro i
   simp only [hacc0,hp]
   by_cases hip:i=n+pre.length
   . subst hip;rw [z2 _ _ _ _ (by simp [vi])];exact hstV
   . rw [q8 _ _ _ _ (by simp [vi];omega)]
     by_cases hlt:i < n+pre.length
     . simp [vi,hlt,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
 have hcl':yq n acc.2:=q100 n post acc0 hok_post hv0 hcl_pre
 have hlen':acc.2.length<=pre.length+post.length:=by
   simpa [hacc,hacc0] using q29 n post acc0
 have hinv_all:∀ x:Fin n->Bool,
     qn (n+acc.2.length) (acc.1.getD o (Vz false)) /\
     ze (q3 acc.2 (Yo x)) (acc.1.getD o (Vz false))=f x:=by
   intro x
   have hsplit:q3 gs (Yo x)=q3 post (q3 (pre++[g]) (Yo x)):=by
     have:gs=(pre++[g])++post:=by simp [hgs]
     rw [this,zd]
   have hl1:(q3 (pre++[g]) (Yo x)).length=n+p+1:=by
     rw [qu];simp [hp];omega
   have hval_lt:∀ i < n+p,(q3 (pre++[g]) (Yo x)).getD i false =
       (q3 pre (Yo x)).getD i false:=by
     intro i hi
     rw [zd,ve _ _ _ (by rw [qu];simp;omega)]
   rcases hcond with hval_eq | hdead
   . have hinv0:Inv n (Yo x) (q3 (pre++[g]) (Yo x)) acc0:=by
       refine ⟨by simp [hacc0,vi,hl1],?_⟩
       intro i
       refine ⟨hv0 i,?_⟩
       simp only [hacc0]
       by_cases hip:i=n+p
       . subst hip
         rw [z2 _ _ _ _ (by simp [vi])]
         have h1:=hval_eq x
         unfold val at h1
         rw [hsplit,ve _ _ _ (by omega)] at h1
         exact h1
       . rw [q8 _ _ _ _ (by simp [vi];omega)]
         by_cases hlt:i < n+p
         . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
             Option.getD_some,ze]
           exact (hval_lt i hlt).symm
         . rw [lGD _ _ (by simp [vi];omega),
               lGD _ _ (by omega)];rfl
     have hres:=j7 n (Yo x) (by simp) post _ acc0 hok_post hinv0
     rw [← hsplit] at hres
     have h1:=hres.2 o
     exact ⟨h1.1,h1.2.trans (hev x)⟩
   . have hinv0:InvR (wn n gs o) n (Yo x) (q3 (pre++[g]) (Yo x)) acc0:=by
       refine ⟨by simp [hacc0,vi,hl1],hv0,?_⟩
       intro i hi
       simp only [hacc0]
       have hne:i≠n+p:=fun e=> hdead (e ▸ hi)
       rw [q8 _ _ _ _ (by simp [vi];omega)]
       by_cases hlt:i < n+p
       . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
           Option.getD_some,ze]
         exact (hval_lt i hlt).symm
       . rw [lGD _ _ (by simp [vi];omega),
             lGD _ _ (by omega)];rfl
     have hR:∀ q g',post[q]?=some g'->wn n gs o (acc0.1.length+q)->∀ a ∈ g'.inputs,wn n gs o a:=by
       intro q g' hq hRq a ha
       have hidx:gs[p+1+q]?=some g':=by
         have:gs=(pre++[g])++post:=by simp [hgs]
         rw [this,Y1 (by simp [hp])]
         simpa [hp,Nat.add_sub_cancel_left] using hq
       have hlen0:acc0.1.length=n+p+1:=by simp [hacc0,vi]
       rw [hlen0] at hRq
       exact q33 hidx (by simpa [nAA] using hRq) ha
     have hres:=q175 (wn n gs o) n (Yo x) (by simp) post _ acc0 hok_post hR hinv0
     rw [← hsplit] at hres
     exact ⟨hres.2.1 o,(hres.2.2 o (q34 n gs o)).trans (hev x)⟩
 cases hst:acc.1.getD o (Vz false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   have e1:=(hinv_all y).2
   have e2:=(hinv_all y').2
   rw [hst] at e1 e2
   exact e1.symm.trans e2
 | inr j =>
   obtain ⟨y,_,_⟩:=hnc
   have hj:=(hinv_all y).1
   rw [hst] at hj
   refine ⟨acc.2,j,hcl',hlen',hj,?_⟩
   intro x
   have e:=(hinv_all x).2
   rw [hst] at e
   exact e
structure MinClean (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ):Prop where
 hcl:yq n gs
 ho:o < n+gs.length
 hev:∀ x,val gs n o x=f x
 hreach:∀ p < gs.length,wn n gs o (n+p)
 hncG:∀ p < gs.length,∀ c:Bool,val gs n (n+p)≠fun _=> c
 hndup:∀ p < gs.length,∀ u < n+p,val gs n (n+p)≠val gs n u
open Classical in
lemma q56 (n : ℕ) (f:BFn n) (s : ℕ)
   (hnc:∃ y y':Fin n->Bool,f y≠f y') (h:H n f s) :
   ∃ gs o,MinClean n f gs o/\gs.length<=s:=by
 have hex:∃ k,∃ gs o,yq n gs/\gs.length=k/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
   obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=q48 n f s hnc h
   exact ⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find hex with hk
 obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=Nat.find_spec hex
 have hle:k<=s:=by
   obtain ⟨gs0,o0,hcl0,hlen0,ho0,hev0⟩:=q48 n f s hnc h
   exact le_trans (V8 hex ⟨gs0,o0,hcl0,rfl,ho0,hev0⟩) hlen0
 have hmin:∀ gs' o',yq n gs'->o' < n+gs'.length->(∀ x,val gs' n o' x=f x)->gs.length<=gs'.length:=by
   intro gs' o' hcl' ho' hev'
   rw [hlen]
   exact V8 hex ⟨gs',o',hcl',rfl,ho',hev'⟩
 refine ⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 . intro p hp
   by_contra hnr
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],Y3 hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
     y7 n f pre post g0 o hcl ho hev hnc (Vz false) trivial (Vy hnr)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp c heqc
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],Y3 hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
     y7 n f pre post g0 o hcl ho hev hnc (Vz c) trivial
       (Vx fun x=> by rw [heqc];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp u hu hequ
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],Y3 hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩ :=
     y7 n f pre post g0 o hcl ho hev hnc (Z0 u) hu
       (Vx fun x=> by
         rw [hequ];unfold val
         rw [zd,ve _ _ _ (by rw [qu];simp;omega)];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
def wf (n : ℕ) (v:Fin n):List Stat :=
 Yo fun i:Fin n=> if i=v then Vz false else Z0 (i : ℕ)
lemma q139 (n : ℕ) (v:Fin n) (x:Fin n->Bool) :
   Inv n (Yo x) (Yo (Ji x v false)) (wf n v,[]):=by
 refine ⟨by simp [wf],?_⟩
 intro i
 by_cases hlt:i < n
 . by_cases hiv:(⟨i,hlt⟩:Fin n)=v
   . subst hiv;simp [wf,hlt,qn,ze]
   . simp [wf,hlt,hiv,qn,ze,q3,fUN hiv]
 . rw [lGD _ _ (by simp [wf];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma wz (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (v:Fin n) (B : ℕ)
   (hcl:yq n gs) (hev:∀ x,val gs n o x=f x)
   (hnc0:∃ x y:Fin n->Bool,f (Ji x v false)≠f (Ji y v false))
   (hlb:∀ s',H n (fun x=> f (Ji x v false)) s'->B<=s') :
   (∀ c,(elim n gs (wf n v,[])).1.getD o (Vz false)≠Vz c) /\
   B<=(elim n gs (wf n v,[])).2.length:=by
 set acc:=elim n gs (wf n v,[]) with hacc
 have hinv:∀ x,Inv n (Yo x) (q3 gs (Yo (Ji x v false))) acc :=
   fun x=> j7 n _ (by simp) gs _ _ (fun g hg=> (ja hcl g hg).1) (q139 n v x)
 have hval:∀ x,ze (q3 acc.2 (Yo x)) (acc.1.getD o (Vz false))
     = f (Ji x v false):=fun x=> ((hinv x).2 o).2.trans (hev _)
 have hno:∀ c,acc.1.getD o (Vz false)≠Vz c:=by
   intro c hc
   obtain ⟨x,y,hne⟩:=hnc0
   apply hne
   rw [← hval x,← hval y,hc];rfl
 refine ⟨hno,?_⟩
 cases hst:acc.1.getD o (Vz false) with
 | inl c=> exact absurd hst (hno c)
 | inr j =>
   apply hlb acc.2.length
   refine ⟨⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro x;have:=hval x;rw [hst] at this;exact this
lemma k3 (n u w : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->u < acc.1.length->w < acc.1.length ->
   (∃ cu,acc.1.getD u (Vz false)=Vz cu) ->
   (∃ cw,acc.1.getD w (Vz false)=Vz cw) ->
   (∃ g₁ ∈ gs,u ∈ g₁.inputs) ->
   (∃ g₂ ∈ gs,w ∈ g₂.inputs) ->
   (∀ g ∈ gs,¬ (u ∈ g.inputs/\w ∈ g.inputs)) ->
   (elim n gs acc).2.length+2<=acc.2.length+gs.length:=by
 induction gs with
 | nil=> intro acc _ _ _ _ _ h1 _ _;obtain ⟨g,hg,_⟩:=h1;simp at hg
 | cons g gs ih =>
   intro acc hok hu hw hcu hcw hg1 hg2 hdisj
   rw [k4,lLC]
   have hgn:NOk g:=hok g Yj
   have hgsn:∀ g' ∈ gs,NOk g':=fun g' hg' => hok g' (Yi _ hg')
   by_cases hug:u ∈ g.inputs
   . have hwg:w ∉ g.inputs:=fun h=> hdisj g Yj ⟨hug,h⟩
     obtain ⟨cu,hcu⟩:=hcu
     have h0:=vs n acc g hgn u hug cu hcu
     have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
       obtain ⟨g',hg',hw'⟩:=hg2
       rcases List.mem_cons.1 hg' with rfl | hmem
       . exact absurd hw' hwg
       . exact ⟨g',hmem,hw'⟩
     have h1:=zt n w gs (qa n acc g) hgsn (by simp [qa];omega)
       (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
       hg2'
     omega
   . by_cases hwg:w ∈ g.inputs
     . obtain ⟨cw,hcw⟩:=hcw
       have h0:=vs n acc g hgn w hwg cw hcw
       have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hu' hug
         . exact ⟨g',hmem,hu'⟩
       have h1:=zt n u gs (qa n acc g) hgsn (by simp [qa];omega)
         (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
         hg1'
       omega
     . have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hu' hug
         . exact ⟨g',hmem,hu'⟩
       have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
         obtain ⟨g',hg',hw'⟩:=hg2
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hw' hwg
         . exact ⟨g',hmem,hw'⟩
       have h1:=ih (qa n acc g) hgsn (by simp [qa];omega) (by simp [qa];omega)
         (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
         (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
         hg1' hg2' (fun g' hg' => hdisj g' (Yi _ hg'))
       have h2:(qa n acc g).2.length<=acc.2.length+1:=by
         simp only [qa,lLA]
         have:=y2 (qg g.op (n+acc.2.length)
           (g.inputs.map fun i=> acc.1.getD i (Vz false))).1
         omega
       omega
inductive TagRun {α:Type} (inv : α->α) (meet join : α->α->α) (zero one goal : α) :
   ℕ->List (α × ℕ)->Prop where
 | done (tg : ℕ):TagRun inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs ->
     TagRun inv meet join zero one goal s xs ->
     TagRun inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Bool) :
     ta≠1->ta≠2->(ta=3->save=false) ->
     inv a≠zero->inv a≠one->inv a≠a->(∀ x ∈ r,x.1≠inv a) ->
     TagRun inv meet join zero one goal s
       ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
     TagRun inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Bool) :
     ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
     join a b≠zero->join a b≠one ->
     join a b≠a->join a b≠b->(∀ x ∈ r,x.1≠join a b) ->
     TagRun inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
     TagRun inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Bool) :
     ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
     meet a b≠zero->meet a b≠one ->
     meet a b≠a->meet a b≠b->(∀ x ∈ r,x.1≠meet a b) ->
     TagRun inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
     TagRun inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma TagRun.toRun {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
   {s : ℕ} {ws:List (α × ℕ)} (h:TagRun inv meet join zero one goal s ws) :
   Run inv meet join goal s (ws.map Prod.fst):=by
 induction h with
 | done _=> exact Run.done
 | perm hp _ ih=> exact Run.perm (hp.map Prod.fst) ih
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
   have e:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map Prod.fst)
       = (if true then inv a else a)::qk save a (r.map Prod.fst):=by
     cases save <;> simp [qk]
   rw [e] at ih
   exact Run.one true save ih
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   have e:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map Prod.fst)
       = (if false then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
     cases ka <;> cases kb <;> simp [qk]
   rw [e] at ih
   exact Run.two false ka kb ih
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   have e:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map Prod.fst)
       = (if true then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
     cases ka <;> cases kb <;> simp [qk]
   rw [e] at ih
   exact Run.two true ka kb ih
lemma TagRun.len_le {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
   {s : ℕ} {ws:List (α × ℕ)} (h:TagRun inv meet join zero one goal s ws) :
   ws.length<=s+1:=by
 have:=q202 h.toRun
 simpa using this
lemma TagRun.map {α β:Type} (e : α->β) (hinj:Jg e)
   {inv : α->α} {meet join : α->α->α} {zero one goal : α}
   {inv' : β->β} {meet' join' : β->β->β} {zero' one' goal' : β}
   (h0:e zero=zero') (h1:e one=one') (hg:e goal=goal')
   (hi:∀ a,e (inv a)=inv' (e a))
   (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
   (hj:∀ a b,e (join a b)=join' (e a) (e b))
   {s : ℕ} {ws:List (α × ℕ)} (h:TagRun inv meet join zero one goal s ws) :
   TagRun inv' meet' join' zero' one' goal' s (ws.map fun p=> (e p.1,p.2)):=by
 induction h with
 | done tg=> rw [← hg];exact TagRun.done tg
 | perm hp _ ih=> exact TagRun.perm (hp.map _) ih
 | @uNot s a ta r save h1t h2t h3t hnz hno hna hnr _ ih =>
   have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p=> (e p.1,p.2))
       = (inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p=> (e p.1,p.2)):=by
     cases save <;> simp [qk,hi]
   rw [e1] at ih
   refine TagRun.uNot save h1t h2t h3t ?_ ?_ ?_ ?_ ih
   . rw [← hi,← h0];exact fun h=> hnz (hinj h)
   . rw [← hi,← h1];exact fun h=> hno (hinj h)
   . rw [← hi];exact fun h=> hna (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hi];exact fun h=> hnr y hy (hinj h)
 | @bOr s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
   have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p=> (e p.1,p.2))
       = (join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p=> (e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hj]
   rw [e1] at ih
   refine TagRun.bOr ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hj,← h0];exact fun h=> hnz (hinj h)
   . rw [← hj,← h1];exact fun h=> hno (hinj h)
   . rw [← hj];exact fun h=> hna (hinj h)
   . rw [← hj];exact fun h=> hnb (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hj];exact fun h=> hnr y hy (hinj h)
 | @bAnd s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
   have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p=> (e p.1,p.2))
       = (meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p=> (e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hm]
   rw [e1] at ih
   refine TagRun.bAnd ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hm,← h0];exact fun h=> hnz (hinj h)
   . rw [← hm,← h1];exact fun h=> hno (hinj h)
   . rw [← hm];exact fun h=> hna (hinj h)
   . rw [← hm];exact fun h=> hnb (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hm];exact fun h=> hnr y hy (hinj h)
def v3 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ):List Stat × List Gate :=
 elim n (gs.take p) (wf n v,[])
lemma vb (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (hp:p<=gs.length) :
   (v3 n gs v p).1.length=n+p:=by
 unfold v3
 rw [q50]
 simp [wf,Yc,Vc hp]
lemma q30 (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) (g:Gate) (hg:gs[p]?=some g) :
   v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 rw [Yv hlt,hge,jz,k4]
 rfl
lemma zj (n : ℕ) (gs:List Gate) (v:Fin n) (p : ℕ) :
   elim n (gs.drop p) (v3 n gs v p)=elim n gs (wf n v,[]):=by
 unfold v3
 rw [← jz,Yt]
def yf (n : ℕ) (gs:List Gate) (f:BFn n) (p a tg : ℕ):Prop :=
 match tg with
 | 0=> True
 | 1=> ∃ v:Fin n,
     (∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
     (v3 n gs v p).1.getD a (Vz false)=Vz false /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2=> ∃ v:Fin n,
     (∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
     (v3 n gs v p).1.getD a (Vz false)=Vz true /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3=> ∃ v:Fin n,
     (∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
     (v3 n gs v p).1.getD a (Vz false)=Vz false /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+2
 | _=> False
lemma q12 {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ}
   (h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3=> omega
 | _+4=> exact False.elim h
lemma vv {n : ℕ} {gs:List Gate} {f:BFn n} {p a tg : ℕ} {g:Gate}
   (hg:gs[p]?=some g) (ha:a < n+p) (h:yf n gs f p a tg) :
   yf n gs f (p+1) a tg:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 have hdrop:gs.drop p=g::gs.drop (p+1):=by rw [Ju hlt,hge]
 have step_aux:∀ v c B,
     (v3 n gs v p).1.getD a (Vz false)=Vz c ->
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
     (v3 n gs v (p+1)).1.getD a (Vz false)=Vz c /\
     (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length <=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
   intro v c B hget hbd
   have hsucc:=q30 n gs v p g hg
   have hfl:=vb n gs v p (by omega)
   constructor
   . rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
   . have heq:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
       rw [zj,zj]
     have hlen2:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
       rw [hsucc];simp only [qa,lLA]
       have:=y2 (qg g.op (n+(v3 n gs v p).2.length)
         (g.inputs.map fun i=> (v3 n gs v p).1.getD i (Vz false))).1
       omega
     have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
     rw [heq];omega
 match tg with
 | 0=> trivial
 | 1=> obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 1 hget hbd⟩
 | 2=> obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v true 1 hget hbd⟩
 | 3=> obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 2 hget hbd⟩
 | _+4=> exact False.elim h
lemma zr {n : ℕ} {gs:List Gate} {o p u : ℕ} {f:BFn n} {v:Fin n} {c:Bool}
   (hm:MinClean n f gs o) (hp:p<=gs.length)
   (hlive:u ∈ liveList gs n o p)
   (hnc:∃ x y,f (Ji x v false)≠f (Ji y v false))
   (hconst:(v3 n gs v p).1.getD u (Vz false)=Vz c) :
   ∃ g' ∈ gs.drop p,u ∈ g'.inputs:=by
 have ⟨hlt,hl⟩:=(qw gs n o p u).1 hlive
 rcases hl with rfl | ⟨q,hq,g',hg',hin,_⟩
 . exfalso
   have hfl:=vb n gs v p hp
   have heq:(elim n gs (wf n v,[])).1.getD u (Vz false)=Vz c:=by
     rw [← zj n gs v p,wy n u _ _ _ (by omega)];exact hconst
   have hinv:∀ x,Inv n (Yo x) (q3 gs (Yo (Ji x v false))) (elim n gs (wf n v,[])) :=
     fun x=> j7 n _ (by simp) gs _ _ (fun g hg=> (ja hm.hcl g hg).1) (q139 n v x)
   obtain ⟨x,y,hne⟩:=hnc
   apply hne
   have e1:=((hinv x).2 u).2.trans (hm.hev _)
   have e2:=((hinv y).2 u).2.trans (hm.hev _)
   rw [heq] at e1 e2
   exact e1.symm.trans e2
 . have hqlt:q < gs.length:=(List.getElem?_eq_some_iff.1 hg').1
   have hqeq:gs[q]=g':=(List.getElem?_eq_some_iff.1 hg').2
   refine ⟨g',?_,hin⟩
   have:g'=(gs.drop p)[q - p]'(by simp;omega):=by
     rw [Y5];simp [show p+(q - p)=q by omega,hqeq]
   rw [this]
   exact List.getElem_mem _
lemma q21 {n : ℕ} {gs:List Gate} {o p j : ℕ} {f:BFn n}
   (hm:MinClean n f gs o) (hp:p < gs.length)
   (hval:∀ x,val gs n (n+p) x=!(val gs n j x)) :
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=Y6 hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=Y5
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=Y3 hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by
   intro e;have h0:=hval (fun _=> false);rw [e] at h0
   cases hv:val gs n (n+p) (fun _=> false) <;> rw [hv] at h0 <;> cases h0
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;exact hne (hj.trans hnp.symm)
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hncG q hrlt false
     funext x;rw [hvg x,hop,hin];simp only [lMC,Yf,Jn]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hncG q hrlt true
     funext x;rw [hvg x,hop,hin];simp only [lMC,Yf,Jn]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
lemma q22 {n : ℕ} {gs:List Gate} {o p j k : ℕ} {f:BFn n}
   (hm:MinClean n f gs o) (hp:p < gs.length) (hjlt:j < n+p)
   (hval:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x)) :
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=Y6 hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=Y5
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=Y3 hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by omega
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;omega
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hndup q hrlt (n+p) (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,Yf,Jn]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hndup q hrlt j (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,Yf,Jn]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
lemma q193 {n : ℕ} {gs:List Gate} (hcl:yq n gs) (p : ℕ) :
   ∀ g ∈ gs.drop p,NOk g:=fun g hg=> ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma q123 (n : ℕ) (f:BFn n) (gs:List Gate) (o : ℕ) (hm:MinClean n f gs o) :
   ∀ d p,p+d=gs.length ->
     ∀ tg : ℕ->ℕ,(∀ a ∈ liveList gs n o p,yf n gs f p a (tg a)) ->
       TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f d
         ((liveList gs n o p).map fun a=> (val gs n a,tg a)):=by
 intro d
 induction d with
 | zero =>
   intro p hp tg _
   have hperm : [o].Perm (liveList gs n o p):=by
     refine (Yq (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
     intro a
     rw [qw,Ym]
     constructor
     . rintro rfl;exact ⟨by have:=hm.ho;omega,Vx rfl⟩
     . rintro ⟨_,h | ⟨q,hq,g',hg',_,_⟩⟩
       . exact h
       . have:=(List.getElem?_eq_some_iff.1 hg').1;omega
   have hf:val gs n o=f:=funext hm.hev
   have h1:([(f,tg o)]).Perm ((liveList gs n o p).map fun a=> (val gs n a,tg a)):=by
     rw [← hf];exact hperm.map (fun a=> (val gs n a,tg a))
   exact TagRun.perm h1 (TagRun.done (tg o))
 | succ d ih =>
   intro p hp tg hok
   have hplt:p < gs.length:=by omega
   obtain ⟨g,hg⟩:∃ g,gs[p]?=some g:=⟨gs[p],Y3 hplt⟩
   have hr:wn n gs o (n+p):=hm.hreach p hplt
   have hstep:=q73 n gs o hm.hcl p g hg hr
   have hin:∀ a ∈ g.inputs,a ∈ liveList gs n o p:=fun a ha =>
     (qw _ _ _ _ _).2 ⟨j2 (hm.hcl p g hg) a ha,Vy ⟨p,le_rfl,g,hg,ha,hr⟩⟩
   have hnew:∀ a ∈ liveList gs n o p,a≠n+p:=fun a ha =>
     Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
   have hvg:=q103 n gs p g hg (j2 (hm.hcl p g hg))
   have hnd0:=vy gs n o p
   have hdrop:gs.drop p=g::gs.drop (p+1):=by
     rw [Ju hplt];have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2;rw [hge]
   have hgn:NOk g:=q101 (hm.hcl p g hg)
   have hdrop_nok:=q193 hm.hcl (p+1)
   have hnz:val gs n (n+p)≠fun _=> false:=hm.hncG p hplt false
   have hno:val gs n (n+p)≠fun _=> true:=hm.hncG p hplt true
   have hnd:∀ a ∈ liveList gs n o p,val gs n a≠val gs n (n+p):=fun a ha e =>
     hm.hndup p hplt a ((qw _ _ _ _ _).1 ha).1 e.symm
   rcases hm.hcl p g hg with ⟨hop,j,hj,hinp⟩ | ⟨hop,j,k,hj,hk,hinp⟩
   ·
     have hjm:j ∈ liveList gs n o p:=hin j (by simp [hinp])
     have hval:val gs n (n+p)=invF (val gs n j):=by
       funext x;rw [hvg x,hop,hinp];simp [Jn]
     have hsave_not:∀ v c B,
         (∃ x y,f (Ji x v false)≠f (Ji y v false)) ->
         (v3 n gs v p).1.getD j (Vz false)=Vz c ->
         (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
         2<=B /\
         (v3 n gs v (p+1)).1.getD (n+p) (Vz false)=Vz (!c) /\
         (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
         (q11 n gs o (p+1) j->3<=B):=by
       intro v c B hncv hget hbd
       have hsucc:=q30 n gs v p g hg
       have hfl:=vb n gs v p (by omega)
       have hfl1:=vb n gs v (p+1) (by omega)
       have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
         rw [hsucc];exact vs n _ g hgn j (by simp [hinp]) c hget
       have hout_c:(v3 n gs v (p+1)).1.getD (n+p) (Vz false)=Vz (!c):=by
         rw [hsucc];simp only [qa]
         rw [z2 _ _ _ _ hfl,hop,hinp]
         simp only [lMC,Yf,hget,qg,wr]
       have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
         rw [zj,zj]
       have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
       have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
         rw [heq_e,h0];omega
       have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Vx rfl)
       have hread_np:=zr hm (by omega) hnp_live hncv hout_c
       have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
         (by omega) ⟨!c,hout_c⟩ hread_np
       refine ⟨by omega,hout_c,hbd1,?_⟩
       intro hjlive
       have hj_live1:j ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hjlive⟩
       have hj_c1:(v3 n gs v (p+1)).1.getD j (Vz false)=Vz c:=by
         rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
       have hread_j:=zr hm (by omega) hj_live1 hncv hj_c1
       have hdisj:=q21 hm hplt (fun x=> congrFun hval x)
       have hkill2:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
         hdrop_nok (by omega) (by omega) ⟨c,hj_c1⟩ ⟨!c,hout_c⟩ hread_j hread_np hdisj
       omega
     have ht1:tg j≠1:=by
       intro h1;have hw:=hok j hjm;rw [h1] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v false 1 hncv hget hbd).1;omega
     have ht2:tg j≠2:=by
       intro h2;have hw:=hok j hjm;rw [h2] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v true 1 hncv hget hbd).1;omega
     have ht3:tg j=3->decide (q11 n gs o (p+1) j)=false:=by
       intro h3;simp only [decide_eq_false_iff_not];intro hjlive
       have hw:=hok j hjm;rw [h3] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v false 2 hncv hget hbd).2.2.2 hjlive;omega
     set tg' : ℕ->ℕ:=fun a =>
       if a=n+p then (if tg j=3 then 2 else 0)
       else if a=j then 0
       else tg a
     have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
       intro a ha
       simp only [tg']
       by_cases hanp:a=n+p
       . subst hanp;simp only [↓reduceIte]
         by_cases h3:tg j=3
         . simp only [h3,↓reduceIte]
           have hw:=hok j hjm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           obtain ⟨_,hout_c,hbd1,_⟩:=hsave_not v false 2 hncv hget hbd
           exact ⟨v,hncv,hout_c,by omega⟩
         . simp only [h3,↓reduceIte];trivial
       . simp only [hanp,↓reduceIte]
         by_cases haj:a=j
         . simp only [haj,↓reduceIte];trivial
         . simp only [haj,↓reduceIte]
           have ha0:a ∈ liveList gs n o p:=by
             rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
             . exact absurd rfl hanp
             . exact h1
           exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
     have IH:=ih (p+1) (by omega) tg' hok'
     have hp1:(liveList gs n o p).Perm (j::(liveList gs n o p).erase j):=Yp hjm
     have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
     have hp2:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)):=by
       refine (Yq (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
         rw [wa];rintro (⟨_,h⟩ | h)
         . exact hnew j hjm h.symm
         . exact hnew _ (Yl h) rfl
       . intro a
         rw [hstep a,lMM,wa,hnd0.mem_erase_iff,hinp,Ym]
         simp only [decide_eq_true_eq]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Vx h
           . by_cases haj:a=j
             . exact Vy (Vx ⟨haj ▸ h2 haj,haj⟩)
             . exact Vy (Vy ⟨haj,h1⟩)
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,h2⟩)
           . exact Vx h
           . exact Vy ⟨hjm,fun _=> h1⟩
           . exact Vy ⟨h2,fun h=> absurd h h1⟩
     have hmap_rest:((liveList gs n o p).erase j).map (fun a=> (val gs n a,tg' a)) =
         ((liveList gs n o p).erase j).map (fun a=> (val gs n a,tg a)):=by
       apply Yd
       intro a ha
       have h1:a≠j:=(hnd0.mem_erase_iff.1 ha).1
       have h2:a≠n+p:=hnew a (Yl ha)
       simp [tg',h1,h2]
     have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)).map (fun a=> (val gs n a,tg' a)) =
         qk (decide (q11 n gs o (p+1) j)) (val gs n j,0) (((liveList gs n o p).erase j).map fun a=> (val gs n a,tg a)):=by
       rw [wd,hmap_rest]
       have hjne:j≠n+p:=by omega
       simp [tg',hjne]
     have IH':=TagRun.perm (hp2.map fun a=> (val gs n a,tg' a)) IH
     rw [lMC,hmap_kept,hval] at IH'
     have htgnp:tg' (n+p)=(if tg j=3 then 2 else 0):=by simp [tg']
     rw [htgnp] at IH'
     refine TagRun.perm (hp1.map fun a=> (val gs n a,tg a)).symm ?_
     refine TagRun.uNot (decide (q11 n gs o (p+1) j)) ht1 ht2 ht3
       (hval ▸ hnz) (hval ▸ hno) (fun e=> hnd j hjm (hval ▸ e.symm)) ?_ IH'
     intro x hx
     obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
     exact hval ▸ hnd a (Yl ha)
   ·
     have hjk:j≠k:=by
       intro e;subst e
       apply hm.hndup p hplt j hj
       funext x;rw [hvg x,hinp]
       rcases hop with hop | hop <;> rw [hop] <;> simp [Jn]
     have hjm:=hin j (by simp [hinp])
     have hkm:=hin k (by simp [hinp])
     have hke:k ∈ (liveList gs n o p).erase j:=(hnd0.mem_erase_iff).2 ⟨fun e=> hjk e.symm,hkm⟩
     have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
     have hnr2:(((liveList gs n o p).erase j).erase k).Nodup:=hnr.erase k
     have hp1:(liveList gs n o p).Perm (j::k::((liveList gs n o p).erase j).erase k) :=
       (Yp hjm).trans ((Yp hke).cons j)
     have hmr:∀ a,a ∈ ((liveList gs n o p).erase j).erase k ↔ a≠k/\a≠j/\a ∈ liveList gs n o p:=by
       intro a;rw [hnr.mem_erase_iff,hnd0.mem_erase_iff]
     have hp2:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k
             (((liveList gs n o p).erase j).erase k))):=by
       refine (Yq (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ (q36 _ _ _ hnr2 ?_) ?_⟩
         . rw [wa,wa]
           rintro (⟨_,h⟩ | ⟨_,h⟩ | h)
           . exact hnew j hjm h.symm
           . exact hnew k hkm h.symm
           . exact hnew _ ((hmr _).1 h).2.2 rfl
         . rw [hmr];simp
         . rw [wa,hmr]
           rintro (⟨_,h⟩ | h)
           . exact hjk h
           . exact h.2.1 rfl
       . intro a
         rw [hstep a,lMM,wa,wa,hmr a]
         simp only [decide_eq_true_eq,hinp,lMM,Yn,or_false]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Vx h
           . by_cases haj:a=j
             . exact Vy (Vx ⟨haj ▸ h2 (Vx haj),haj⟩)
             . by_cases hak:a=k
               . exact Vy (Vy (Vx ⟨hak ▸ h2 (Vy hak),hak⟩))
               . exact Vy (Vy (Vy ⟨hak,haj,h1⟩))
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,h2,h3⟩)
           . exact Vx h
           . exact Vy ⟨hjm,fun _=> h1⟩
           . exact Vy ⟨hkm,fun _=> h1⟩
           . exact Vy ⟨h3,fun h=> by rcases h with h | h <;> contradiction⟩
     rcases hop with hop | hop
     ·
       have hval:val gs n (n+p)=meetF (val gs n j) (val gs n k):=by
         funext x;rw [hvg x,hop,hinp];simp [Jn]
       have hand_const:∀ (u w_other : ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (hval_u:∀ x,val gs n (n+p) x=(val gs n u x&&val gs n w_other x))
           (v:Fin n) (c:Bool) (B : ℕ),
           (∃ x y,f (Ji x v false)≠f (Ji y v false)) ->
           (v3 n gs v p).1.getD u (Vz false)=Vz c ->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
           (c=false ->
             2<=B /\
             (v3 n gs v (p+1)).1.getD (n+p) (Vz false)=Vz false /\
             (q11 n gs o (p+1) u->3<=B)) /\
           (c=true->q11 n gs o (p+1) u->2<=B):=by
         intro u wo hu hult hvalu v c B hncv hget hbd
         have hsucc:=q30 n gs v p g hg
         have hfl:=vb n gs v p (by omega)
         have hfl1:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [hsucc];exact vs n _ g hgn u hu c hget
         have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
         have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [heq_e,h0];omega
         have hu_c1:(v3 n gs v (p+1)).1.getD u (Vz false)=Vz c:=by
           rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
         refine ⟨hbd1,?_,?_⟩
         . intro hcf;subst hcf
           have hout_f:(v3 n gs v (p+1)).1.getD (n+p) (Vz false)=Vz false:=by
             rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
             rw [hinp] at hu;simp only [lMM,Yn,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,Yf,hget,qg]
               cases (v3 n gs v p).1.getD k (Vz false) <;> simp [ko]
             . simp only [lMC,Yf,hget,qg]
               cases (v3 n gs v p).1.getD j (Vz false) <;> simp [ko]
           have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Vx rfl)
           have hread_np:=zr hm (by omega) hnp_live hncv hout_f
           have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨false,hout_f⟩ hread_np
           refine ⟨by omega,hout_f,?_⟩
           intro hulive
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hdisj:=q22 hm hplt hult hvalu
           have hkill2:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
             hdrop_nok (by omega) (by omega) ⟨false,hu_c1⟩ ⟨false,hout_f⟩ hread_u hread_np hdisj
           omega
         . intro hct hulive;subst hct
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨true,hu_c1⟩ hread_u
           omega
       have hval_j:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x):=fun x=> congrFun hval x
       have hval_k:∀ x,val gs n (n+p) x=(val gs n k x&&val gs n j x):=fun x=> by
         rw [hval_j x,J0]
       have hta1:tg j≠1:=by
         intro h1;have hw:=hok j hjm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hand_const j k (by simp [hinp]) hj hval_j v false 1 hncv hget hbd).2.1 rfl
         omega
       have htb1:tg k≠1:=by
         intro h1;have hw:=hok k hkm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hand_const k j (by simp [hinp]) hk hval_k v false 1 hncv hget hbd).2.1 rfl
         omega
       have hta_save:tg j=1\/tg j=2\/tg j=3->decide (q11 n gs o (p+1) j)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hjlive
         rcases h123 with h1 | h2 | h3
         . exact hta1 h1
         . have hw:=hok j hjm;rw [h2] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=(hand_const j k (by simp [hinp]) hj hval_j v true 1 hncv hget hbd).2.2 rfl hjlive;omega
         . have hw:=hok j hjm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=((hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd).2.1 rfl).2.2 hjlive;omega
       have htb_save:tg k=1\/tg k=2\/tg k=3->decide (q11 n gs o (p+1) k)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hklive
         rcases h123 with h1 | h2 | h3
         . exact htb1 h1
         . have hw:=hok k hkm;rw [h2] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=(hand_const k j (by simp [hinp]) hk hval_k v true 1 hncv hget hbd).2.2 rfl hklive;omega
         . have hw:=hok k hkm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=((hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd).2.1 rfl).2.2 hklive;omega
       set tg' : ℕ->ℕ:=fun a =>
         if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
         else if a=j\/a=k then 0
         else tg a
       have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . subst hanp;simp only [↓reduceIte]
           by_cases h3:tg j=3\/tg k=3
           . simp only [h3,↓reduceIte]
             rcases h3 with hj3 | hk3
             . have hw:=hok j hjm;rw [hj3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
             . have hw:=hok k hkm;rw [hk3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
           . simp only [h3,↓reduceIte];trivial
         . simp only [hanp,↓reduceIte]
           by_cases hajk:a=j\/a=k
           . simp only [hajk,↓reduceIte];trivial
           . simp only [hajk,↓reduceIte]
             have ha0:a ∈ liveList gs n o p:=by
               rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
               . exact absurd rfl hanp
               . exact h1
             exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
       have IH:=ih (p+1) (by omega) tg' hok'
       have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a=> (val gs n a,tg' a)) =
           (((liveList gs n o p).erase j).erase k).map (fun a=> (val gs n a,tg a)):=by
         apply Yd
         intro a ha
         have ⟨h1,h2,h3⟩:=(hmr a).1 ha
         have h4:a≠n+p:=hnew a h3
         simp [tg',h1,h2,h4]
       have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a=> (val gs n a,tg' a)) =
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,0)
               ((((liveList gs n o p).erase j).erase k).map fun a=> (val gs n a,tg a))):=by
         rw [wd,wd,hmap_rest]
         have hjne:j≠n+p:=by omega
         have hkne:k≠n+p:=by omega
         simp [tg',hjne,hkne]
       have IH':=TagRun.perm (hp2.map fun a=> (val gs n a,tg' a)) IH
       rw [lMC,hmap_kept,hval] at IH'
       have htgnp:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=by simp [tg']
       rw [htgnp] at IH'
       have hjle3:=q12 (hok j hjm)
       have hkle3:=q12 (hok k hkm)
       refine TagRun.perm (hp1.map fun a=> (val gs n a,tg a)).symm ?_
       refine TagRun.bAnd (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         hta1 htb1 (fun h=> hta_save (by omega)) (fun h=> htb_save (by omega))
         (hval ▸ hnz) (hval ▸ hno)
         (fun e=> hnd j hjm (hval ▸ e.symm)) (fun e=> hnd k hkm (hval ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact hval ▸ hnd a ((hmr a).1 ha).2.2
     ·
       have hval:val gs n (n+p)=joinF (val gs n j) (val gs n k):=by
         funext x;rw [hvg x,hop,hinp];simp [Jn]
       have hor_const:∀ (u : ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (v:Fin n) (c:Bool) (B : ℕ),
           (∃ x y,f (Ji x v false)≠f (Ji y v false)) ->
           (v3 n gs v p).1.getD u (Vz false)=Vz c ->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
           (v3 n gs v (p+1)).1.getD u (Vz false)=Vz c /\
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
           (c=true->2<=B) /\
           (c=false->q11 n gs o (p+1) u->2<=B):=by
         intro u hu hult v c B hncv hget hbd
         have hsucc:=q30 n gs v p g hg
         have hfl:=vb n gs v p (by omega)
         have hfl1:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [hsucc];exact vs n _ g hgn u hu c hget
         have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
         have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [heq_e,h0];omega
         have hu_c1:(v3 n gs v (p+1)).1.getD u (Vz false)=Vz c:=by
           rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
         refine ⟨hu_c1,hbd1,?_,?_⟩
         . intro hct;subst hct
           have hout_t:(v3 n gs v (p+1)).1.getD (n+p) (Vz false)=Vz true:=by
             rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
             rw [hinp] at hu;simp only [lMM,Yn,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,Yf,hget,qg]
               cases (v3 n gs v p).1.getD k (Vz false) <;> simp [ji]
             . simp only [lMC,Yf,hget,qg]
               cases (v3 n gs v p).1.getD j (Vz false) <;> simp [ji]
           have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Vx rfl)
           have hread_np:=zr hm (by omega) hnp_live hncv hout_t
           have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨true,hout_t⟩ hread_np
           omega
         . intro hcf hulive;subst hcf
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨false,hu_c1⟩ hread_u
           omega
       have hta2:tg j≠2:=by
         intro h2;have hw:=hok j hjm;rw [h2] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const j (by simp [hinp]) hj v true 1 hncv hget hbd).2.2.1 rfl;omega
       have htb2:tg k≠2:=by
         intro h2;have hw:=hok k hkm;rw [h2] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const k (by simp [hinp]) hk v true 1 hncv hget hbd).2.2.1 rfl;omega
       have hta1:tg j=1->decide (q11 n gs o (p+1) j)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hjlive
         have hw:=hok j hjm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const j (by simp [hinp]) hj v false 1 hncv hget hbd).2.2.2 rfl hjlive;omega
       have htb1:tg k=1->decide (q11 n gs o (p+1) k)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hklive
         have hw:=hok k hkm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const k (by simp [hinp]) hk v false 1 hncv hget hbd).2.2.2 rfl hklive;omega
       set tg' : ℕ->ℕ:=fun a =>
         if a=n+p then 0
         else if a=j then (if tg j=3 then 1 else 0)
         else if a=k then (if tg k=3 then 1 else 0)
         else tg a
       have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . simp [hanp,yf]
         . simp only [hanp,↓reduceIte]
           by_cases haj:a=j
           . rw [haj];simp only [↓reduceIte]
             by_cases hj3:tg j=3
             . simp only [hj3,↓reduceIte]
               have hw:=hok j hjm;rw [hj3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hor_const j (by simp [hinp]) hj v false 2 hncv hget hbd
               exact ⟨v,hncv,hh.1,by omega⟩
             . simp only [hj3,↓reduceIte];trivial
           . simp only [haj,↓reduceIte]
             by_cases hak:a=k
             . rw [hak];simp only [↓reduceIte]
               by_cases hk3:tg k=3
               . simp only [hk3,↓reduceIte]
                 have hw:=hok k hkm;rw [hk3] at hw
                 obtain ⟨v,hncv,hget,hbd⟩:=hw
                 have hh:=hor_const k (by simp [hinp]) hk v false 2 hncv hget hbd
                 exact ⟨v,hncv,hh.1,by omega⟩
               . simp only [hk3,↓reduceIte];trivial
             . simp only [hak,↓reduceIte]
               have ha0:a ∈ liveList gs n o p:=by
                 rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
                 . exact absurd rfl hanp
                 . exact h1
               exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
       have IH:=ih (p+1) (by omega) tg' hok'
       have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a=> (val gs n a,tg' a)) =
           (((liveList gs n o p).erase j).erase k).map (fun a=> (val gs n a,tg a)):=by
         apply Yd
         intro a ha
         have ⟨h1,h2,h3⟩:=(hmr a).1 ha
         have h4:a≠n+p:=hnew a h3
         simp [tg',h1,h2,h4]
       have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a=> (val gs n a,tg' a)) =
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,if tg j=3 then 1 else 0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,if tg k=3 then 1 else 0)
               ((((liveList gs n o p).erase j).erase k).map fun a=> (val gs n a,tg a))):=by
         rw [wd,wd,hmap_rest]
         have hjne:j≠n+p:=by omega
         have hkne:k≠n+p:=by omega
         have hkj:k≠j:=fun e=> hjk e.symm
         simp [tg',hjne,hkne,hkj]
       have IH':=TagRun.perm (hp2.map fun a=> (val gs n a,tg' a)) IH
       rw [lMC,hmap_kept,hval] at IH'
       have htgnp:tg' (n+p)=0:=by simp [tg']
       rw [htgnp] at IH'
       refine TagRun.perm (hp1.map fun a=> (val gs n a,tg a)).symm ?_
       refine TagRun.bOr (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         hta2 htb2 hta1 htb1
         (hval ▸ hnz) (hval ▸ hno)
         (fun e=> hnd j hjm (hval ▸ e.symm)) (fun e=> hnd k hkm (hval ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact hval ▸ hnd a ((hmr a).1 ha).2.2
lemma q133 {n : ℕ} {gs:List Gate} {o : ℕ} {f:BFn n}
   (hev:∀ x,val gs n o x=f x) (v:Fin n)
   (hdep:∃ x:Fin n->Bool,f (Ji x v (!x v))≠f x) :
   (v : ℕ) ∈ liveList gs n o 0:=by
 rw [qw]
 refine ⟨by omega,?_⟩
 by_contra hnl
 have hnr : ¬ wn n gs o (v : ℕ):=by
   intro hr
   rcases q66 hr with heq | ⟨q,g,hg,hin,hrq⟩
   . exact hnl (Vx heq)
   . exact hnl (Vy ⟨q,nZL q,g,hg,hin,hrq⟩)
 obtain ⟨x,hx⟩:=hdep
 apply hx
 rw [← hev,← hev]
 have hagree:∀ (p : ℕ),∀ i < n+p,wn n gs o i ->
     (q3 (gs.take p) (Yo (Ji x v (!x v)))).getD i false =
     (q3 (gs.take p) (Yo x)).getD i false:=by
   intro p
   induction p with
   | zero =>
     intro i hi hr
     simp only [List.take_zero,q3,List.foldl_nil]
     have hlt:i < n:=by omega
     have hne:(⟨i,hlt⟩:Fin n)≠v:=fun e=> hnr (by simpa [← e] using hr)
     simp [hlt,fUN hne]
   | succ p ih =>
     intro i hi hr
     by_cases hp:p < gs.length
     . have htake:gs.take (p+1)=gs.take p++[gs[p]]:=Yv hp
       rw [htake,zd,zd]
       have hlen1:(q3 (gs.take p) (Yo (Ji x v (!x v)))).length=n+p:=by
         rw [qu];simp [Yc,Vc (by omega:p<=gs.length)]
       have hlen2:(q3 (gs.take p) (Yo x)).length=n+p:=by
         rw [qu];simp [Yc,Vc (by omega:p<=gs.length)]
       by_cases hip:i=n+p
       . subst hip
         show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
         rw [z2 _ _ _ _ hlen1,z2 _ _ _ _ hlen2]
         congr 1
         apply Yd
         intro a ha
         have hra:wn n gs o a:=q33 (Y3 hp) hr ha
         by_cases halt:a < n+p
         . exact ih a halt hra
         . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
       . show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
         rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
         exact ih i (by omega) hr
     . have htake:gs.take (p+1)=gs.take p:=by
         rw [Yu (by omega),Yu (by omega)]
       rw [htake]
       by_cases hlt:i < n+p
       . exact ih i hlt hr
       . have hl1:(q3 (gs.take p) (Yo (Ji x v (!x v)))).length=n+gs.length:=by
           rw [qu,Yu (by omega)];simp
         have hl2:(q3 (gs.take p) (Yo x)).length=n+gs.length:=by
           rw [qu,Yu (by omega)];simp
         rw [lGD _ _ (by omega),lGD _ _ (by omega)]
 have ho_lt:o < n+gs.length:=by
   by_contra hge
   have hfalse:∀ y:Fin n->Bool,val gs n o y=false:=fun y =>
     lGD _ _ (by rw [qu];simp;omega)
   exact hx (by rw [← hev,← hev,hfalse,hfalse])
 have h:=hagree gs.length o ho_lt (q34 n gs o)
 rw [List.take_length] at h
 exact h
open Classical in
lemma q88 {n : ℕ} (f:BFn n) (cap : ℕ) (initTags:Fin n->ℕ)
   (hnc:∃ y y':Fin n->Bool,f y≠f y')
   (hdep:∀ v:Fin n,∃ x:Fin n->Bool,f (Ji x v (!x v))≠f x)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 2<=s'))
   (s : ℕ) (hs:s<=cap) (hc:H n f s) :
   ∃ s',s'<=cap /\
     TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s'
       (Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)):=by
 obtain ⟨gs,o,hm,hlen⟩:=q56 n f s hnc hc
 have hlive0:liveList gs n o 0=Yr n:=by
   have hsub:=(List.filter_sublist (l:=Yr (n+0)) (p:=fun a=> decide (q11 n gs o 0 a)))
   simp only [nAZ] at hsub
   refine List.Sublist.eq_of_length hsub ?_
   have hperm:(Yr n).Perm (liveList gs n o 0):=by
     refine (Yq List.nodup_range (vy gs n o 0)).2 ?_
     intro a
     rw [List.mem_range]
     constructor
     . intro ha;exact q133 hm.hev ⟨a,ha⟩ (hdep ⟨a,ha⟩)
     . intro ha;exact by simpa using ((qw gs n o 0 a).1 ha).1
   exact hperm.length_eq.symm
 set tg : ℕ->ℕ:=fun a=> if h:a < n then initTags ⟨a,h⟩ else 0
 have hok0:∀ a ∈ liveList gs n o 0,yf n gs f 0 a (tg a):=by
   intro a ha
   rw [hlive0,List.mem_range] at ha
   have hta:tg a=initTags ⟨a,ha⟩:=by simp [tg,ha]
   rw [hta]
   rcases htag ⟨a,ha⟩ with h0 | ⟨h1,hnc0,hlb⟩ | ⟨h3,hnc0,hlb⟩
   . rw [h0];trivial
   . rw [h1]
     have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 1) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,Ya,zero_add]
       have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [hzero];simp only [Ya,zero_add];omega
   . rw [h3]
     have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 2) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,Ya,zero_add]
       have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [hzero];simp only [Ya,zero_add];omega
 have htr:=q123 n f gs o hm gs.length 0 (by omega) tg hok0
 refine ⟨gs.length,by omega,?_⟩
 have heq:(liveList gs n o 0).map (fun a=> (val gs n a,tg a)) =
     Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i):=by
   rw [hlive0]
   apply List.ext_getElem
   . simp
   . intro i h1 h2
     have hi:i < n:=by simpa using h2
     simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
     exact Prod.ext (q172 gs n ⟨i,hi⟩) (by simp [tg,hi])
 rw [← heq]
 exact htr
def zm {α:Type} (x:Nat) (f:Nat->α) : α :=
 match x with
 | 0=> f 0
 | n+1=> f (Nat.succ n)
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
def q76 (sw:Nat × Nat × Nat × Nat) (w:Nat):Nat :=
 let (d,m01,m10,mEq):=sw
 Va (Va (V9 w mEq) (Vj (V9 w m01) d))
         (Nat.shiftLeft (V9 w m10) d)
def ym:List (Nat × Nat × Nat × Nat)->Nat->Nat
 | [],w=> w
 | sw::rest,w=> ym rest (q76 sw w)
def q72 (sh:Nat):List (Nat × Nat)->List (Nat × Nat)
 | []=> []
 | (w,tg)::rest=> zm (Vj w sh) fun v=> (v,tg)::q72 sh rest
def wx (g:List (Nat × Nat × Nat × Nat)):List (Nat × Nat)->List (Nat × Nat)
 | []=> []
 | (w,tg)::rest=> zm (ym g w) fun v=> (v,tg)::wx g rest
def M128:Nat:=0x9e3779b97f4a7c15f39cc0605cedc835
def q211:Nat:=0x517cc1b727220a95b3650d1e9a87c3f1
def q210:Nat:=0xbf58476d1ce4e5b994d049bb133111eb
def q209:Nat:=0x2545f4914f6cdd1d6c62272e07bb0142
def q208 (salt w tg:Nat):Nat :=
 let s:=match tg with
   | 0=> salt
   | 1=> Vv salt q211
   | 2=> Vv salt q210
   | _=> Vv salt q209
 zm (Vv (Vv w (Vj w 61)) s) fun x =>
 Vj (Nat.mul x (Vv x M128)) 104
def q199 (salt:Nat):Nat->List (Nat × Nat)->Nat
 | acc,[]=> acc
 | acc,(w,tg)::rest=> zm (Yw acc (q208 salt w tg)) fun acc' => q199 salt acc' rest
def q75 (salt:Nat) (ws:List (Nat × Nat)):Nat:=V9 (q199 salt 0 ws) 0xFFFFFF
def q205 (T i:Nat):Nat:=V9 (Vj T (Nat.mul 24 i)) 0xFFFFFF
def q192 (T i:Nat):Nat:=V9 (Vj T (Nat.mul 32 i)) 0xFFFFFFFF
def q167 (T h:Nat):Nat->Nat->Nat->Nat
 | 0,lo,_=> lo
 | fuel+1,lo,hi =>
   if V2 (Yw lo 2) hi then
     zm (Nat.div (Yw lo hi) 2) fun mid =>
     if V2 (q205 T mid) h then q167 T h fuel mid hi else q167 T h fuel lo mid
   else lo
def q85 (NN FL HT:Nat->Nat) (s h:Nat):Nat :=
 let n:=NN s
 if V0 n 0 then 999999
 else
   let ht:=HT s
   zm (q167 ht h (FL s) 0 n) fun j =>
   if V0 (q205 ht j) h then j else 999999
def twEq (a b:Nat × Nat):Bool:=V0 a.1 b.1&&V0 a.2 b.2
def jy (x:Nat × Nat):List (Nat × Nat)->Option (List (Nat × Nat))
 | []=> none
 | a::rest =>
   if twEq x a then some rest
   else match jy x rest with
     | none=> none
     | some r=> some (a::r)
def jk:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],[]=> true
 | a::as,bs=> match jy a bs with
   | none=> false
   | some bs' => jk as bs'
 | _,_=> false
def twLt (a b:Nat × Nat):Bool :=
 if V0 a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1
def q62 (x:Nat × Nat):List (Nat × Nat)->List (Nat × Nat)
 | []=> [x]
 | a::rest=> if twLt x a then x::a::rest else a::q62 x rest
def q125:List (Nat × Nat)->List (Nat × Nat)
 | []=> []
 | a::rest=> q62 a (q125 rest)
def q158:List (Nat × Nat)->List (Nat × Nat)->Bool
 | [],_=> false
 | _,[]=> false
 | a::as,b::bs =>
   if twEq a b then q158 as bs else twLt a b
def q69 (g:List (Nat × Nat × Nat × Nat)) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 let ws':=q125 (wx g ws)
 if q158 ws' ws then ws' else ws
def q35:List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->List (Nat × Nat)
 | [],ws=> ws
 | g::rest,ws=> q35 rest (q69 g ws)
def q186 (gens:List (List (Nat × Nat × Nat × Nat))) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 let s0:=q125 ws
 match gens with
 | []=> s0
 | [g]=> q69 g s0
 | _=> q35 gens (q35 gens s0)
def qi (m0 w0:Nat):Nat :=
 zm (V9 w0 m0) fun a =>
 zm (V9 (Vj w0 1) m0) fun b =>
 zm (V9 (Vj w0 2) m0) fun c =>
 zm (Vv m0 (V9 (Vj w0 3) m0)) fun nd =>
 zm (Vv m0 (V9 (Vj w0 4) m0)) fun ne =>
 zm (Vv m0 (V9 (Vj w0 5) m0)) fun nf =>
 Vl (Yw (Yw (V9 nd b) (V9 nd c)) (Yw (V9 a ne) (V9 a nf)))
         (V9 (V9 a nd) (V9 (Va b c) (Va ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat :=
 zm (Vj w sh1) fun w0 =>
 zm (V9 w0 m1) fun a =>
 zm (V9 (Vj w0 1) m1) fun b =>
 zm (V9 (Vj w0 2) m1) fun c =>
 zm (V9 (Vj w0 3) m1) fun d =>
 zm (V9 (Vj w0 4) m1) fun e =>
 zm (V9 (Vj w0 5) m1) fun f =>
 zm (Vv m1 d) fun nd =>
 zm (Vv m1 e) fun ne =>
 zm (Vv m1 f) fun nf =>
 zm (Vv m1 a) fun na =>
 zm (Vv m1 b) fun nb =>
 zm (Vv m1 c) fun nc =>
 zm (Vl (Yw (Yw (V9 nd b) (V9 nd c)) (Yw (V9 a ne) (V9 a nf)))
                (V9 (V9 a nd) (V9 (Va b c) (Va ne nf)))) fun v1 =>
 zm (Vl (Yw (Yw (V9 d nb) (V9 d nc)) (Yw (V9 na e) (V9 na f)))
                (V9 (V9 na d) (V9 (Va nb nc) (Va e f)))) fun v2 =>
 zm (Va v1 v2) fun u =>
 zm (V9 u m12) fun hi =>
 Va hi (Va (Va (V9 v1 (Vj v1 1)) (V9 v2 (Vj v2 1)))
                     (V9 (V9 u m1) (Vv m1 (Vj hi 1))))
inductive PList where
 | nil:PList
 | cons (w tg alo ahi nahi cw uw a0 v0w v1w postC postU postV0 postV1:Nat) (tail:PList):PList
def kt (c:Cfg):List (Nat × Nat)->Nat × Nat × Nat × Nat × PList
 | []=> (0,0,0,0,PList.nil)
 | (w,tg)::rest =>
   let (pC,pU,pV0,pV1,tl):=kt c rest
   let alo:=V9 w c.lok
   let ahi:=V9 (Vj w c.k) c.lok
   let nahi:=Vv c.lok ahi
   let cw:=Vv alo ahi
   let uw:=V9 cw ahi
   let a0:=V9 (Vj w c.sh0) c.m0all
   let v0w:=qi c.m0 a0
   let v1w:=yg c.sh1 c.m1 c.m12 w
   (Va cw pC,Va uw pU,Yw v0w pV0,Yw v1w pV1,
    PList.cons w tg alo ahi nahi cw uw a0 v0w v1w pC pU pV0 pV1 tl)
def q164:List (Nat × Nat)->Nat
 | []=> 0
 | _::rest=> Yw 1 (q164 rest)
def yz (x:Nat):List (Nat × Nat)->Bool
 | []=> false
 | (a,_)::rest=> if V0 x a then true else yz x rest
def qx:List (Nat × Nat)->List (Nat × Nat)->List (Nat × Nat)
 | [],ys=> ys
 | a::xs,ys=> qx xs (a::ys)
def pToList:PList->List (Nat × Nat)
 | PList.nil=> []
 | PList.cons w tg _ _ _ _ _ _ _ _ _ _ _ _ tl=> (w,tg)::pToList tl
def qj (all1v:Nat) (ws:List (Nat × Nat)) (w:Nat):Bool :=
 !(V0 w 0)&&!(V0 w all1v)&&!(yz w ws)
def qb (c:Cfg) (v0Acc v0w:Nat):Bool :=
 V0 (V9 (Yw (Yw v0Acc v0w) c.a29_0) c.b5_0) c.b5_0
def z3 (c:Cfg) (v1Tot:Nat):Bool :=
 V0 (V9 (Yw v1Tot c.a29_1) c.b5_1) c.b5_1
def ke (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta alo nahi a0:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=> false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Vv c.lok (Va pmU postU)
   let orHit :=
     !(V0 ta 2)&&!(V0 tb 2) &&
     V0 (V9 missU (Va alo blo)) 0 &&
     qb c (Yw pmV0 postV0) (qi c.m0 (Va a0 b0)) &&
     (let w:=Va a b;qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (pToList post))))
   if orHit then true
   else
     let andHit :=
       !(V0 ta 1)&&!(V0 tb 1) &&
       V0 (V9 missU (Va nahi nbhi)) 0 &&
       qb c (Yw pmV0 postV0) (qi c.m0 (V9 a0 b0)) &&
       (let w:=V9 a b;let wt:=if V0 ta 3||V0 tb 3 then 1 else 0;
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (pToList post))))
     if andHit then true
     else ke c ws onSurv a ta alo nahi a0 pre
       (Va pmU ub) (Yw pmV0 v0b) ((b,tb)::mid) post
def q98 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=> false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if ke c ws onSurv a ta alo nahi a0 pre preU preV0 [] suf then true
   else q98 c ws onSurv (Va preU ua) (Yw preV0 v0a) ((a,ta)::pre) suf
def vx (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta alo nahi a0 v0a:Nat) (pre:List (Nat × Nat)):Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=> false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Vv c.lok (Va pmU postU)
   let orHit :=
     if V0 ta 2||V0 tb 2 then false
     else
       let okOrA:=V0 (V9 missU alo) 0
       let okOrB:=V0 (V9 missU blo) 0
       if okOrA then
         let w:=Va a b
         let rV0:=Yw pmV0 postV0
         let v0w:=qi c.m0 (Va a0 b0)
         if okOrB&&qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (pToList post))) then true
         else if !(V0 ta 1)&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w &&
                 onSurv ((w,0)::(a,if V0 ta 3 then 1 else 0)::qx pre (qx mid (pToList post))) then true
         else !(V0 tb 1)&&okOrB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w &&
              onSurv ((w,0)::(b,if V0 tb 3 then 1 else 0)::qx pre (qx mid (pToList post)))
       else if okOrB&&!(V0 tb 1) then
         let w:=Va a b
         let rV0:=Yw pmV0 postV0
         qb c (Yw rV0 v0b) (qi c.m0 (Va a0 b0))&&qj c.all1v ws w &&
         onSurv ((w,0)::(b,if V0 tb 3 then 1 else 0)::qx pre (qx mid (pToList post)))
       else false
   if orHit then true
   else
     let andHit :=
       if V0 ta 1||V0 tb 1 then false
       else
         let okAndA:=V0 (V9 missU nahi) 0
         let okAndB:=V0 (V9 missU nbhi) 0
         if okAndA then
           let w:=V9 a b
           let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
           let rV0:=Yw pmV0 postV0
           let v0w:=qi c.m0 (V9 a0 b0)
           if okAndB&&qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (pToList post))) then true
           else if V0 ta 0&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w &&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (pToList post))) then true
           else V0 tb 0&&okAndB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w &&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (pToList post)))
         else if okAndB&&V0 tb 0 then
           let w:=V9 a b
           let wt:=if V0 ta 3 then 1 else 0
           let rV0:=Yw pmV0 postV0
           qb c (Yw rV0 v0b) (qi c.m0 (V9 a0 b0))&&qj c.all1v ws w &&
           onSurv ((w,wt)::(b,0)::qx pre (qx mid (pToList post)))
         else false
     if andHit then true
     else vx c ws onSurv a ta alo nahi a0 v0a pre
       (Va pmU ub) (Yw pmV0 v0b) ((b,tb)::mid) post
def js (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=> false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if vx c ws onSurv a ta alo nahi a0 v0a pre preU preV0 [] suf then true
   else js c ws onSurv (Va preU ua) (Yw preV0 v0a) ((a,ta)::pre) suf
def we (c:Cfg) (ws:List (Nat × Nat))
   (a ta alo nahi a0 v0a:Nat):Nat->Nat->PList->Bool
 | _,_,PList.nil=> false
 | pmU,pmV0,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Vv c.lok (Va pmU postU)
   let orHit :=
     if V0 ta 2||V0 tb 2 then false
     else
       let okOrA:=V0 (V9 missU alo) 0
       let okOrB:=V0 (V9 missU blo) 0
       if okOrA then
         let w:=Va a b
         let rV0:=Yw pmV0 postV0
         let v0w:=qi c.m0 (Va a0 b0)
         (okOrB&&qj c.all1v ws w) ||
         (!(V0 ta 1)&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w) ||
         (!(V0 tb 1)&&okOrB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w)
       else if okOrB&&!(V0 tb 1) then
         qb c (Yw (Yw pmV0 postV0) v0b) (qi c.m0 (Va a0 b0))&&qj c.all1v ws (Va a b)
       else false
   if orHit then true
   else
     let andHit :=
       if V0 ta 1||V0 tb 1 then false
       else
         let okAndA:=V0 (V9 missU nahi) 0
         let okAndB:=V0 (V9 missU nbhi) 0
         if okAndA then
           let w:=V9 a b
           let rV0:=Yw pmV0 postV0
           let v0w:=qi c.m0 (V9 a0 b0)
           (okAndB&&qj c.all1v ws w) ||
           (V0 ta 0&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w) ||
           (V0 tb 0&&okAndB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w)
         else if okAndB&&V0 tb 0 then
           qb c (Yw (Yw pmV0 postV0) v0b) (qi c.m0 (V9 a0 b0))&&qj c.all1v ws (V9 a b)
         else false
     if andHit then true
     else we c ws a ta alo nahi a0 v0a (Va pmU ub) (Yw pmV0 v0b) post
def q26 (c:Cfg) (ws:List (Nat × Nat)):Nat->Nat->PList->Bool
 | _,_,PList.nil=> false
 | preU,preV0,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if we c ws a ta alo nahi a0 v0a preU preV0 suf then true
   else q26 c ws (Va preU ua) (Yw preV0 v0a) suf
def w7 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,PList.nil=> false
 | preU,preV0,pre,PList.cons a ta alo _ _ cw ua a0 v0a _ _ postU postV0 _ suf =>
   let hit :=
     !(V0 ta 1)&&!(V0 ta 2) &&
     (let uw:=V9 cw alo;
      V0 (Va (Va preU postU) uw) c.lok &&
      qb c (Yw preV0 postV0) (qi c.m0 (Vv a0 c.m0all)) &&
      (let w:=Vv a c.all1v;let wt:=if V0 ta 3 then 2 else 0;
       qj c.all1v ws w&&onSurv ((w,wt)::qx pre (pToList suf))))
   if hit then true
   else w7 c ws onSurv (Va preU ua) (Yw preV0 v0a) ((a,ta)::pre) suf
def kd (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
   (a ta alo ahi nahi a0 v0a:Nat) (pre:List (Nat × Nat)) :
   Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=> false
 | pmC,pmU,pmV0,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post =>
   let rC:=Va pmC postC
   let rV1:=Yw pmV1 postV1
   let missU:=Vv c.lok (Va pmU postU)
   let orHit :=
     if V0 ta 2||V0 tb 2 then false
     else
       let w:=Va a b
       let cw:=Vv (Va alo blo) (Va ahi bhi)
       if hasUp then
         let okA:=V0 (V9 missU alo) 0
         let okB:=V0 (V9 missU blo) 0
         let rV0:=Yw pmV0 postV0
         let v0w:=qi c.m0 (Va a0 b0)
         if V0 (Va rC cw) c.lok&&((okA&&okB)||z3 c (Yw rV1 (yg c.sh1 c.m1 c.m12 w))) &&
            qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (pToList post))) then true
         else if !(V0 ta 1)&&okA&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w &&
                 onSurv ((w,0)::(a,if V0 ta 3 then 1 else 0)::qx pre (qx mid (pToList post))) then true
         else !(V0 tb 1)&&okB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w &&
              onSurv ((w,0)::(b,if V0 tb 3 then 1 else 0)::qx pre (qx mid (pToList post)))
       else
         V0 (Va rC cw) c.lok&&z3 c (Yw rV1 (yg c.sh1 c.m1 c.m12 w)) &&
         qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (pToList post)))
   if orHit then true
   else
     let andHit :=
       if V0 ta 1||V0 tb 1 then false
       else
         let w:=V9 a b
         let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
         let cw:=Vv (V9 alo blo) (V9 ahi bhi)
         if hasUp then
           let okA:=V0 (V9 missU nahi) 0
           let okB:=V0 (V9 missU nbhi) 0
           let rV0:=Yw pmV0 postV0
           let v0w:=qi c.m0 (V9 a0 b0)
           if V0 (Va rC cw) c.lok&&((okA&&okB)||z3 c (Yw rV1 (yg c.sh1 c.m1 c.m12 w))) &&
              qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (pToList post))) then true
           else if V0 ta 0&&okA&&qb c (Yw rV0 v0a) v0w&&qj c.all1v ws w &&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (pToList post))) then true
           else V0 tb 0&&okB&&qb c (Yw rV0 v0b) v0w&&qj c.all1v ws w &&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (pToList post)))
         else
           V0 (Va rC cw) c.lok&&z3 c (Yw rV1 (yg c.sh1 c.m1 c.m12 w)) &&
           qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (pToList post)))
     if andHit then true
     else kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre
       (Va pmC cb) (Va pmU ub) (Yw pmV0 v0b) (Yw pmV1 v1b) ((b,tb)::mid) post
def q96 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=> false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 v0a v1a _ _ _ _ suf =>
   if kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre preC preU preV0 preV1 [] suf then true
   else q96 c ws hasUp onSurv (Va preC ca) (Va preU ua) (Yw preV0 v0a) (Yw preV1 v1a) ((a,ta)::pre) suf
def w6 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,_,PList.nil=> false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo _ _ ca ua a0 v0a v1a postC postU postV0 postV1 suf =>
   let hit :=
     if V0 ta 1||V0 ta 2 then false
     else
       let w:=Vv a c.all1v
       let wt:=if V0 ta 3 then 2 else 0
       let uw:=V9 ca alo
       let rC:=Va preC postC
       let rU:=Va preU postU
       let rV0:=Yw preV0 postV0
       let rV1:=Yw preV1 postV1
       (V0 (Va rC ca) c.lok &&
        (V0 (Va rU uw) c.lok||z3 c (Yw rV1 v1a)) &&
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (pToList suf))) ||
       (V0 ta 0&&V0 (Va rU ca) c.lok &&
        qb c (Yw rV0 v0a) (qi c.m0 (Vv a0 c.m0all)) &&
        qj c.all1v ws w&&onSurv ((w,0)::(a,0)::qx pre (pToList suf)))
   if hit then true
   else w6 c ws onSurv (Va preC ca) (Va preU ua) (Yw preV0 v0a) (Yw preV1 v1a) ((a,ta)::pre) suf
def kc (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
   (a ta alo ahi nahi ca a0 v1a:Nat) (pre:List (Nat × Nat)) :
   Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil=> false
 | pmC,pmU,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 _ v1b postC postU _ postV1 post =>
   let rC:=Va pmC postC
   let rV1:=Yw pmV1 postV1
   let missU:=Vv c.lok (Va pmU postU)
   let rest:=qx pre (qx mid (pToList post))
   let orHit :=
     if V0 ta 2||V0 tb 2 then false
     else
       let w:=Va a b
       let cw:=Vv (Va alo blo) (Va ahi bhi)
       let v1w:=yg c.sh1 c.m1 c.m12 w
       let ta':=if V0 ta 3 then 1 else 0
       let tb':=if V0 tb 3 then 1 else 0
       if hasUp then
         let okA:=V0 (V9 missU alo) 0
         let okB:=V0 (V9 missU blo) 0
         (V0 (Va rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
         (!(V0 ta 1)&&V0 (Va (Va rC ca) cw) c.lok&&(okA||z3 c (Yw (Yw rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
         (!(V0 tb 1)&&V0 (Va (Va rC cb) cw) c.lok&&(okB||z3 c (Yw (Yw rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest)) ||
         (!(V0 ta 1)&&!(V0 tb 1)&&qb c totV0 (qi c.m0 (Va a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))
       else
         (V0 (Va rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
         (!(V0 ta 1)&&V0 (Va (Va rC ca) cw) c.lok&&z3 c (Yw (Yw rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
         (!(V0 tb 1)&&V0 (Va (Va rC cb) cw) c.lok&&z3 c (Yw (Yw rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest))
   if orHit then true
   else
     let andHit :=
       if V0 ta 1||V0 tb 1 then false
       else
         let w:=V9 a b
         let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
         let cw:=Vv (V9 alo blo) (V9 ahi bhi)
         let v1w:=yg c.sh1 c.m1 c.m12 w
         if hasUp then
           let okA:=V0 (V9 missU nahi) 0
           let okB:=V0 (V9 missU nbhi) 0
           (V0 (Va rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
           (V0 ta 0&&V0 (Va (Va rC ca) cw) c.lok&&(okA||z3 c (Yw (Yw rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
           (V0 tb 0&&V0 (Va (Va rC cb) cw) c.lok&&(okB||z3 c (Yw (Yw rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest)) ||
           (V0 ta 0&&V0 tb 0&&qb c totV0 (qi c.m0 (V9 a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::ws))
         else
           (V0 (Va rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
           (V0 ta 0&&V0 (Va (Va rC ca) cw) c.lok&&z3 c (Yw (Yw rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
           (V0 tb 0&&V0 (Va (Va rC cb) cw) c.lok&&z3 c (Yw (Yw rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest))
     if andHit then true
     else kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre
       (Va pmC cb) (Va pmU ub) (Yw pmV1 v1b) ((b,tb)::mid) post
def q94 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool) :
   Nat->Nat->Nat->List (Nat × Nat)->PList->Bool
 | _,_,_,_,PList.nil=> false
 | preC,preU,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 _ v1a _ _ _ _ suf =>
   if kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre preC preU preV1 [] suf then true
   else q94 c ws hasUp totV0 onSurv (Va preC ca) (Va preU ua) (Yw preV1 v1a) ((a,ta)::pre) suf
def w5 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=> false
 | preC,pre,PList.cons a ta _ _ _ ca _ _ _ _ postC _ _ _ suf =>
   let hit :=
     !(V0 ta 1)&&!(V0 ta 2) &&
     (let w:=Vv a c.all1v;let wt:=if V0 ta 3 then 2 else 0;
      qj c.all1v ws w &&
      ((V0 (Va (Va preC postC) ca) c.lok&&onSurv ((w,wt)::qx pre (pToList suf))) ||
       (V0 ta 0&&onSurv ((w,0)::ws))))
   if hit then true
   else w5 c ws onSurv (Va preC ca) ((a,ta)::pre) suf
def k9 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta alo ahi ca:Nat) (pre:List (Nat × Nat)):Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=> false
 | pmC,mid,PList.cons b tb blo bhi _ cb _ _ _ _ postC _ _ _ post =>
   let rC:=Va pmC postC
   let rest:=qx pre (qx mid (pToList post))
   let orHit :=
     !(V0 ta 2)&&!(V0 tb 2) &&
     (let w:=Va a b
      let cw:=Vv (Va alo blo) (Va ahi bhi)
      let ta':=if V0 ta 3 then 1 else 0
      let tb':=if V0 tb 3 then 1 else 0
      qj c.all1v ws w &&
      ((V0 (Va rC cw) c.lok&&onSurv ((w,0)::rest)) ||
       (!(V0 ta 1)&&V0 (Va (Va rC ca) cw) c.lok&&onSurv ((w,0)::(a,ta')::rest)) ||
       (!(V0 tb 1)&&V0 (Va (Va rC cb) cw) c.lok&&onSurv ((w,0)::(b,tb')::rest)) ||
       (!(V0 ta 1)&&!(V0 tb 1)&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))))
   if orHit then true
   else
     let andHit :=
       !(V0 ta 1)&&!(V0 tb 1) &&
       (let w:=V9 a b
        let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
        let cw:=Vv (V9 alo blo) (V9 ahi bhi)
        qj c.all1v ws w &&
        ((V0 (Va rC cw) c.lok&&onSurv ((w,wt)::rest)) ||
         (V0 ta 0&&V0 (Va (Va rC ca) cw) c.lok&&onSurv ((w,wt)::(a,0)::rest)) ||
         (V0 tb 0&&V0 (Va (Va rC cb) cw) c.lok&&onSurv ((w,wt)::(b,0)::rest)) ||
         (V0 ta 0&&V0 tb 0&&onSurv ((w,0)::ws))))
     if andHit then true
     else k9 c ws onSurv a ta alo ahi ca pre (Va pmC cb) ((b,tb)::mid) post
def q92 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool) :
   Nat->List (Nat × Nat)->PList->Bool
 | _,_,PList.nil=> false
 | preC,pre,PList.cons a ta alo ahi _ ca _ _ _ _ _ _ _ _ suf =>
   if k9 c ws onSurv a ta alo ahi ca pre preC [] suf then true
   else q92 c ws onSurv (Va preC ca) ((a,ta)::pre) suf
def j6 (c:Cfg) (ws:List (Nat × Nat)):Bool :=
 match ws with
 | [(a,_)]=> V0 (Vv a c.all1v) c.goalv
 | [(a,_),(b,_)]=> V0 (Va a b) c.goalv||V0 (V9 a b) c.goalv
 | _=> false
def scanAll (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool):Bool :=
 if V0 s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Vl (Yw s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let hasUp:=V0 totU c.lok
   match slack with
   | 0=> hasUp&&q98 c ws onSurv 0 0 [] pl
   | 1 =>
     let hasSym1:=z3 c totV1
     if hasSym1 then w7 c ws onSurv 0 0 [] pl||q96 c ws hasUp onSurv 0 0 0 0 [] pl
     else hasUp&&js c ws onSurv 0 0 [] pl
   | 2=> w6 c ws onSurv 0 0 0 0 [] pl||q94 c ws hasUp totV0 onSurv 0 0 0 [] pl
   | _=> w5 c ws onSurv 0 [] pl||q92 c ws onSurv 0 [] pl
def scanInline (c:Cfg) (s:Nat) (ws:List (Nat × Nat)):Bool :=
 if V0 s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Vl (Yw s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let hasUp:=V0 totU c.lok
   match slack with
   | 0=> hasUp&&q98 c ws (fun _=> true) 0 0 [] pl
   | 1 =>
     let hasSym1:=z3 c totV1
     if hasSym1 then w7 c ws (fun _=> true) 0 0 [] pl||q96 c ws hasUp (fun _=> true) 0 0 0 0 [] pl
     else hasUp&&q26 c ws 0 0 pl
   | 2=> w6 c ws (fun _=> true) 0 0 0 0 [] pl||q94 c ws hasUp totV0 (fun _=> true) 0 0 0 [] pl
   | _=> w5 c ws (fun _=> true) 0 [] pl||q92 c ws (fun _=> true) 0 [] pl
def q42 (pid:Nat):Nat->Nat->Nat × Nat
 | 0,j=> (0,j)
 | fuel+1,j =>
   let t:=Nat.div (Nat.mul (Yw j 1) j) 2
   if V2 t pid then q42 pid fuel (Yw j 1)
   else (Vl pid (Nat.div (Nat.mul j (Vl j 1)) 2),j)
def jw:Nat->List (Nat × Nat)->Nat × Nat
 | _,[]=> (0,0)
 | 0,a::_=> a
 | k+1,_::rest=> jw k rest
def q38:Nat->List (Nat × Nat)->List (Nat × Nat)
 | _,[]=> []
 | 0,_::rest=> rest
 | k+1,a::rest=> a::q38 k rest
def q203 (all1v code:Nat) (ws:List (Nat × Nat)):List (Nat × Nat) :=
 if V2 code 32 then
   zm (Vl code 1) fun c =>
   zm (Vj c 1) fun i =>
   let save:=V0 (V9 c 1) 1
   let (a,ta):=jw i ws
   let wt:=if V0 ta 3 then 2 else 0
   zm (Vv a all1v) fun w =>
   let r:=q38 i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   zm (Vl code 33) fun rem =>
   let kb:=V0 (V9 rem 1) 1
   let ka:=V0 (V9 (Vj rem 1) 1) 1
   let conj:=V0 (V9 (Vj rem 2) 1) 1
   let (i,j):=q42 (Vj rem 3) 16 1
   let (a,ta):=jw i ws
   let (b,tb):=jw j ws
   let r:=q38 i (q38 j ws)
   if conj then
     let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
     zm (V9 a b) fun w =>
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (w,wt)::r2
   else
     zm (Va a b) fun w =>
     let r1:=if kb then (b,if V0 tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if V0 ta 3 then 1 else 0)::r1 else r1
     (w,0)::r2
def q120 (all1v:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (Nat × Nat)
 | 0,_,_=> xs
 | d+1,s,j =>
   zm (q192 (PT s) j) fun e =>
   zm (V9 e 1023) fun code =>
   if V0 code 0 then xs
   else zm (V9 (Vj e 10) 8191) fun pidx =>
     q203 all1v code (q120 all1v xs PT d (Yw s 1) pidx)
def Rgen (all1v cap:Nat) (xs:List (Nat × Nat)) (PT:Nat->Nat) (s j:Nat):List (Nat × Nat) :=
 q120 all1v xs PT (Vl cap s) s j
def findAut2 (shTT salt:Nat) (g0:List (Nat × Nat × Nat × Nat))
   (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:List (Nat × Nat)):Bool :=
 let ztt:=q72 shTT zs
 zm (q75 salt ztt) fun h0 =>
 zm (q85 NN FL HT s h0) fun j0 =>
 if !(V0 j0 999999)&&jk ztt (Rtt s j0) then true
 else
   let ztt1:=wx g0 ztt
   zm (q75 salt ztt1) fun h1 =>
   zm (q85 NN FL HT s h1) fun j1 =>
   !(V0 j1 999999)&&jk ztt1 (Rtt s j1)
def vm (salt:Nat) (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat):List (List (Nat × Nat × Nat × Nat))->List (Nat × Nat)->Bool
 | [],ztt =>
   zm (q75 salt ztt) fun h =>
   zm (q85 NN FL HT s h) fun j =>
   !(V0 j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt =>
   zm (q75 salt ztt) fun h =>
   zm (q85 NN FL HT s h) fun j =>
   if !(V0 j 999999)&&jk ztt (Rtt s j) then true
   else vm salt Rtt NN FL HT s rest (wx g ztt)
def findAutPath (shTT salt:Nat) (path:List (List (Nat × Nat × Nat × Nat)))
   (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:List (Nat × Nat)):Bool :=
 vm salt Rtt NN FL HT s path (q72 shTT zs)
def findAutGen (shTT salt:Nat) (gens:List (List (Nat × Nat × Nat × Nat)))
   (aut:Nat->List (Nat × Nat × Nat × Nat))
   (Rtt:Nat->Nat->List (Nat × Nat)) (NN FL HT PT:Nat->Nat)
   (s:Nat) (zs:List (Nat × Nat)):Bool :=
 let zsc:=q186 gens (q72 shTT zs)
 zm (q75 salt zsc) fun h =>
 zm (q85 NN FL HT s h) fun j =>
 if V0 j 999999 then false
 else
   zm (Vj (q192 (PT s) j) 23) fun aidx =>
   jk zsc (wx (aut aidx) (Rtt s j))
def bar (cfg:Cfg) (findFn:Nat->List (Nat × Nat)->Bool) (R:Nat->Nat->List (Nat × Nat)):Nat->Nat->Bool
 | 0,i=> match R 0 i with
   | [(w,_)]=> !(V0 w cfg.goalv)
   | _=> true
 | s+1,i =>
   let ws:=R (Yw s 1) i
   !(scanAll cfg s ws fun zs =>
       !(findFn s zs)&&(V0 s 0||scanInline cfg (Vl s 1) zs))
def span (f:Nat->Bool):Nat->Nat->Bool
 | 0,_=> true
 | n+1,i=> f i&&span f n (Yw i 1)
def q1 (n r:Nat):Fin n->Bool:=fun i=> r.testBit i.val
def q146 {n:Nat} (x:Fin n->Bool):Nat :=
 (Jv n).foldr (fun i acc=> if x i then acc|||(1 <<< i.val) else acc) 0
lemma qp {m:Nat} (hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero=> contradiction
 | succ k=> simp [Vt]
lemma z7 {x m:Nat} (h:x.testBit m=true) :
   (x / 2 ^ m) % 2=1:=by
 rw [Vo] at h
 exact of_decide_eq_true h
lemma z5 {x m:Nat} (h:x.testBit m=false) :
   (x / 2 ^ m) % 2=0:=by
 rw [Vo] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat} (h:x.testBit m=true) : 2 ^ m<=x:=by
 have h1:=z7 h
 have h2 : 1<=x / 2 ^ m:=by generalize x / 2 ^ m=q at h1 ⊢;omega
 have h3:=Nat.mul_le_mul_right (2 ^ m) h2
 have h4:=Nat.div_mul_le_self x (2 ^ m)
 omega
lemma vz {y m:Nat} (h:y.testBit m=false) :
   y % 2 ^ (m+1) < 2 ^ m:=by
 have h0:(y / 2 ^ m) % 2=0:=z5 h
 have h1:y % 2 ^ (m+1) / 2 ^ m=(y / 2 ^ m) % 2:=by
   rw [Vi,Nat.mod_mul_right_div_self]
 have h2:y % 2 ^ (m+1) / 2 ^ m=0:=by rw [h1,h0]
 exact (Nat.div_eq_zero_iff.1 h2).resolve_left (Nat.ne_of_gt (n2P m))
lemma vk {y m:Nat} (h:y.testBit m=false) (k:Nat) :
   (y+2 ^ m).testBit k=if k=m then true else y.testBit k:=by
 by_cases hkm:k=m
 . subst hkm
   have h0:=z5 h
   rw [Vo,Yx _ (n2P k)]
   simp;omega
 . simp only [hkm,↓reduceIte]
   by_cases hlt:k < m
   . have hdv : 2 ^ m=2 ^ k*2 ^ (m - k):=by
       rw [← Vg,Yz (le_of_lt hlt)]
     have hge : 1<=m - k:=by omega
     have hev : 2 ^ (m - k) % 2=0:=by
       obtain ⟨q,hq⟩:=V7 hge
       rw [hq,Vi];omega
     rw [Vo,Vo,hdv,
         Vf (2 ^ k),Yy _ _ (n2P k)]
     have:(y / 2 ^ k+2 ^ (m - k)) % 2=(y / 2 ^ k) % 2:=by omega
     rw [this]
   . have hge:m+1<=k:=by omega
     have hrem:y % 2 ^ (m+1)+2 ^ m < 2 ^ (m+1):=by
       have hltm:=vz h
       have hpw : 2 ^ (m+1)=2 ^ m*2:=Vi 2 m
       omega
     have hdiv1:(y+2 ^ m) / 2 ^ (m+1)=y / 2 ^ (m+1):=by
       have hd:y=2 ^ (m+1)*(y / 2 ^ (m+1))+y % 2 ^ (m+1) :=
         (V4 y (2 ^ (m+1))).symm
       conv_lhs=> rw [hd,nAA]
       rw [Ve (n2P (m+1)),V6 hrem,nAZ]
     have hpow : 2 ^ k=2 ^ (m+1)*2 ^ (k - (m+1)):=by
       rw [← Vg,Yz hge]
     rw [Vo,Vo,hpow,
         ← V5,← V5,hdiv1]
lemma qs {y m:Nat} (h:y.testBit m=false) :
   y+2 ^ m=y^^^2 ^ m:=by
 apply nEQ;intro k
 rw [vk h,nTX,Vu]
 by_cases hkm:k=m
 . subst hkm;simp [h]
 . simp [hkm,Ne.symm hkm]
lemma jl {n:Nat} (x:Fin n->Bool) (k:Nat) :
   (q146 x).testBit k=if h:k < n then x ⟨k,h⟩ else false:=by
 have hgen:∀ (l:List (Fin n)),l.Nodup ->
     (l.foldr (fun i acc=> if x i then acc|||(1 <<< i.val) else acc) 0).testBit k =
     if h:k < n then (if ⟨k,h⟩ ∈ l then x ⟨k,h⟩ else false) else false:=by
   intro l hnd
   induction l with
   | nil=> simp
   | cons a t ih =>
     obtain ⟨hat,hndt⟩:=List.nodup_cons.1 hnd
     simp only [lFC]
     have iht:=ih hndt
     by_cases hxa:x a=true
     . simp only [hxa,↓reduceIte,nTO,Vs,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases heq:(⟨k,hk⟩:Fin n)=a
         . subst heq;simp [hxa]
         . have hne:k≠a.val:=fun e=> heq (Fin.ext e)
           have h0:(decide (a.val<=k)&&(1:Nat).testBit (k - a.val))=false:=by
             cases hle:decide (a.val<=k)
             . simp
             . have hle':a.val<=k:=of_decide_eq_true hle
               simp [qp (by omega:k - a.val≠0)]
           simp [heq,h0]
       . have hne:a.val < k:=by omega
         simp [hk,qp (by omega:k - a.val≠0)]
     . simp only [hxa,bFT,↓reduceIte,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases heq:(⟨k,hk⟩:Fin n)=a
         . rw [heq];simp [hat,hxa]
         . simp [heq]
       . simp [hk]
 have h:=hgen (Jv n) (List.nodup_finRange n)
 simpa [q146,Yk] using h
lemma q178 {n:Nat} (x:Fin n->Bool):q146 x < 2 ^ n:=by
 apply Vb
 intro k hk
 rw [jl]
 simp [show ¬ k < n by omega]
lemma q57 {n:Nat} (x:Fin n->Bool):q1 n (q146 x)=x:=by
 funext i
 simp [q1,jl,i.isLt]
def encL {n:Nat} (rows:List Nat) (f:BFn n):Nat :=
 rows.foldr (fun r acc=> acc*2+if f (q1 n r) then 1 else 0) 0
def encTT (n:Nat) (f:BFn n):Nat:=encL (Yr (2 ^ n)) f
lemma z8 {n:Nat} (rows:List Nat) (f:BFn n) (i:Nat) :
   (encL rows f).testBit i=match rows[i]? with | some r=> f (q1 n r) | none=> false:=by
 induction rows generalizing i with
 | nil=> simp [encL]
 | cons r rest ih =>
   have hcons:encL (r::rest) f=encL rest f*2+if f (q1 n r) then 1 else 0:=rfl
   rw [hcons]
   cases i with
   | zero =>
     cases h:f (q1 n r) <;> simp [h,Nat.testBit_zero]
   | succ k =>
     rw [Vt]
     have hd:(encL rest f*2+if f (q1 n r) then 1 else 0) / 2=encL rest f:=by
       cases h:f (q1 n r) <;> simp only [h,↓reduceIte,bFT] <;> omega
     rw [hd]
     exact ih k
lemma q39 {n:Nat} (rows:List Nat):encL (n:=n) rows (fun _=> false)=0:=by
 apply nEQ;intro i
 rw [z8];cases rows[i]? <;> simp
lemma q177 {n:Nat} (rows:List Nat):encL (n:=n) rows (fun _=> true)=2 ^ rows.length - 1:=by
 apply nEQ;intro i
 rw [z8,nTB]
 by_cases hi:i < rows.length
 . rw [Y3 hi];simp [hi]
 . rw [Y4 (by omega)];simp [hi]
lemma q160 {n:Nat} (rows:List Nat) (f:BFn n) :
   encL rows (invF f)=Vv (encL rows f) (2 ^ rows.length - 1):=by
 apply nEQ;intro i
 rw [nXO,nTX,z8,z8,nTB]
 by_cases hi:i < rows.length
 . rw [Y3 hi];simp [hi,invF]
 . rw [Y4 (by omega)];simp [hi]
lemma q143 {n:Nat} (rows:List Nat) (f g:BFn n) :
   encL rows (meetF f g)=V9 (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLA,nTA,z8,z8,z8]
 cases rows[i]? <;> simp [meetF]
lemma q144 {n:Nat} (rows:List Nat) (f g:BFn n) :
   encL rows (joinF f g)=Va (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLO,nTO,z8,z8,z8]
 cases rows[i]? <;> simp [joinF]
lemma vr {n:Nat} (f:BFn n) (r:Nat) :
   (encTT n f).testBit r=if r < 2 ^ n then f (q1 n r) else false:=by
 unfold encTT;rw [z8]
 by_cases hr:r < 2 ^ n
 . rw [Y3 (by simp [hr])];simp [hr]
 . rw [Y4 (by simp;omega)];simp [hr]
lemma yc {n:Nat}:Jg (encTT n):=by
 intro f g h
 funext x
 have h1:=congrArg (fun m=> m.testBit (q146 x)) h
 rw [vr,vr] at h1
 simp only [q178 x,↓reduceIte,q57] at h1
 exact h1
lemma q116 {n:Nat} (pre:List Nat) (f:BFn n) :
   Vj (encL (pre++Yr (2 ^ n)) f) pre.length=encTT n f:=by
 apply nEQ;intro i
 change ((encL (pre++Yr (2 ^ n)) f) >>> pre.length).testBit i=(encTT n f).testBit i
 rw [Nat.shiftRight_eq_div_pow,Vn,z8,vr]
 rw [Y1 (by omega),Nat.add_sub_cancel]
 by_cases hi:i < 2 ^ n
 . rw [Y3 (by simp [hi])];simp [hi]
 . rw [Y4 (by simp;omega)];simp [hi]
lemma q89 {n:Nat} (pre:List Nat) :
   Jg (encL (n:=n) (pre++Yr (2 ^ n))):=by
 intro f g h
 apply yc
 rw [← q116 pre f,← q116 pre g,h]
def yh {n:Nat} (i j:Fin n) (x:Fin n->Bool):Fin n->Bool :=
 fun k=> x (if k=i then j else if k=j then i else k)
lemma q104 {n:Nat} (i j:Fin n) (x:Fin n->Bool) :
   yh i j (yh i j x)=x:=by
 funext k;unfold yh
 by_cases h1:k=i
 . rw [h1];by_cases h2:j=i <;> simp [h2]
 . by_cases h2:k=j
   . rw [h2];simp [Ne.symm h1]
   . simp [h1,h2]
def yu (i j r:Nat):Nat :=
 let bi:=r.testBit i
 let bj:=r.testBit j
 if bi==bj then r else Vv r (Va (1 <<< i) (1 <<< j))
lemma q162 {n i j r:Nat} (hi:i < n) (hj:j < n) (hr:r < 2 ^ n) :
   yu i j r < 2 ^ n:=by
 unfold yu;dsimp only
 split
 . exact hr
 . apply Vb
   intro k hk
   rw [nXO,nTX,nLO,nTO,
       Vs,Vs]
   have hr0:r.testBit k=false:=Vp (lt_of_lt_of_le hr (Vh (by omega) hk))
   simp [hr0,qp (by omega:k - i≠0),qp (by omega:k - j≠0)]
lemma z9 {n i j r:Nat} (hi:i < n) (hj:j < n) :
   q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,hj⟩ (q1 n r):=by
 funext k
 simp only [q1,yh,yu]
 by_cases heq:r.testBit i=r.testBit j
 . simp only [heq,beq_self_eq_true,↓reduceIte]
   by_cases hki:k=⟨i,hi⟩
   . rw [hki];simp [heq]
   . by_cases hkj:k=⟨j,hj⟩
     . rw [hkj];split <;> simp [heq]
     . simp [hki,hkj]
 . have hbeq:(r.testBit i==r.testBit j)=false:=beq_false_of_ne heq
   simp only [hbeq,bFT,↓reduceIte,nXO,nTX,nLO,
     nTO,Vs]
   by_cases hki:k=⟨i,hi⟩
   . subst hki
     simp only [↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Vr]
     cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
   . by_cases hkj:k=⟨j,hj⟩
     . subst hkj
       simp only [hki,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Vr]
       cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
     . have h1:k.val≠i:=fun e=> hki (Fin.ext e)
       have h2:k.val≠j:=fun e=> hkj (Fin.ext e)
       have hb:∀ m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val - m))=false:=by
         intro m hne
         cases hle:decide (m<=k.val)
         . simp
         . have hle':m<=k.val:=of_decide_eq_true hle
           simp [qp (by omega:k.val - m≠0)]
       simp [hki,hkj,hb i h1,hb j h2]
def w9 (n i j:Nat):Nat × Nat × Nat × Nat :=
 let d:=2 ^ j - 2 ^ i
 let N:=2 ^ n
 let m01:=(Yr N).foldr (fun x acc=> acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let m10:=(Yr N).foldr (fun x acc=> acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let mEq:=(Yr N).foldr (fun x acc=> acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,m01,m10,mEq)
lemma jx (N:Nat) (P:Nat->Bool) (r:Nat) :
   ((Yr N).foldr (fun x acc=> acc*2+if P x then 1 else 0) 0).testBit r =
   if r < N then P r else false:=by
 have hgen:∀ (l:List Nat) (r:Nat),
     (l.foldr (fun x acc=> acc*2+if P x then 1 else 0) 0).testBit r =
     match l[r]? with | some x=> P x | none=> false:=by
   intro l
   induction l with
   | nil=> intro r;simp
   | cons a t ih =>
     intro r;simp only [lFC]
     cases r with
     | zero=> cases h:P a <;> simp [h,Nat.testBit_zero]
     | succ k =>
       rw [Vt]
       have hd:((t.foldr (fun x acc=> acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0) / 2
           = t.foldr (fun x acc=> acc*2+if P x then 1 else 0) 0:=by
         cases P a <;> simp only [↓reduceIte,bFT] <;> omega
       rw [hd];exact ih k
 rw [hgen]
 by_cases hr:r < N
 . rw [Y3 (by simp [hr])];simp [hr]
 . rw [Y4 (by simp;omega)];simp [hr]
lemma j3 {n i j:Nat} (hij:i < j) (hjn:j < n) (g:BFn n) :
   q76 (w9 n i j) (encTT n g) =
     encTT n (fun x=> g (yh ⟨i,by omega⟩ ⟨j,hjn⟩ x)):=by
 have hi:i < n:=by omega
 have hpow : 2 ^ i < 2 ^ j:=Nat.pow_lt_pow_right (by omega) hij
 have hsub_bit:∀ x m,x.testBit m=true->x - 2 ^ m+2 ^ m=x/\(x - 2 ^ m).testBit m=false:=by
   intro x m hm
   have hle : 2 ^ m<=x:=zg hm
   refine ⟨Vm hle,?_⟩
   rw [Vo]
   have hd:(x - 2 ^ m) / 2 ^ m=x / 2 ^ m - 1:=by
     have h1:x=(x - 2 ^ m)+2 ^ m:=(Vm hle).symm
     have h2:((x - 2 ^ m)+2 ^ m) / 2 ^ m=(x - 2 ^ m) / 2 ^ m+1 :=
       Yx (x - 2 ^ m) (n2P m)
     rw [← h1] at h2;rw [h2];simp
   have hm1:=z7 hm
   rw [hd];simp;generalize x / 2 ^ m=q at hm1 ⊢;omega
 have hsw_val:∀ (a b:Nat),a < b->b < n->∀ x < 2 ^ n,
     (x.testBit a=false->x.testBit b=true->x - (2 ^ b - 2 ^ a)=yu a b x) /\
     (x.testBit a=true->x.testBit b=false->x+(2 ^ b - 2 ^ a)=yu a b x):=by
   intro a b hab hbn x _
   have hpa : 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by omega) hab
   have hsh:∀ (m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k - m))=decide (m=k):=by
     intro m k
     by_cases hmk:m=k
     . subst hmk;simp
     . cases hle:decide (m<=k)
       . simp [hmk]
       . have hle':m<=k:=of_decide_eq_true hle
         simp [hmk,qp (by omega:k - m≠0)]
   constructor
   . intro ha0 hb1
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x b hb1
     have hsub_a0:(x - 2 ^ b).testBit a=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z=> z.testBit a) h2
       rw [nTX,Vu,ha0] at htb
       have hba:b≠a:=by omega
       simp [hba] at htb;exact htb
     have h2:x - (2 ^ b - 2 ^ a)=(x - 2 ^ b)+2 ^ a:=by
       conv_lhs=> rw [← hsub_eq]
       rw [Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ b)^^^2 ^ b:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ b)+2 ^ a=(x - 2 ^ b)^^^2 ^ a:=qs hsub_a0
     unfold yu;dsimp only
     simp only [ha0,hb1]
     change ((x - 2 ^ b)+2 ^ a).testBit k=(Vv x (Va (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs=> rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,Vs,Vs,Vu,
         Vu,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
   . intro ha1 hb0
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x a ha1
     have hsub_b0:(x - 2 ^ a).testBit b=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z=> z.testBit b) h2
       rw [nTX,Vu,hb0] at htb
       have hab':a≠b:=by omega
       simp [hab'] at htb;exact htb
     have h2:x+(2 ^ b - 2 ^ a)=(x - 2 ^ a)+2 ^ b:=by
       conv_lhs=> rw [← hsub_eq]
       rw [nAA,Yz (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ a)^^^2 ^ a:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ a)+2 ^ b=(x - 2 ^ a)^^^2 ^ b:=qs hsub_b0
     unfold yu;dsimp only
     simp only [ha1,hb0]
     change ((x - 2 ^ a)+2 ^ b).testBit k=(Vv x (Va (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs=> rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,Vs,Vs,Vu,
         Vu,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
 have hodd_ji:(2 ^ (j - i) - 1) % 2=1:=by
   have hge : 1<=j - i:=by omega
   have hev : 2 ^ (j - i) % 2=0:=by
     obtain ⟨m,hm⟩:=V7 hge
     rw [hm,Vi];omega
   have hpos : 2<=2 ^ (j - i):=by
     have:=Vh (by omega : 0 < 2) hge;simpa using this
   omega
 have hflip_add_i:∀ r,(r+(2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r
   have hdv : 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Vg,Yz (le_of_lt hij)]
   have h1:(r+(2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i+(2 ^ (j - i) - 1):=by
     rw [hdv,Vf,Yy _ _ (n2P i)]
   rw [Vo,Vo,h1]
   generalize r / 2 ^ i=q;generalize 2 ^ (j - i) - 1=c at hodd_ji ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hflip_sub_i:∀ r,2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r hle
   have hdv : 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Vg,Yz (le_of_lt hij)]
   have h1:(r - (2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i - (2 ^ (j - i) - 1):=by
     have h2:r=(r - (2 ^ j - 2 ^ i))+(2 ^ j - 2 ^ i):=(Vm hle).symm
     have h3:((r - (2 ^ j - 2 ^ i))+2 ^ i*(2 ^ (j - i) - 1)) / 2 ^ i
         = (r - (2 ^ j - 2 ^ i)) / 2 ^ i+(2 ^ (j - i) - 1):=by
       rw [Vf (2 ^ i),Yy _ _ (n2P i)]
     rw [← hdv,← h2] at h3;rw [h3,Nat.add_sub_cancel]
   have hle_div : 2 ^ (j - i) - 1<=r / 2 ^ i:=by
     rw [hdv] at hle
     exact (Nat.le_div_iff_mul_le (n2P i)).2 (by rw [Vf];exact hle)
   rw [Vo,Vo,h1]
   generalize r / 2 ^ i=q at hle_div ⊢;generalize 2 ^ (j - i) - 1=c at hodd_ji hle_div ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hshl_tb:∀ (x d k:Nat),(Nat.shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k - d)):=by
   intro x d k
   change (x <<< d).testBit k=_
   rw [Vs]
 apply nEQ
 intro r
 unfold q76 w9
 simp only [nLO,nLA,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,
   nTO,nTA,Vn,hshl_tb,
   jx,vr]
 by_cases hr:r < 2 ^ n
 . simp only [hr,↓reduceIte]
   have hsw:=hsw_val i j hij hjn r hr
   cases hri:r.testBit i <;> cases hrj:r.testBit j
   ·
     have h00_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h00_eq]
     have hmid:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hsub_j : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
       intro hle
       have h1:(r - (2 ^ j - 2 ^ i))+2 ^ j=r+2 ^ i:=by omega
       have hle_div : 1<=r / 2 ^ j:=by
         have hne0:r / 2 ^ j≠0:=by
           intro hz
           have hlt:r < 2 ^ j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (n2P j))
           have hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ i:=by omega
           have hbi:(r - (2 ^ j - 2 ^ i)).testBit i=false:=Vp hlt2
           have:=hsub_i hle;rw [hbi] at this;cases this
         generalize r / 2 ^ j=q at hne0 ⊢;omega
       have hsub_div:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=r / 2 ^ j - 1:=by
         have h2:(r+2 ^ i) / 2 ^ j=r / 2 ^ j:=by
           have hrem:r % 2 ^ j+2 ^ i < 2 ^ j:=by
             have hm0:(r % 2 ^ j).testBit i=false:=by rw [Vq];simp [hij,hri]
             have hlt1:r % 2 ^ j < 2 ^ j:=Vd r (n2P j)
             apply Vb;intro k hk
             rw [vk hm0]
             have hne:k≠i:=by omega
             simp only [hne,↓reduceIte]
             exact Vp (lt_of_lt_of_le hlt1 (Vh (by omega) hk))
           have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(V4 r (2 ^ j)).symm
           conv_lhs=> rw [hdiv,nAA]
           rw [Ve (n2P j),V6 hrem,nAZ]
         have h3:((r - (2 ^ j - 2 ^ i))+2 ^ j) / 2 ^ j=(r - (2 ^ j - 2 ^ i)) / 2 ^ j+1 :=
           Yx _ (n2P j)
         rw [h1,h2] at h3;omega
       have hrj0:=z5 hrj
       rw [Vo,hsub_div];simp
       generalize r / 2 ^ j=q at hle_div hrj0 ⊢;omega
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_j hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
   ·
     have hle_j : 2 ^ j<=r:=zg hrj
     have hle : 2 ^ j - 2 ^ i<=r:=le_trans (Nat.sub_le _ _) hle_j
     have hsw_eq:r - (2 ^ j - 2 ^ i)=yu i j r:=hsw.1 hri hrj
     have hsw_lt:r - (2 ^ j - 2 ^ i) < 2 ^ n:=by omega
     have hsw_i:(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r - (2 ^ j - 2 ^ i)).testBit j=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have hmid_i:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_i]
     rw [hterm1]
     simp [hle,hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have hsw_eq:r+(2 ^ j - 2 ^ i)=yu i j r:=hsw.2 hri hrj
     have hsw_lt:r+(2 ^ j - 2 ^ i) < 2 ^ n:=by rw [hsw_eq];exact q162 hi hjn hr
     have hsw_i:(r+(2 ^ j - 2 ^ i)).testBit i=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r+(2 ^ j - 2 ^ i)).testBit j=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm2]
     simp [hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have h11_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h11_eq]
     have hmid_j:(r+(2 ^ j - 2 ^ i)).testBit j=false:=by
       have hle_i : 2 ^ i<=r:=zg hri
       have hsub_rem:(r - 2 ^ i) / 2 ^ j=r / 2 ^ j:=by
         have hm1:(r % 2 ^ j).testBit i=true:=by rw [Vq];simp [hij,hri]
         have hmod_i : 2 ^ i<=r % 2 ^ j:=zg hm1
         have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(V4 r (2 ^ j)).symm
         have hsub:r - 2 ^ i=2 ^ j*(r / 2 ^ j)+(r % 2 ^ j - 2 ^ i):=by omega
         have hlt:r % 2 ^ j - 2 ^ i < 2 ^ j:=lt_of_le_of_lt (Nat.sub_le _ _) (Vd r (n2P j))
         rw [hsub,Ve (n2P j),V6 hlt,nAZ]
       have h1:r+(2 ^ j - 2 ^ i)=(r - 2 ^ i)+2 ^ j:=by omega
       rw [Vo,h1,Yx _ (n2P j),hsub_rem]
       have hr1:=z7 hrj
       simp;omega
     have hsub_i : 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_j]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle : 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
 ·
   have hge1 : ¬ (r+(2 ^ j - 2 ^ i) < 2 ^ n):=by omega
   simp only [hr,hge1,↓reduceIte,Bool.and_false,Bool.false_or]
   by_cases hle : 2 ^ j - 2 ^ i<=r
   . by_cases hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ n
     . have hsub_j:(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
         have hge_q : 2 ^ (n - j) - 1<=(r - (2 ^ j - 2 ^ i)) / 2 ^ j:=by
           have h1 : 2 ^ j*(2 ^ (n - j) - 1)=2 ^ n - 2 ^ j:=by
             rw [Nat.mul_sub,Nat.mul_one,← Vg,Yz (le_of_lt hjn)]
           have h2 : 2 ^ n - 2 ^ j<=r - (2 ^ j - 2 ^ i) :=
             le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega : 2 ^ n<=r) _)
           exact (Nat.le_div_iff_mul_le (n2P j)).2 (by rw [Vf,h1];exact h2)
         have hlt_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j < 2 ^ (n - j):=by
           have h1 : 2 ^ n=2 ^ j*2 ^ (n - j):=by
             rw [← Vg,Yz (le_of_lt hjn)]
           exact (Nat.div_lt_iff_lt_mul (n2P j)).2 (by rw [Vf,← h1];exact hlt2)
         have heq_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=2 ^ (n - j) - 1:=by omega
         rw [Vo,heq_q]
         have hge1' : 1<=n - j:=by omega
         have hev : 2 ^ (n - j) % 2=0:=by
           obtain ⟨m,hm⟩:=V7 hge1'
           rw [hm,Vi];omega
         have hpos : 2<=2 ^ (n - j):=by
           have:=Vh (by omega : 0 < 2) hge1';simpa using this
         simp;omega
       simp [hle,hlt2,hsub_j]
     . simp [hle,hlt2]
   . simp [hle]
def q163 (n:Nat) (ps:List (Nat × Nat)):List (Nat × Nat × Nat × Nat) :=
 ps.map fun p=> w9 n p.1 p.2
def kq (n:Nat) (ps:List (Nat × Nat)):Bool :=
 ps.all fun p=> decide (p.1 < p.2)&&decide (p.2 < n)
def zc {n:Nat}:List (Nat × Nat)->(Fin n->Bool)->(Fin n->Bool)
 | [],x=> x
 | (i,j)::rest,x =>
   if h:i < n/\j < n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
   else zc rest x
lemma wv {n:Nat} (ps:List (Nat × Nat)) (x:Fin n->Bool) :
   zc ps.reverse (zc ps x)=x:=by
 have hcomp:∀ (a b:List (Nat × Nat)) (y:Fin n->Bool),
     zc (a++b) y=zc a (zc b y):=by
   intro a;induction a with
   | nil=> intro b y;rfl
   | cons p t ih =>
     intro b y;rcases p with ⟨i,j⟩
     simp only [lCA,zc];split <;> rw [ih]
 induction ps generalizing x with
 | nil=> rfl
 | cons p t ih =>
   rcases p with ⟨i,j⟩
   simp only [lRC,hcomp,zc]
   split
   . rename_i h
     rw [q104,ih]
   . exact ih x
lemma jm {n:Nat} (ps:List (Nat × Nat)) (hv:kq n ps=true) (g:BFn n) :
   ym (q163 n ps) (encTT n g)=encTT n (fun x=> g (zc ps x)):=by
 induction ps generalizing g with
 | nil=> rfl
 | cons p rest ih =>
   rcases p with ⟨i,j⟩
   simp only [kq,List.all_cons,bAT,decide_eq_true_eq] at hv
   obtain ⟨⟨hij,hjn⟩,hrest⟩:=hv
   change ym (w9 n i j::q163 n rest) (encTT n g)=_
   simp only [ym]
   rw [j3 hij hjn g,ih hrest]
   congr 1;funext x
   have hlt:i < n/\j < n:=by omega
   simp only [zc]
   split
   . rfl
   . contradiction
def vh {n:Nat} (f:BFn n) (sws:List (Nat × Nat × Nat × Nat)):Prop :=
 ∃ π:(Fin n->Bool)->(Fin n->Bool),
   Jf π/\(∀ x,f (π x)=f x) /\
   ∀ g:BFn n,ym sws (encTT n g)=encTT n (fun x=> g (π x))
lemma kw {n:Nat} (f:BFn n) (ps:List (Nat × Nat))
   (hv:kq n ps=true)
   (hfix:ym (q163 n ps) (encTT n f)=encTT n f) :
   vh f (q163 n ps):=by
 refine ⟨zc ps,?_,?_,fun g=> jm ps hv g⟩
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
lemma q138 {n:Nat} (f:BFn n):vh f [] :=
 ⟨id,Jh,fun _=> rfl,fun _=> rfl⟩
lemma wp {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
   (π:(Fin n->Bool)->(Fin n->Bool)) (hbij:Jf π) (hfix:∀ x,f (π x)=f x)
   (h:TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s ws) :
   TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s
     (ws.map fun p=> ((fun x=> p.1 (π x)),p.2)):=by
 let φ:BFn n->BFn n:=fun g x=> g (π x)
 have hφ:Jg φ:=by
   intro g1 g2 heq;funext y
   obtain ⟨x,rfl⟩:=hbij.2 y
   exact congrFun heq x
 exact @TagRun.map (BFn n) (BFn n) φ hφ
   invF meetF joinF (fun _=> false) (fun _=> true) f
   invF meetF joinF (fun _=> false) (fun _=> true) f
   rfl rfl (funext hfix) (fun _=> rfl) (fun _ _=> rfl) (fun _ _=> rfl) s ws h
def z6 (x i:Nat):Nat:=(x / 64 ^ i) % 64
lemma q185 (i:Nat) : 64 ^ i=2 ^ (6*i):=by
 rw [show (64:Nat)=2 ^ 6 by decide,← Nat.pow_mul]
lemma qo (x i k:Nat) :
   (z6 x i).testBit k=if k < 6 then x.testBit (6*i+k) else false:=by
 unfold z6
 rw [q185,show (64:Nat)=2 ^ 6 by decide,Vq,Vn]
 by_cases hk:k < 6
 . simp [hk,nAC]
 . simp [hk]
lemma wg {x y:Nat} (h:∀ i,z6 x i=z6 y i):x=y:=by
 apply nEQ;intro k
 have h1:=congrArg (fun z=> z.testBit (k % 6)) (h (k / 6))
 have hm:k % 6 < 6:=Vd k (by decide)
 rw [qo,qo] at h1
 simp only [hm,↓reduceIte,V4] at h1
 exact h1
lemma z1 (x i:Nat):z6 (x / 64) i=z6 x (i+1):=by
 unfold z6
 rw [V5,Vi,Vf (64 ^ i) 64]
lemma q24:∀ {x y:Nat},(∀ i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h
 induction hn:x+y using Vk generalizing x y with
 | _ n ih =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   by_cases hq:x / 64+y / 64 < x+y
   . have hdiv:y / 64<=x / 64 :=
       ih (x / 64+y / 64) (by omega) (fun i=> by rw [z1,z1];exact h (i+1)) rfl
     omega
   . omega
lemma q25 {x y:Nat} (h:∀ j,z6 x j+z6 y j < 64) (i:Nat) :
   z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero =>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih =>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
   rw [← z1,hdiv,← z1,← z1]
   exact ih (fun j=> by rw [z1,z1];exact h (j+1))
lemma q188 {x y:Nat} (h:∀ j,z6 y j<=z6 x j) (i:Nat) :
   z6 (x - y) i=z6 x i - z6 y i:=by
 induction i generalizing x y with
 | zero =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have hle:y<=x:=q24 h
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have hle:y<=x:=q24 h
   have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
   rw [← z1,hdiv,← z1,← z1]
   exact ih (fun j=> by rw [z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (V9 x y) i=V9 (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTA]
lemma wb (x y i:Nat):z6 (Va x y) i=Va (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLO,nLO,nTO,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTO]
lemma q110 (x y i:Nat):z6 (Vv x y) i=Vv (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nXO,nXO,nTX,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTX]
def qe (m val:Nat):Nat :=
 match m with
 | 0=> 0
 | m'+1=> val+64*qe m' val
lemma v0 (m val i:Nat) (hv:val < 64) :
   z6 (qe m val) i=if i < m then val else 0:=by
 induction m generalizing i with
 | zero=> simp [qe,z6]
 | succ m ih =>
   cases i with
   | zero=> simp only [qe,z6,Nat.pow_zero,Nat.div_one,Vw,↓reduceIte];omega
   | succ k =>
     rw [← z1]
     have hd:qe (m+1) val / 64=qe m val:=by simp only [qe];omega
     rw [hd,ih k]
     by_cases h:k < m <;> simp [h,show k+1 < m+1 ↔ k < m by omega]
def v6 (a b c d e f:Bool):Nat :=
 let nd:=!d;let ne:=!e;let nf:=!f
 (if nd&&b then 1 else 0)+(if nd&&c then 1 else 0) +
 (if a&&ne then 1 else 0)+(if a&&nf then 1 else 0) -
 (if (a&&nd)&&((b||c)&&(ne||nf)) then 1 else 0)
def zq (a b c d e f:Bool):Nat :=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma q122:v6 true true true false false false=3:=by decide
lemma yr:∀ a b c d e f:Bool,v6 a b c d e f<=3:=by decide
lemma q52:∀ a b c d e f:Bool,zq a b c d e f<=3:=by decide
lemma k7:∀ a b c d e f:Bool,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀ a b c d e f:Bool,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
   v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool,
   v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
   zq (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=w4 a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=kl (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_or]
 omega
lemma je (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bool) :
   zq (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=kl a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=w4 (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_and]
 omega
lemma wc (w s m i:Nat) :
   z6 (V9 (Vj w s) (qe m 1)) i =
     if i < m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
     simp only [Vw,↓reduceIte,nAZ,Vr,bATR]
     change (w >>> s).testBit (6*i)=_
     rw [nTS,nAC s (6*i)]
     cases h:w.testBit (6*i+s) <;> simp [h]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     cases w.testBit (6*i+s) <;> simp [qp (by omega:k'+1≠0)]
 . simp [hi,nLA]
lemma yy (m w0 i:Nat) :
   z6 (qi (qe m 1) w0) i =
     if i < m then
       v6 (w0.testBit (6*i)) (w0.testBit (6*i+1)) (w0.testBit (6*i+2))
               (w0.testBit (6*i+3)) (w0.testBit (6*i+4)) (w0.testBit (6*i+5))
     else 0:=by
 unfold qi
 simp only [v5]
 have hbit:∀ s j,z6 (V9 (Vj w0 s) (qe m 1)) j =
     if j < m then (if w0.testBit (6*j+s) then 1 else 0) else 0:=fun s j=> wc w0 s m j
 have hbit0:∀ j,z6 (V9 w0 (qe m 1)) j =
     if j < m then (if w0.testBit (6*j) then 1 else 0) else 0:=fun j=> by
   have:=hbit 0 j;simpa using this
 have hxor:∀ s j,z6 (Vv (qe m 1) (V9 (Vj w0 s) (qe m 1))) j =
     if j < m then (if !(w0.testBit (6*j+s)) then 1 else 0) else 0:=by
   intro s j
   rw [q110,v0 m 1 j (by decide),hbit s j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte];cases w0.testBit (6*j+s) <;> decide
   . simp [hj]
 set a:=V9 w0 (qe m 1)
 set b:=V9 (Vj w0 1) (qe m 1)
 set c:=V9 (Vj w0 2) (qe m 1)
 set nd:=Vv (qe m 1) (V9 (Vj w0 3) (qe m 1))
 set ne:=Vv (qe m 1) (V9 (Vj w0 4) (qe m 1))
 set nf:=Vv (qe m 1) (V9 (Vj w0 5) (qe m 1))
 have h_and_b:∀ bx by_:Bool,
     V9 (if bx then 1 else 0) (if by_ then 1 else 0)=if bx&&by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have h_or_b:∀ bx by_:Bool,
     Va (if bx then 1 else 0) (if by_ then 1 else 0)=if bx||by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have hL:∀ j,z6 (V9 nd b) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+1) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 1 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL2:∀ j,z6 (V9 nd c) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+2) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 2 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL3:∀ j,z6 (V9 a ne) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+4)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 4 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL4:∀ j,z6 (V9 a nf) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+5)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 5 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hSub:∀ j,z6 (V9 (V9 a nd) (V9 (Va b c) (Va ne nf))) j =
     if j < m then (if (w0.testBit (6*j)&&!(w0.testBit (6*j+3))) &&
       ((w0.testBit (6*j+1)||w0.testBit (6*j+2)) &&
        (!(w0.testBit (6*j+4))||!(w0.testBit (6*j+5)))) then 1 else 0) else 0:=by
   intro j
   rw [v9 (V9 a nd),v9 a nd,v9 (Va b c),wb b c,wb ne nf,
       hbit0 j,hxor 3 j,hbit 1 j,hbit 2 j,hxor 4 j,hxor 5 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,h_and_b,h_or_b]
   . simp [hj]
 have hSum1:∀ j,z6 (Yw (V9 nd b) (V9 nd c)) j =
     z6 (V9 nd b) j+z6 (V9 nd c) j:=fun j =>
   q25 (fun l=> by rw [hL l,hL2 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSum2:∀ j,z6 (Yw (V9 a ne) (V9 a nf)) j =
     z6 (V9 a ne) j+z6 (V9 a nf) j:=fun j =>
   q25 (fun l=> by rw [hL3 l,hL4 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSumAll:∀ j,z6 (Yw (Yw (V9 nd b) (V9 nd c)) (Yw (V9 a ne) (V9 a nf))) j =
     z6 (V9 nd b) j+z6 (V9 nd c) j+(z6 (V9 a ne) j+z6 (V9 a nf) j):=by
   intro j
   have hlt:∀ l,z6 (Yw (V9 nd b) (V9 nd c)) l+z6 (Yw (V9 a ne) (V9 a nf)) l < 64:=by
     intro l;rw [hSum1 l,hSum2 l,hL l,hL2 l,hL3 l,hL4 l]
     by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> split <;> split <;> omega
   change z6 (_+_) j=_
   rw [q25 hlt j,hSum1 j,hSum2 j]
 have hSubLe:∀ j,z6 (V9 (V9 a nd) (V9 (Va b c) (Va ne nf))) j <=
     z6 (Yw (Yw (V9 nd b) (V9 nd c)) (Yw (V9 a ne) (V9 a nf))) j:=by
   intro j;rw [hSumAll j,hSub j,hL j,hL2 j,hL3 j,hL4 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte]
     cases w0.testBit (6*j) <;> cases w0.testBit (6*j+1) <;> cases w0.testBit (6*j+2) <;>
       cases w0.testBit (6*j+3) <;> cases w0.testBit (6*j+4) <;> cases w0.testBit (6*j+5) <;> decide
   . simp [hj]
 change z6 (_ - _) i=_
 rw [q188 hSubLe i,hSumAll i,hSub i,hL i,hL2 i,hL3 i,hL4 i]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte,v6]
   omega
 . simp [hi]
lemma q51:∀ v1 v2:Nat,v1<=3->v2<=3 ->
   let u:=Va v1 v2
   let hi:=V9 u 2
   Va hi (Va (Va (V9 v1 (Vj v1 1)) (V9 v2 (Vj v2 1)))
                       (V9 (V9 u 1) (Vv 1 (Vj hi 1))))=max v1 v2:=by
 intro v1 v2 h1 h2
 interval_cases v1 <;> interval_cases v2 <;> decide
lemma ya {v:Nat} (hv:∀ j,z6 v j<=3) (i:Nat) :
   z6 (V9 v (Vj v 1)) i=V9 (z6 v i) (Vj (z6 v i) 1):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo]
 by_cases hk:k < 6
 . simp only [hk,↓reduceIte,nTA]
   change (v.testBit (6*i+k)&&(v >>> 1).testBit (6*i+k)) =
     (v.testBit (6*i+k)&&((z6 v i) >>> 1).testBit k)
   rw [nTS,nTS,qo]
   by_cases hk5:k < 5
   . have hk1 : 1+k < 6:=by omega
     simp only [hk1,↓reduceIte]
     have : 1+(6*i+k)=6*i+(1+k):=by omega
     rw [this]
   . have hk_eq:k=5:=by omega
     subst hk_eq
     have hvi:z6 v i < 4:=by have:=hv i;omega
     have htb5:(z6 v i).testBit 5=false:=Vp (lt_of_lt_of_le hvi (by decide))
     rw [qo] at htb5
     simp only [show 5 < 6 by decide,↓reduceIte] at htb5
     simp [htb5]
 . simp [hk]
lemma jv {hi:Nat} (hhi:∀ j,z6 hi j=0\/z6 hi j=2) (i:Nat) :
   z6 (V9 (Vj hi 1) (qe m 1)) i =
     if i < m then Vj (z6 hi i) 1 else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
     simp only [Vw,↓reduceIte,nAZ,Vr,bATR]
     change (hi >>> 1).testBit (6*i)=((z6 hi i) >>> 1).testBit 0
     rw [nTS,nTS,qo]
     simp [nAC]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     rcases hhi i with h0 | h2
     . rw [h0];simp
     . rw [h2];change false=((2 >>> 1:Nat).testBit (k'+1));simp [qp (by omega:k'+1≠0)]
 . simp [hm,nLA]
lemma kh (sh1 m w i:Nat) :
   z6 (yg sh1 (qe m 1) (qe m 2) w) i =
     if i < m then
       zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2))
               (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5))
     else 0:=by
 unfold yg
 simp only [v5]
 set w0:=Vj w sh1
 have hw0:∀ k,w0.testBit k=w.testBit (sh1+k):=fun k=> by
   change (w >>> sh1).testBit k=_;rw [nTS,nAC]
 set a:=V9 w0 (qe m 1)
 set b:=V9 (Vj w0 1) (qe m 1)
 set c:=V9 (Vj w0 2) (qe m 1)
 set d:=V9 (Vj w0 3) (qe m 1)
 set e:=V9 (Vj w0 4) (qe m 1)
 set f:=V9 (Vj w0 5) (qe m 1)
 set nd:=Vv (qe m 1) d
 set ne:=Vv (qe m 1) e
 set nf:=Vv (qe m 1) f
 set na:=Vv (qe m 1) a
 set nb:=Vv (qe m 1) b
 set nc:=Vv (qe m 1) c
 set v1:=Vl (Yw (Yw (V9 nd b) (V9 nd c)) (Yw (V9 a ne) (V9 a nf)))
                   (V9 (V9 a nd) (V9 (Va b c) (Va ne nf)))
 set v2:=Vl (Yw (Yw (V9 d nb) (V9 d nc)) (Yw (V9 na e) (V9 na f)))
                   (V9 (V9 na d) (V9 (Va nb nc) (Va e f)))
 have hv1_eq:v1=qi (qe m 1) w0:=by
   unfold qi;simp only [v5];rfl
 have hv1:∀ j,z6 v1 j=if j < m then
     v6 (w0.testBit (6*j)) (w0.testBit (6*j+1)) (w0.testBit (6*j+2))
             (w0.testBit (6*j+3)) (w0.testBit (6*j+4)) (w0.testBit (6*j+5)) else 0:=by
   intro j;rw [hv1_eq,yy]
 have hv2_eq:v2=qi (qe m 1) (Vv w0 (2 ^ (6*m) - 1)):=by
   have hbit_inv:∀ s,s < 6->V9 (Vj (Vv w0 (2 ^ (6*m) - 1)) s) (qe m 1) =
       Vv (qe m 1) (V9 (Vj w0 s) (qe m 1)):=by
     intro s hs
     apply wg;intro j
     rw [wc,q110,v0 m 1 j (by decide),wc]
     by_cases hj:j < m
     . have hlt : 6*j+s < 6*m:=by omega
       simp only [hj,↓reduceIte,nXO,nTX,nTB,hlt,decide_true]
       cases w0.testBit (6*j+s) <;> decide
     . simp [hj]
   have hbit_inv0:V9 (Vv w0 (2 ^ (6*m) - 1)) (qe m 1) =
       Vv (qe m 1) (V9 w0 (qe m 1)):=by
     have:=hbit_inv 0 (by decide);simpa using this
   have hxor_inv:∀ x,Vv (qe m 1) (Vv (qe m 1) x)=x:=by
     intro x;apply nEQ;intro k
     rw [nXO,nXO,nTX,nTX]
     cases (qe m 1).testBit k <;> cases x.testBit k <;> decide
   unfold qi;simp only [v5]
   rw [hbit_inv0,hbit_inv 1 (by decide),hbit_inv 2 (by decide),
       hbit_inv 3 (by decide),hbit_inv 4 (by decide),hbit_inv 5 (by decide),
       hxor_inv,hxor_inv,hxor_inv]
 have hv2:∀ j,z6 v2 j=if j < m then
     v6 (!(w0.testBit (6*j))) (!(w0.testBit (6*j+1))) (!(w0.testBit (6*j+2)))
             (!(w0.testBit (6*j+3))) (!(w0.testBit (6*j+4))) (!(w0.testBit (6*j+5))) else 0:=by
   intro j;rw [hv2_eq,yy]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,nXO,nTX,nTB]
     simp only [show 6*j < 6*m by omega,show 6*j+1 < 6*m by omega,
       show 6*j+2 < 6*m by omega,show 6*j+3 < 6*m by omega,
       show 6*j+4 < 6*m by omega,show 6*j+5 < 6*m by omega,
       decide_true,bBT]
   . simp [hj]
 have hv1_le3:∀ j,z6 v1 j<=3:=fun j=> by
   rw [hv1 j];split;exact yr _ _ _ _ _ _;omega
 have hv2_le3:∀ j,z6 v2 j<=3:=fun j=> by
   rw [hv2 j];split;exact yr _ _ _ _ _ _;omega
 set u:=Va v1 v2
 set hi:=V9 u (qe m 2)
 have hhi_lane:∀ j,z6 hi j=if j < m then V9 (Va (z6 v1 j) (z6 v2 j)) 2 else 0:=by
   intro j;rw [v9,wb,v0 m 2 j (by decide)]
   by_cases hj:j < m <;> simp [hj,nLA]
 have hhi02:∀ j,z6 hi j=0\/z6 hi j=2:=by
   intro j;rw [hhi_lane j]
   split
   . have h1:=hv1_le3 j;have h2:=hv2_le3 j
     generalize z6 v1 j=x at h1;generalize z6 v2 j=y at h2
     interval_cases x <;> interval_cases y <;> decide
   . left;rfl
 have hlast:z6 (V9 (V9 u (qe m 1)) (Vv (qe m 1) (Vj hi 1))) i =
     if i < m then V9 (V9 (Va (z6 v1 i) (z6 v2 i)) 1) (Vv 1 (Vj (z6 hi i) 1)) else 0:=by
   have hrew:V9 (V9 u (qe m 1)) (Vv (qe m 1) (Vj hi 1)) =
       V9 (V9 u (qe m 1)) (Vv (qe m 1) (V9 (Vj hi 1) (qe m 1))):=by
     apply nEQ;intro k
     simp only [nLA,nXO,nTA,nTX]
     cases (qe m 1).testBit k <;> simp
   rw [hrew,v9,v9,wb,q110,v0 m 1 i (by decide),
       jv (m:=m) hhi02 i]
   by_cases hm:i < m <;> simp [hm,nLA]
 rw [wb,wb,wb,ya hv1_le3 i,
     ya hv2_le3 i,hlast,hhi_lane i]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   have hmain:=q51 (z6 v1 i) (z6 v2 i) (hv1_le3 i) (hv2_le3 i)
   simp only at hmain
   rw [hmain,hv1 i,hv2 i]
   simp only [hm,↓reduceIte,hw0,zq]
   have ha1:sh1+(6*i+1)=sh1+6*i+1:=by omega
   have ha2:sh1+(6*i+2)=sh1+6*i+2:=by omega
   have ha3:sh1+(6*i+3)=sh1+6*i+3:=by omega
   have ha4:sh1+(6*i+4)=sh1+6*i+4:=by omega
   have ha5:sh1+(6*i+5)=sh1+6*i+5:=by omega
   rw [ha1,ha2,ha3,ha4,ha5]
 . simp only [hm,↓reduceIte,hv1 i,hv2 i];decide
lemma q47 {α:Type} (f : α->Nat) (m:Nat)
   (hf:∀ x i,z6 (f x) i<=(if i < m then 3 else 0))
   (xs:List α) (hlen:xs.length<=11) (i:Nat) :
   z6 (xs.foldr (fun x acc=> Yw (f x) acc) 0) i=(xs.map fun x=> z6 (f x) i).sum /\
   (xs.map fun x=> z6 (f x) i).sum<=if i < m then 3*xs.length else 0:=by
 induction xs generalizing i with
 | nil=> simp [z6]
 | cons a t ih =>
   simp only [lLC] at hlen
   have ih_all:∀ j,z6 (t.foldr (fun x acc=> Yw (f x) acc) 0) j =
       (t.map fun x=> z6 (f x) j).sum /\
       (t.map fun x=> z6 (f x) j).sum<=if j < m then 3*t.length else 0 :=
     fun j=> ih (by omega) j
   have hlt:∀ j,z6 (f a) j+z6 (t.foldr (fun x acc=> Yw (f x) acc) 0) j < 64:=by
     intro j
     have h1:=hf a j
     have ⟨h2,h3⟩:=ih_all j
     rw [h2]
     by_cases hj:j < m <;> simp only [hj,↓reduceIte] at h1 h3 <;> omega
   simp only [lFC,lMC,Ys,lLC]
   have hadd:=q25 hlt i
   have hfa:=hf a i
   have ⟨h2,h3⟩:=ih_all i
   refine ⟨?_,?_⟩
   . change z6 (_+_) i=_;rw [hadd,h2]
   . by_cases hi:i < m <;> simp only [hi,↓reduceIte] at hfa h3 ⊢ <;> omega
lemma ky (S m:Nat)
   (hS_bound:∀ i,z6 S i<=if i < m then 33 else 0)
   (hS_ge3:∀ i < m,3<=z6 S i) :
   V0 (V9 (Yw S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw [V1]
 apply wg;intro i
 have hlt:∀ j,z6 S j+z6 (qe m 29) j < 64:=by
   intro j;rw [v0 m 29 j (by decide)]
   have hb:=hS_bound j
   by_cases hj:j < m <;> simp only [hj,↓reduceIte] at hb ⊢ <;> omega
 rw [v9]
 change V9 (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i
 rw [q25 hlt i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   have hb:=hS_bound i;simp only [hi,↓reduceIte] at hb
   have hge:=hS_ge3 i hi
   have h1 : 32<=z6 S i+29:=by omega
   have h2:z6 S i+29 < 64:=by omega
   generalize z6 S i+29=v at h1 h2
   interval_cases v <;> decide
 . simp [hi,nLA]
def j5 (rp:Nat):Nat->Nat->List Nat
 | 0,_=> []
 | m+1,idx=> V9 (Vj rp (Nat.mul 7 idx)) 127::j5 rp m (Yw idx 1)
lemma q32 (rp m idx:Nat):(j5 rp m idx).length=m:=by
 induction m generalizing idx with
 | zero=> rfl
 | succ m ih=> simp [j5,ih]
def q106 (rp shTT:Nat):List Nat:=j5 rp shTT 0
def allRows (n rp shTT:Nat):List Nat:=q106 rp shTT++Yr (2 ^ n)
lemma jj (rp shTT:Nat):(q106 rp shTT).length=shTT :=
 q32 rp shTT 0
lemma zl (n rp shTT:Nat):(allRows n rp shTT).length=shTT+2 ^ n:=by
 simp [allRows,jj]
structure CfgOk (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Prop where
 sh0_eq:c.sh0=2*c.k
 sh0_le:c.sh0<=c.sh1
 sh1_le:c.sh1<=c.shTT
 p0_dvd:(c.sh1 - c.sh0) % 6=0
 p1_dvd:(c.shTT - c.sh1) % 6=0
 all1v_eq:c.all1v=2 ^ (c.shTT+2 ^ n) - 1
 goalv_eq:c.goalv=encL (allRows n rp c.shTT) f
 lok_eq:c.lok=2 ^ c.k - 1
 m0all_eq:c.m0all=2 ^ (6*((c.sh1 - c.sh0) / 6)) - 1
 m0_eq:c.m0=qe ((c.sh1 - c.sh0) / 6) 1
 a29_0_eq:c.a29_0=qe ((c.sh1 - c.sh0) / 6) 29
 b5_0_eq:c.b5_0=qe ((c.sh1 - c.sh0) / 6) 32
 m1_eq:c.m1=qe ((c.shTT - c.sh1) / 6) 1
 m12_eq:c.m12=qe ((c.shTT - c.sh1) / 6) 2
 a29_1_eq:c.a29_1=qe ((c.shTT - c.sh1) / 6) 29
 b5_1_eq:c.b5_1=qe ((c.shTT - c.sh1) / 6) 32
 cov_ok:∀ i < c.k,
   f (q1 n ((allRows n rp c.shTT).getD i 0))=false /\
   f (q1 n ((allRows n rp c.shTT).getD (c.k+i) 0))=true
 p0_ok:∀ i < (c.sh1 - c.sh0) / 6,
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i+1) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i+2) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i+3) 0))=false /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i+4) 0))=false /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh0+6*i+5) 0))=false
 p1_ok:∀ i < (c.shTT - c.sh1) / 6,
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i+1) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i+2) 0))=true /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i+3) 0))=false /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i+4) 0))=false /\
   f (q1 n ((allRows n rp c.shTT).getD (c.sh1+6*i+5) 0))=false
def w3 (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Bool :=
 let np0:=(c.sh1 - c.sh0) / 6
 let np1:=(c.shTT - c.sh1) / 6
 V0 c.sh0 (2*c.k) &&
 V2 c.sh0 c.sh1 &&
 V2 c.sh1 c.shTT &&
 V0 ((c.sh1 - c.sh0) % 6) 0 &&
 V0 ((c.shTT - c.sh1) % 6) 0 &&
 V0 c.all1v (2 ^ (c.shTT+2 ^ n) - 1) &&
 V0 c.goalv (encL (allRows n rp c.shTT) f) &&
 V0 c.lok (2 ^ c.k - 1) &&
 V0 c.m0all (2 ^ (6*np0) - 1) &&
 V0 c.m0 (qe np0 1) &&
 V0 c.a29_0 (qe np0 29) &&
 V0 c.b5_0 (qe np0 32) &&
 V0 c.m1 (qe np1 1) &&
 V0 c.m12 (qe np1 2) &&
 V0 c.a29_1 (qe np1 29) &&
 V0 c.b5_1 (qe np1 32) &&
 V0 (V9 c.goalv c.lok) 0 &&
 V0 (V9 (Vj c.goalv c.k) c.lok) c.lok &&
 V0 (V9 (Vj c.goalv c.sh0) c.m0all) (qe np0 7) &&
 V0 (V9 (Vj c.goalv c.sh1) (2 ^ (6*np1) - 1)) (qe np1 7)
lemma qm {n:Nat} (rows:List Nat) (f:BFn n) {idx:Nat} (h:idx < rows.length) :
   (encL rows f).testBit idx=f (q1 n (rows.getD idx 0)):=by
 rw [z8,Y3 h,Jz _ _ h]
lemma jn (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg)
   (h:w3 n f rp c=true):CfgOk n f rp c:=by
 unfold w3 at h
 simp only [bAT,V1,V3] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh0,h01⟩,h1t⟩,hp0d⟩,hp1d⟩,hall1⟩,hgoal⟩,hlok⟩,hm0all⟩,
   hm0⟩,ha29_0⟩,hb5_0⟩,hm1⟩,hm12⟩,ha29_1⟩,hb5_1⟩,hcov0⟩,hcov1⟩,hp0m⟩,hp1m⟩
 have hlen:(allRows n rp c.shTT).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hbit_goal:∀ idx < c.shTT,c.goalv.testBit idx=f (q1 n ((allRows n rp c.shTT).getD idx 0)):=by
   intro idx hidx
   rw [hgoal,qm _ _ (by rw [hlen];exact Nat.lt_add_right (2 ^ n) hidx)]
 have hlane7:∀ (sh m:Nat),sh+6*m<=c.shTT ->
     V9 (Vj c.goalv sh) (2 ^ (6*m) - 1)=qe m 7 ->
     ∀ i < m,
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i) 0))=true /\
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+1) 0))=true /\
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+2) 0))=true /\
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+3) 0))=false /\
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+4) 0))=false /\
       f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+5) 0))=false:=by
   intro sh m hbound heq i hi
   have htb:∀ off < 6,f (q1 n ((allRows n rp c.shTT).getD (sh+6*i+off) 0))=(7:Nat).testBit off:=by
     intro off hoff
     have h1:=congrArg (fun z=> z6 z i) heq
     rw [v0 m 7 i (by decide)] at h1
     simp only [hi,↓reduceIte] at h1
     have h2:=congrArg (fun z=> z.testBit off) h1
     rw [qo] at h2
     simp only [hoff,↓reduceIte,nLA,nTA,nTB,
       show 6*i+off < 6*m by omega,decide_true,bATR] at h2
     change (c.goalv >>> sh).testBit (6*i+off)=_ at h2
     rw [nTS,← nAA] at h2
     rw [← hbit_goal (sh+6*i+off) (by omega)]
     exact h2
   exact ⟨by simpa using htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
          htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)⟩
 refine ⟨hsh0,h01,h1t,hp0d,hp1d,hall1,hgoal,hlok,hm0all,hm0,ha29_0,hb5_0,hm1,hm12,ha29_1,hb5_1,?_,?_,?_⟩
 . intro i hi
   constructor
   . have h1:=congrArg (fun z=> z.testBit i) hcov0
     rw [nLA,nTA,hlok,nTB,nZT] at h1
     simp only [hi,decide_true,bATR] at h1
     rw [← hbit_goal i (by omega)];exact h1
   . have h1:=congrArg (fun z=> z.testBit i) hcov1
     rw [nLA,nTA,hlok,nTB] at h1
     simp only [hi,decide_true,bATR] at h1
     change (c.goalv >>> c.k).testBit i=true at h1
     rw [nTS] at h1
     rw [← hbit_goal (c.k+i) (by omega)];exact h1
 . apply hlane7 c.sh0 ((c.sh1 - c.sh0) / 6) (by omega)
   rw [← hm0all];exact hp0m
 . apply hlane7 c.sh1 ((c.shTT - c.sh1) / 6) (by omega) hp1m
def AllTagsLe3 {α:Type} (ws:List (α × Nat)):Prop:=∀ p ∈ ws,p.2<=3
lemma AllTagsLe3.perm {α:Type} {xs ys:List (α × Nat)} (hp:xs.Perm ys)
   (h:AllTagsLe3 xs):AllTagsLe3 ys :=
 fun p hm=> h p (hp.symm.subset hm)
lemma TagRun.inv_zero {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
   {ws:List (α × Nat)} (h:TagRun inv meet join zero one goal 0 ws) :
   ∃ tg,ws=[(goal,tg)]:=by
 generalize hs:(0:Nat)=s at h
 induction h with
 | done tg=> exact ⟨tg,rfl⟩
 | perm hp _ ih =>
   obtain ⟨tg,rfl⟩:=ih hs
   exact ⟨tg,List.perm_singleton.1 hp.symm⟩
 | uNot _ _ _ _ _ _ _ _ _=> cases hs
 | bOr _ _ _ _ _ _ _ _ _ _ _ _=> cases hs
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _=> cases hs
lemma TagRun.inv_succ {α:Type} {inv : α->α} {meet join : α->α->α} {zero one goal : α}
   {s:Nat} {ws:List (α × Nat)} (h:TagRun inv meet join zero one goal (s+1) ws) :
   (∃ a ta r save,ws.Perm ((a,ta)::r) /\
     ta≠1/\ta≠2/\(ta=3->save=false) /\
     inv a≠zero/\inv a≠one/\inv a≠a/\(∀ x ∈ r,x.1≠inv a) /\
     TagRun inv meet join zero one goal s ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
     ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false) /\
     join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀ x ∈ r,x.1≠join a b) /\
     TagRun inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
     ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false) /\
     meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀ x ∈ r,x.1≠meet a b) /\
     TagRun inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize hs:s+1=s' at h
 induction h with
 | done _=> cases hs
 | perm hp _ ih =>
   rcases ih hs with ⟨a,ta,r,save,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩
   . exact Vx ⟨a,ta,r,save,hp.symm.trans hp',rest⟩
   . exact Vy (Vx ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
   . exact Vy (Vy ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
 | @uNot s0 a ta r save h1 h2 h3 h4 h5 h6 h7 hsub _ =>
   cases hs
   exact Vx ⟨a,ta,r,save,lPR _,h1,h2,h3,h4,h5,h6,h7,hsub⟩
 | @bOr s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
   cases hs
   exact Vy (Vx ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
 | @bAnd s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
   cases hs
   exact Vy (Vy ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
lemma q68 {α:Type} {ws:List α} {a : α} {r:List α} (hp:ws.Perm (a::r)) :
   ∃ pre suf,ws=pre++a::suf/\r.Perm (pre++suf):=by
 have hmem:a ∈ ws:=hp.symm.subset (by simp)
 obtain ⟨pre,suf,hws⟩:=Js hmem
 refine ⟨pre,suf,hws,?_⟩
 rw [hws] at hp
 exact (List.perm_cons a).1 (hp.symm.trans lPM)
lemma q67 {α:Type} {ws:List α} {a b : α} {r:List α} (hp:ws.Perm (a::b::r)) :
   (∃ pre mid suf,ws=pre++a::mid++b::suf/\r.Perm (pre++mid++suf)) \/
   (∃ pre mid suf,ws=pre++b::mid++a::suf/\r.Perm (pre++mid++suf)):=by
 obtain ⟨p1,s1,hws,hbr⟩:=q68 hp
 have hmem:b ∈ p1++s1:=hbr.subset (by simp)
 rcases List.mem_append.1 hmem with hbp | hbs
 . obtain ⟨pre,mid,hp1⟩:=Js hbp
   right
   refine ⟨pre,mid,s1,by rw [hws,hp1,lAA,lCA],?_⟩
   rw [hp1,lAA] at hbr
   have hmid:(pre++b::(mid++s1)).Perm (b::(pre++(mid++s1))):=lPM
   have h1:=(List.perm_cons b).1 (hbr.trans hmid)
   simpa [lAA] using h1
 . obtain ⟨mid,suf,hs1⟩:=Js hbs
   left
   refine ⟨p1,mid,suf,by simp [hws,hs1,lAA],?_⟩
   rw [hs1] at hbr
   have hmid:((p1++mid)++b::suf).Perm (b::((p1++mid)++suf)):=lPM
   rw [← lAA] at hbr
   exact (List.perm_cons b).1 (hbr.trans hmid)
lemma z4 {α:Type} (k:Bool) (a : α) (r:List α) (x : α) :
   x ∈ qk k a r ↔ (k=true/\x=a)\/x ∈ r:=by
 cases k <;> simp [qk]
lemma yd {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
   (h:TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s ws)
   (u v:Fin n->Bool) (hu:f u=false) (hv:f v=true) :
   ∃ p ∈ ws,p.1 u≠p.1 v:=by
 induction h with
 | done tg=> exact ⟨(f,tg),by simp,by simp [hu,hv]⟩
 | perm hp _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   exact ⟨p,hp.subset hm,hne⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . exact ⟨(a,ta),by simp,fun e=> hne (by dsimp only at e;simp [invF,e])⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . exact ⟨p,by simp [hm3],hne⟩
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb=> hne (by dsimp only at hb;simp [joinF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,hne⟩
       . exact ⟨p,by simp [hm4],hne⟩
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb=> hne (by dsimp only at hb;simp [meetF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,hne⟩
       . exact ⟨p,by simp [hm4],hne⟩
lemma zk {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
   {ka kb:Bool} {u v:Fin n->Bool}
   (h:∃ p ∈ (joinF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [joinF,J4,bOT] at hu hv
   rcases hv with hva | hvb
   . exact ⟨(a,ta),by simp,hu.1,hva⟩
   . exact ⟨(b,tb),by simp,hu.2,hvb⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma za {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:List (BFn n × Nat)}
   {ka kb:Bool} {u v:Fin n->Bool}
   (h:∃ p ∈ (meetF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true) :
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [meetF,Bool.and_eq_false_iff,bAT] at hu hv
   rcases hu with hua | hub
   . exact ⟨(a,ta),by simp,hua,hv.1⟩
   . exact ⟨(b,tb),by simp,hub,hv.2⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma qf {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
   (h:TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s ws)
   (hlen:ws.length=s+1) :
   ∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true:=by
 induction h with
 | done tg=> intro u v hu hv;exact ⟨(f,tg),by simp,hu,hv⟩
 | perm hp _ ih =>
   intro u v hu hv
   obtain ⟨p,hm,h1,h2⟩:=ih (by rw [hp.length_eq];exact hlen) u v hu hv
   exact ⟨p,hp.subset hm,h1,h2⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   intro u v hu hv
   exact zk (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   intro u v hu hv
   exact za (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
lemma kk {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
   (h:TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s ws)
   (hlen:ws.length=s+1)
   (r0 r1 r2 r3 r4 r5:Fin n->Bool)
   (h0:f r0=true) (h1:f r1=true) (h2:f r2=true)
   (h3:f r3=false) (h4:f r4=false) (h5:f r5=false) :
   3<=(ws.map fun p=> v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
 induction h with
 | done tg=> simp [h0,h1,h2,h3,h4,h5,q122]
 | perm hp _ ih =>
   rw [← (hp.map _).sum_eq]
   exact ih (by rw [hp.length_eq];exact hlen)
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   have hih:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,Ys,joinF] at hih ⊢
   have hsub6:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   have hih:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,Ys,meetF] at hih ⊢
   have hsub6:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
lemma qh {n:Nat} {f:BFn n} {s:Nat} {ws:List (BFn n × Nat)}
   (h:TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f s ws)
   (hlen:ws.length=s) :
   (∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) \/
   (∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(ws.map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=by
 induction h with
 | done tg=> simp at hlen
 | perm hp _ ih =>
   rcases ih (by rw [hp.length_eq];exact hlen) with hcov | hsym
   . left;intro u v hu hv
     obtain ⟨p,hm,h1,h2⟩:=hcov u v hu hv
     exact ⟨p,hp.subset hm,h1,h2⟩
   . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     rw [← (hp.map _).sum_eq]
     exact hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save
   . right
     intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have hv:=kk hsub (by simp [qk] at hlen ⊢;omega) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have hle_s:∀ l:List (BFn n × Nat),
         (l.map fun p=> v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
         (l.map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
       intro l;induction l with
       | nil=> simp
       | cons x t iht =>
         simp only [lMC,Ys]
         have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5)
         omega
     have hs:=le_trans hv (hle_s _)
     simp only [qk,bFT,↓reduceIte,lMC,Ys,invF,jp] at hs ⊢
     exact hs
   . simp [qk] at hlen hle;omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
     . left;intro u v hu hv
       exact zk (ka:=false) (kb:=false) (hcov u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,Ys,joinF] at h1 ⊢
       have hsub6:=q14 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact zk (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact zk (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . simp [qk] at hlen hle;omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
     . left;intro u v hu hv
       exact za (ka:=false) (kb:=false) (hcov u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,Ys,meetF] at h1 ⊢
       have hsub6:=je (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact za (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact za (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . simp [qk] at hlen hle;omega
abbrev aR (n rp:Nat) (c:Cfg):=allRows n rp c.shTT
abbrev TR {n:Nat} (f:BFn n):=TagRun (invF (n:=n)) meetF joinF (fun _=> false) (fun _=> true) f
lemma qz {a b:Nat} (h:a=b):V0 a b=true:=Eq.mpr V1 h
lemma q0 (a:Nat):V0 a a=true:=Eq.mpr V1 rfl
lemma q2 {a b:Nat} (h:a≠b):V0 a b=false:=by
 cases hb:V0 a b
 . rfl
 . exact absurd (Eq.mp V1 hb) h
lemma y3 {a b:Nat} (h:V0 a b=false):a≠b :=
 fun e=> by subst e;rw [q0] at h;cases h
lemma zh {a b:Nat}:(V0 a b=false) ↔ a≠b :=
 ⟨y3,q2⟩
lemma q4 {b e:Bool} (h:e=true):(if b=true then true else e)=true:=by
 cases b <;> simp [h]
lemma q5 {b e:Bool} (h:b=true):(if b=true then true else e)=true:=by
 rw [h];rfl
lemma v8 (a b:Nat):Yw a b=a+b:=rfl
def encWs {n:Nat} (rows:List Nat) (ws:List (BFn n × Nat)):List (Nat × Nat) :=
 ws.map fun p=> (encL rows p.1,p.2)
abbrev eW {n:Nat} (rp:Nat) (c:Cfg) (ws:List (BFn n × Nat)):=encWs (aR n rp c) ws
abbrev eL {n:Nat} (rp:Nat) (c:Cfg) (g:BFn n):=encL (aR n rp c) g
lemma q41 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (joinF a b)=Va (eL rp c a) (eL rp c b):=q144 _ a b
lemma q40 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (meetF a b)=V9 (eL rp c a) (eL rp c b):=q143 _ a b
def encTTWs (n:Nat) (ws:List (BFn n × Nat)):List (Nat × Nat) :=
 ws.map fun p=> (encTT n p.1,p.2)
lemma qy {n:Nat} (rows:List Nat) (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
   encWs rows (p::ws)=(encL rows p.1,p.2)::encWs rows ws:=rfl
lemma kj {n:Nat} (rows:List Nat) (xs ys:List (BFn n × Nat)) :
   encWs rows (xs++ys)=encWs rows xs++encWs rows ys:=lMA
lemma q49 {n:Nat} (p:BFn n × Nat) (ws:List (BFn n × Nat)) :
   encTTWs n (p::ws)=(encTT n p.1,p.2)::encTTWs n ws:=rfl
lemma q18 (xs ys:List (Nat × Nat)):qx xs ys=xs.reverse++ys:=by
 induction xs generalizing ys with
 | nil=> rfl
 | cons a t ih=> simp [qx,ih,lAA]
lemma q187 (ws:List (Nat × Nat)):q164 ws=ws.length:=by
 induction ws with
 | nil=> rfl
 | cons _ t ih=> simp [q164,ih,v8];omega
lemma wh (x:Nat) (ws:List (Nat × Nat)) :
   yz x ws=false ↔ ∀ p ∈ ws,p.1≠x:=by
 induction ws with
 | nil=> simp [yz]
 | cons a t ih =>
   rcases a with ⟨w,tg⟩
   simp only [yz,lMM,forall_eq_or_imp]
   by_cases h:x=w
   . subst h;simp [q0]
   . simp [q2 h,ih,Ne.symm h]
lemma jo {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (ws:List (BFn n × Nat)) (g:BFn n)
   (h0:g≠fun _=> false) (h1:g≠fun _=> true) (hmem:∀ p ∈ ws,p.1≠g) :
   qj c.all1v (eW rp c ws) (eL rp c g)=true:=by
 have hinj:=q89 (n:=n) (q106 rp c.shTT)
 have hlen:(aR n rp c).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hne0:eL rp c g≠0:=fun e=> by
   rw [← q39 (n:=n) (aR n rp c)] at e;exact h0 (hinj e)
 have hne1:eL rp c g≠c.all1v:=fun e=> by
   rw [hc.all1v_eq,← hlen,← q177 (n:=n) (aR n rp c)] at e;exact h1 (hinj e)
 have hnc:yz (eL rp c g) (eW rp c ws)=false:=by
   rw [wh]
   intro p hp;rcases List.mem_map.1 hp with ⟨q,hq,rfl⟩
   exact fun e=> hmem q hq (hinj e)
 unfold qj
 simp [q2 hne0,q2 hne1,hnc]
lemma qc {n:Nat} (rows:List Nat) (a b:BFn n) :
   encL rows (joinF a b)=Va (encL rows a) (encL rows b):=q144 rows a b
lemma q9 {n:Nat} (rows:List Nat) (a b:BFn n) :
   encL rows (meetF a b)=V9 (encL rows a) (encL rows b):=q143 rows a b
lemma q145 {n:Nat} (rows:List Nat) (a:BFn n) :
   encL rows (invF a)=Vv (encL rows a) (2 ^ rows.length - 1):=q160 rows a
lemma qv {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:BFn n) :
   eL rp c (invF a)=Vv (eL rp c a) c.all1v:=by
 unfold eL;rw [q160,zl,← hc.all1v_eq]
def wi (c:Cfg) (w:Nat):Nat:=V9 w c.lok
def q63 (c:Cfg) (w:Nat):Nat:=V9 (Vj w c.k) c.lok
def k1 (c:Cfg) (w:Nat):Nat:=Vv c.lok (q63 c w)
def wC (c:Cfg) (w:Nat):Nat:=Vv (wi c w) (q63 c w)
def wU (c:Cfg) (w:Nat):Nat:=V9 (wC c w) (q63 c w)
def wA0 (c:Cfg) (w:Nat):Nat:=V9 (Vj w c.sh0) c.m0all
def wV0 (c:Cfg) (w:Nat):Nat:=qi c.m0 (wA0 c w)
def wV1 (c:Cfg) (w:Nat):Nat:=yg c.sh1 c.m1 c.m12 w
def yx (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=> Va (wC c p.1) acc) 0
def v4 (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=> Va (wU c p.1) acc) 0
def zf (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=> Yw (wV0 c p.1) acc) 0
def va (c:Cfg) (ws:List (Nat × Nat)):Nat:=ws.foldr (fun p acc=> Yw (wV1 c p.1) acc) 0
lemma qq (a b d:Nat):Va (Va a b) d=Va a (Va b d):=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_assoc]
lemma q7 (a b:Nat):Va a b=Va b a:=by
 apply nEQ;intro i;simp [nLO,nTO,J3]
lemma q108 (a b:Nat):V9 a b=V9 b a:=by
 apply nEQ;intro i;simp [nLA,nTA,J0]
lemma q46 (a:Nat):Va 0 a=a:=by
 apply nEQ;intro i;simp [nLO,nTO]
lemma qt (a b:Nat):Yw a b=Yw b a:=nAC a b
lemma y9 (a b d:Nat):Yw (Yw a b) d=Yw a (Yw b d):=nAA a b d
lemma yp (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):yx c (p::ws)=Va (wC c p.1) (yx c ws):=rfl
lemma vo (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):v4 c (p::ws)=Va (wU c p.1) (v4 c ws):=rfl
lemma k0 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):zf c (p::ws)=Yw (wV0 c p.1) (zf c ws):=rfl
lemma w1 (c:Cfg) (p:Nat × Nat) (ws:List (Nat × Nat)):va c (p::ws)=Yw (wV1 c p.1) (va c ws):=rfl
lemma vc (c:Cfg) (xs ys:List (Nat × Nat)):yx c (xs++ys)=Va (yx c xs) (yx c ys):=by
 induction xs with | nil=> simp [yx,q46] | cons a t ih=> simp only [lCA,yx,lFC] at ih ⊢;rw [ih,qq]
lemma zu (c:Cfg) (xs ys:List (Nat × Nat)):v4 c (xs++ys)=Va (v4 c xs) (v4 c ys):=by
 induction xs with | nil=> simp [v4,q46] | cons a t ih=> simp only [lCA,v4,lFC] at ih ⊢;rw [ih,qq]
lemma zy (c:Cfg) (xs ys:List (Nat × Nat)):zf c (xs++ys)=Yw (zf c xs) (zf c ys):=by
 induction xs with | nil=> simp [zf,v8] | cons a t ih=> simp only [lCA,zf,lFC,v8] at ih ⊢;omega
lemma y6 (c:Cfg) (xs ys:List (Nat × Nat)):va c (xs++ys)=Yw (va c xs) (va c ys):=by
 induction xs with | nil=> simp [va,v8] | cons a t ih=> simp only [lCA,va,lFC,v8] at ih ⊢;omega
lemma yo (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):yx c xs=yx c ys:=by
 induction hp with
 | nil=> rfl | cons _ _ ih=> simp only [yx,lFC] at ih ⊢;rw [ih]
 | swap x y l=> simp only [yx,lFC];rw [← qq,q7 (wC c y.1),qq]
 | trans _ _ ih1 ih2=> exact ih1.trans ih2
lemma y0 (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):v4 c xs=v4 c ys:=by
 induction hp with
 | nil=> rfl | cons _ _ ih=> simp only [v4,lFC] at ih ⊢;rw [ih]
 | swap x y l=> simp only [v4,lFC];rw [← qq,q7 (wU c y.1),qq]
 | trans _ _ ih1 ih2=> exact ih1.trans ih2
lemma vu (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):zf c xs=zf c ys:=by
 induction hp with
 | nil=> rfl | cons _ _ ih=> simp only [zf,lFC] at ih ⊢;rw [ih]
 | swap _ _ _=> simp only [zf,lFC,v8];omega
 | trans _ _ ih1 ih2=> exact ih1.trans ih2
lemma kz (c:Cfg) {xs ys:List (Nat × Nat)} (hp:xs.Perm ys):va c xs=va c ys:=by
 induction hp with
 | nil=> rfl | cons _ _ ih=> simp only [va,lFC] at ih ⊢;rw [ih]
 | swap _ _ _=> simp only [va,lFC,v8];omega
 | trans _ _ ih1 ih2=> exact ih1.trans ih2
lemma q149 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
   (yx c ws).testBit i=ws.any (fun p=> (wC c p.1).testBit i):=by
 induction ws with
 | nil=> simp [yx]
 | cons _ _ ih=> simp only [yx,lFC,nLO,nTO,Jq] at ih ⊢;rw [ih]
lemma q148 (c:Cfg) (ws:List (Nat × Nat)) (i:Nat) :
   (v4 c ws).testBit i=ws.any (fun p=> (wU c p.1).testBit i):=by
 induction ws with
 | nil=> simp [v4]
 | cons _ _ ih=> simp only [v4,lFC,nLO,nTO,Jq] at ih ⊢;rw [ih]
lemma zw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (wi c w).testBit i=if i < c.k then w.testBit i else false:=by
 unfold wi;rw [nLA,nTA,hc.lok_eq,nTB]
 by_cases hi:i < c.k <;> simp [hi]
lemma vl {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (q63 c w).testBit i=if i < c.k then w.testBit (c.k+i) else false:=by
 unfold q63;rw [nLA,nTA,hc.lok_eq,nTB]
 change ((w >>> c.k).testBit i&&decide (i < c.k))=_
 rw [nTS];by_cases hi:i < c.k <;> simp [hi]
lemma q13 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (k1 c w).testBit i=if i < c.k then !(w.testBit (c.k+i)) else false:=by
 unfold k1;rw [nXO,nTX,hc.lok_eq,nTB,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (wC c w).testBit i=if i < c.k then (w.testBit i ^^ w.testBit (c.k+i)) else false:=by
 unfold wC;rw [nXO,nTX,zw hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vd {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat) :
   (wU c w).testBit i=if i < c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw [nLA,nTA,vp hc,vl hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases w.testBit i <;> cases w.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q197 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wC c (Vv a c.all1v)=wC c a:=by
 have h2n:=n2P n
 have hk_le : 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vp hc,vp hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q168 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wU c (Vv a c.all1v)=V9 (wC c a) (wi c a):=by
 have h2n:=n2P n
 have hk_le : 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vd hc,nLA,nTA,vp hc,zw hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q78 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   Va (wU c (Vv a c.all1v)) (wU c a)=wC c a:=by
 rw [q168 hc];apply nEQ;intro i
 rw [nLO,nLA,nTO,nTA,vp hc,zw hc,vd hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q169 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat) :
   wC c (Va a b)=Vv (Va (wi c a) (wi c b)) (Va (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLO,nLO,nLO,
     nTX,nTO,nTO,nTO,nTO,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q121 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat) :
   wC c (V9 a b)=Vv (V9 (wi c a) (wi c b)) (V9 (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLA,nLA,nLA,
     nTX,nTA,nTA,nTA,nTA,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q170 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wA0 c (Vv a c.all1v)=Vv (wA0 c a) c.m0all:=by
 have h2n:=n2P n
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nXO,nTA,nTX,hc.m0all_eq,nTB]
 change (((a^^^c.all1v) >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) =
   (((a >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) ^^ decide (i < 6*((c.sh1 - c.sh0) / 6)))
 rw [nTS,nTS,nTX,hc.all1v_eq,nTB]
 by_cases hi:i < 6*((c.sh1 - c.sh0) / 6)
 . simp [hi,show c.sh0+i < c.shTT+2 ^ n by omega]
 . simp [hi]
lemma q198 (c:Cfg) (a b:Nat):wA0 c (Va a b)=Va (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nLO,nTA,nTO]
 change (((a|||b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)||((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTO]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q171 (c:Cfg) (a b:Nat):wA0 c (V9 a b)=V9 (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nTA]
 change (((a&&&b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)&&((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTA]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q200 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat) :
   wV1 c (Vv a c.all1v)=wV1 c a:=by
 have h2n:=n2P n
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 apply wg;intro i;unfold wV1
 rw [hc.m1_eq,hc.m12_eq,kh,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show c.sh1+6*i < c.shTT+2 ^ n by omega,show c.sh1+6*i+1 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+2 < c.shTT+2 ^ n by omega,show c.sh1+6*i+3 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+4 < c.shTT+2 ^ n by omega,show c.sh1+6*i+5 < c.shTT+2 ^ n by omega,
     decide_true,bBT,jp]
 . simp [hi]
lemma y4 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Va rU (wU c (Va a b))=c.lok) :
   V9 (Vv c.lok rU) (wi c a)=0/\V9 (Vv c.lok rU) (wi c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z=> z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,zw hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,J6,nLO,nTO] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma q10 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Va rU (Va (wU c a) (wU c (Va a b)))=c.lok) :
   V9 (Vv c.lok rU) (wi c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=> z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,zw hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,J6,nLO,nTO] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma vw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Va rU (wU c (V9 a b))=c.lok) :
   V9 (Vv c.lok rU) (k1 c a)=0/\V9 (Vv c.lok rU) (k1 c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z=> z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,q13 hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,J6,nLA,nTA] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma jb {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Va rU (Va (wU c a) (wU c (V9 a b)))=c.lok) :
   V9 (Vv c.lok rU) (k1 c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=> z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,q13 hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,J6,nLA,nTA] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma wk {m x y:Nat} (hx:V9 m x=0) (hy:V9 m y=0) :
   V9 m (Va x y)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z=> z.testBit i) hx
 have h2:=congrArg (fun z=> z.testBit i) hy
 simp only [nLA,nLO,nTA,nTO,nZT] at h1 h2 ⊢
 revert h1 h2;cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide
lemma zz {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (hcov:∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u≠p.1 v) :
   yx c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q149,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hne⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vp hc,if_pos hi,qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega)]
   cases h1:p.1 (q1 n ((aR n rp c).getD i 0)) <;>
     cases h2:p.1 (q1 n ((aR n rp c).getD (c.k+i) 0)) <;> simp_all
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vp hc,if_neg hi] at htb;cases htb
lemma q6 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (hcov:∀ u v:Fin n->Bool,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) :
   v4 c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le : 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q148,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hpu,hpv⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vd hc,if_pos hi,qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),hpu,hpv];rfl
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vd hc,if_neg hi] at htb;cases htb
lemma q112 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat) :
   z6 (wV0 c (eL rp c g)) i =
     if i < (c.sh1 - c.sh0) / 6 then
       let rows:=aR n rp c
       v6 (g (q1 n (rows.getD (c.sh0+6*i) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 unfold wV0;rw [hc.m0_eq,yy]
 by_cases hi:i < (c.sh1 - c.sh0) / 6
 . simp only [hi,↓reduceIte]
   have htb:∀ off < 6,(wA0 c (eL rp c g)).testBit (6*i+off) =
       g (q1 n ((aR n rp c).getD (c.sh0+6*i+off) 0)):=by
     intro off hoff;unfold wA0
     rw [nLA,nTA,hc.m0all_eq,nTB]
     simp only [show 6*i+off < 6*((c.sh1 - c.sh0) / 6) by omega,decide_true,bATR]
     change ((eL rp c g) >>> c.sh0).testBit (6*i+off)=_
     rw [nTS,← nAA,qm _ _ (by rw [hlen];omega)]
   rw [show 6*i=6*i+0 by omega,htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
       htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)]
   simp only [nAZ]
 . simp [hi]
lemma q111 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat) :
   z6 (wV1 c (eL rp c g)) i =
     if i < (c.shTT - c.sh1) / 6 then
       let rows:=aR n rp c
       zq (g (q1 n (rows.getD (c.sh1+6*i) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte]
   rw [qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega)]
 . simp [hi]
lemma zi {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {g:BFn n} {tg:Nat} {r:List (BFn n × Nat)}
   (hs:s<=10)
   (htr:TR f s ((g,tg)::r))
   (hlen:((g,tg)::r).length=s+1) :
   qb c (zf c (eW rp c r)) (wV0 c (eL rp c g))=true:=by
 set rows:=aR n rp c
 set m:=(c.sh1 - c.sh0) / 6
 have hsum:Yw (zf c (encWs rows r)) (wV0 c (encL rows g))=zf c (encWs rows ((g,tg)::r)):=by
   simp only [encWs,lMC,zf,lFC,v8];omega
 unfold qb;rw [hsum,hc.a29_0_eq,hc.b5_0_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV0 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV0;rw [hc.m0_eq,yy];split;exact yr _ _ _ _ _ _;omega
 have hls:=fun i=> q47 (fun p:Nat × Nat=> wV0 c p.1) m hf_le (encWs rows ((g,tg)::r)) (by rw [encWs,lLM,hlen];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc=> Yw (wV0 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ((g,tg)::r)).length=s+1:=by rw [encWs,lLM,hlen]
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc=> Yw (wV0 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ((g,tg)::r)).map fun p=> z6 (wV0 c p.1) i) =
       ((g,tg)::r).map fun p =>
         v6 (p.1 (q1 n (rows.getD (c.sh0+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply Yd
     intro p _;dsimp only [Function.comp];rw [q112 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p0_ok i hi
   exact kk htr hlen _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
lemma vt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)} (hlen:ws.length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(ws.map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
   z3 c (va c (eW rp c ws))=true:=by
 set rows:=aR n rp c
 set m:=(c.shTT - c.sh1) / 6
 unfold z3;rw [hc.a29_1_eq,hc.b5_1_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV1 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh];split;exact q52 _ _ _ _ _ _;omega
 have hls:=fun i=> q47 (fun p:Nat × Nat=> wV1 c p.1) m hf_le (encWs rows ws) (by rw [encWs,lLM];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ws).foldr (fun p acc=> Yw (wV1 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ws).length=ws.length:=lLM _
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ws).foldr (fun p acc=> Yw (wV1 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ws).map fun p=> z6 (wV1 c p.1) i) =
       ws.map fun p =>
         zq (p.1 (q1 n (rows.getD (c.sh1+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply Yd
     intro p _;dsimp only [Function.comp];rw [q111 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p1_ok i hi
   exact hsym _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
abbrev PN (c:Cfg) (w tg:Nat) (l2:List (Nat × Nat)) (pl2:PList):PList :=
 PList.cons w tg (wi c w) (q63 c w) (k1 c w) (wC c w) (wU c w) (wA0 c w) (wV0 c w) (wV1 c w)
   (yx c l2) (v4 c l2) (zf c l2) (va c l2) pl2
inductive PListSpec (c:Cfg):PList->List (Nat × Nat)->Prop where
 | nil:PListSpec c PList.nil []
 | cons (w tg:Nat) (tl:PList) (rest:List (Nat × Nat)) :
     PListSpec c tl rest ->
     PListSpec c
       (PN c w tg rest tl)
       ((w,tg)::rest)
lemma q82 (c:Cfg) (ws:List (Nat × Nat)) :
   ∃ pl,kt c ws=(yx c ws,v4 c ws,zf c ws,va c ws,pl)/\PListSpec c pl ws:=by
 induction ws with
 | nil=> exact ⟨PList.nil,rfl,PListSpec.nil⟩
 | cons p rest ih =>
   rcases p with ⟨w,tg⟩;obtain ⟨tl,htl,hsp⟩:=ih
   refine ⟨_,?_,PListSpec.cons w tg tl rest hsp⟩;simp only [kt,htl];rfl
lemma PListSpec.pToList {c:Cfg} {pl:PList} {ws:List (Nat × Nat)} (h:PListSpec c pl ws) :
   pToList pl=ws:=by
 induction h with | nil=> rfl | cons _ _ _ _ _ ih=> exact congrArg _ ih
lemma q84 (c:Cfg) (ws:List (Nat × Nat)) (a ta alo nahi a0 v0a:Nat)
   (pre mid:List (Nat × Nat)) (pmU pmV0:Nat) (pl:PList) :
   we c ws a ta alo nahi a0 v0a pmU pmV0 pl =
     vx c ws (fun _=> true) a ta alo nahi a0 v0a pre pmU pmV0 mid pl:=by
 induction pl generalizing pmU pmV0 mid with
 | nil=> rfl
 | cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post ih =>
   simp only [we,vx]
   have hor :
     (if (ta.beq 2||tb.beq 2)=true then false
      else
        let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
        let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
        if okOrA=true then
          let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
          okOrB&&qj c.all1v ws w||!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
            !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okOrB&&!tb.beq 1)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)
        else false) =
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
   have hand :
     (if (ta.beq 1||tb.beq 1)=true then false
      else
        let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
        let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
        if okAndA=true then
          let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
          okAndB&&qj c.all1v ws w||ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
            tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okAndB&&tb.beq 0)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)
        else false) =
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
   rw [hor,hand,ih ((b,tb)::mid) (Va pmU ub) (Yw pmV0 v0b)]
lemma q140 (c:Cfg) (ws:List (Nat × Nat)) (preU preV0:Nat) (pre:List (Nat × Nat)) (pl:PList) :
   q26 c ws preU preV0 pl=js c ws (fun _=> true) preU preV0 pre pl:=by
 induction pl generalizing preU preV0 pre with
 | nil=> rfl
 | cons a ta alo ahi nahi ca ua a0 v0a v1a postC postU postV0 postV1 suf ih =>
   simp only [q26,js,q84 c ws a ta alo nahi a0 v0a pre [] preU preV0 suf]
   split;rfl;exact ih _ _ _
lemma wu (c:Cfg) (s:Nat) (ws:List (Nat × Nat)) :
   scanInline c s ws=scanAll c s ws (fun _=> true):=by
 unfold scanInline scanAll
 split
 . rfl
 . cases kt c ws with
   | mk totC r1=> cases r1 with
   | mk totU r2=> cases r2 with
   | mk totV0 r3=> cases r3 with
   | mk totV1 pl =>
     dsimp only
     cases Vl (Yw s 2) (q164 ws) with
     | zero=> rfl
     | succ d =>
       cases d with
       | zero =>
         cases z3 c totV1
         . simp only [bFT,↓reduceIte];rw [q140 c ws 0 0 []]
         . rfl
       | succ d2=> cases d2 <;> rfl
lemma y8 {α:Type} (x : α) (a b:List α):(x::a++b).Perm (a++x::b) :=
 List.perm_middle.symm
lemma v7 {α:Type} (p:List α) (x : α) (a b:List α) :
   (p++x::a++b).Perm (p++a++x::b):=by
 simpa [lAA] using (lPM (a:=x) (l₁:=a) (l₂:=b)).symm.append_left p
lemma q130 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 l2 pre:List (Nat × Nat)) (a ta preU preV0:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     w7 c ws onSurv (v4 c (pre++l1)) (zf c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true) :
   w7 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with | cons _ _ tl _ htl=> rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w7;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q128 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 l2 pre:List (Nat × Nat)) (a ta preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     w6 c ws onSurv (yx c (pre++l1)) (v4 c (pre++l1)) (zf c (pre++l1)) (va c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true) :
   w6 c ws onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
   cases hsp with | cons _ _ tl _ htl=> rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w6;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,yo c hp,y0 c hp,vu c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q126 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 l2 pre:List (Nat × Nat)) (a ta preC:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::l2)) (hC:preC=yx c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     w5 c ws onSurv (yx c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true) :
   w5 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hC];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w5;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q132 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:PListSpec c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (hstep:∀ pl2,PListSpec c pl2 m2 ->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true) :
   ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold ke;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ tl htl
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q97 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true) :
   q98 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q98;apply q5
     apply q132 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q98;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q105 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:PListSpec c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (hstep:∀ pl2,PListSpec c pl2 m2 ->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true) :
   vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold vx;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ tl htl
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q65 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true) :
   js c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold js;apply q5
     apply q105 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold js;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q131 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
   (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV0 pmV1:Nat) (pl:PList)
   (hsp:PListSpec c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid))
   (hV0:pmV0=zf c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (hstep:∀ pl2,PListSpec c pl2 m2 ->
     kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true) :
   kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmC pmU pmV0 pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV0 pmV1 pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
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
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q95 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (onSurv:List (Nat × Nat)->Bool)
   (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true) :
   q96 c ws hasUp onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q96;apply q5
     apply q131 c ws hasUp onSurv a ta pre mid l2 [] b tb preC preU preV0 preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV0]) (by simp [hV1])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q96;apply q4
     apply ih ((w,tg)::pre) _ _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp,y0 c hp,vu c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q129 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
   (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC pmU pmV1:Nat) (pl:PList)
   (hsp:PListSpec c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (hstep:∀ pl2,PListSpec c pl2 m2 ->
     kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true) :
   kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre pmC pmU pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV1 pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hC,hU,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold kc;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ _ tl htl
       (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [yo c hp,y0 c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q93 (c:Cfg) (ws:List (Nat × Nat)) (hasUp:Bool) (totV0:Nat) (onSurv:List (Nat × Nat)->Bool)
   (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC preU preV1:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true) :
   q94 c ws hasUp totV0 onSurv preC preU preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV1 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q94;apply q5
     apply q129 c ws hasUp totV0 onSurv a ta pre mid l2 [] b tb preC preU preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV1])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q94;apply q4
     apply ih ((w,tg)::pre) _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp,y0 c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q127 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (a ta:Nat) (pre m1 m2 mid:List (Nat × Nat)) (b tb pmC:Nat) (pl:PList)
   (hsp:PListSpec c pl (m1++(b,tb)::m2)) (hC:pmC=yx c (pre++mid))
   (hstep:∀ pl2,PListSpec c pl2 m2 ->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre
       (yx c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true) :
   k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre pmC mid pl=true:=by
 induction m1 generalizing mid pmC pl with
 | nil=> cases hsp with | cons _ _ tl _ htl=> rw [hC];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold k9;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ tl htl
       (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q91 (c:Cfg) (ws:List (Nat × Nat)) (onSurv:List (Nat × Nat)->Bool)
   (l1 mid l2 pre:List (Nat × Nat)) (a ta b tb preC:Nat) (pl:PList)
   (hsp:PListSpec c pl (l1++(a,ta)::mid++(b,tb)::l2)) (hC:preC=yx c pre)
   (hstep:∀ pl2,PListSpec c pl2 l2 ->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true) :
   q92 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q92;apply q5
     apply q127 c ws onSurv a ta pre mid l2 [] b tb preC tl htl (by simp [hC])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q92;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q81 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:List (BFn n × Nat)}
   (htr:TR f 1 ws) :
   j6 c (eW rp c ws)=true:=by
 set rows:=aR n rp c
 have hlen_rows:=zl n rp c.shTT
 rcases htr.inv_succ with
   ⟨a,ta,r,save,hperm,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases save <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hinv,_⟩,rfl⟩:=heq
     rw [List.perm_singleton.1 hperm];simp only [encWs,lMC,Yf,j6,V1]
     rw [← qv hc,hinv,hc.goalv_eq]
   . cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hj,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,Yf,j6,bOT,V1]
     . left;rw [← qc,hj,hc.goalv_eq]
     . left;rw [q7,← qc,hj,hc.goalv_eq]
   all_goals cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hm,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,Yf,j6,bOT,V1]
     . right;rw [← q9,hm,hc.goalv_eq]
     . right;rw [q108,← q9,hm,hc.goalv_eq]
   all_goals cases heq.2
lemma jc {α:Type} {a w : α} {ta:Nat} {r:List (α × Nat)} {save:Bool}
   (h:AllTagsLe3 ((a,ta)::r)):AllTagsLe3 ((w,if ta=3 then 2 else 0)::qk save (a,0) r):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . exact h p (Yi _ hp3)
lemma k5 {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
   (h:AllTagsLe3 ((a,ta)::(b,tb)::r)) :
   AllTagsLe3 ((w,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;split <;> omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;split <;> omega
     . exact h p (Yi _ (Yi _ hp4))
lemma yw {α:Type} {a b w : α} {ta tb:Nat} {r:List (α × Nat)} {ka kb:Bool}
   (h:AllTagsLe3 ((a,ta)::(b,tb)::r)) :
   AllTagsLe3 ((w,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;omega
     . exact h p (Yi _ (Yi _ hp4))
lemma kv {n:Nat} (a b:BFn n):joinF a b=joinF b a:=by funext x;simp [joinF,J3]
lemma ku {n:Nat} (a b:BFn n):meetF a b=meetF b a:=by funext x;simp [meetF,J0]
lemma q137 {α:Type} (ka kb:Bool) (a b : α) (r:List α) :
   (qk ka a (qk kb b r)).Perm (qk kb b (qk ka a r)):=by
 cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte]
 . exact lPR _
 . exact lPR _
 . exact lPR _
 . exact List.Perm.swap _ _ _
lemma ql {α:Type} (l1 mid l2:List α) (a b : α) :
   (l1++a::mid++b::l2).Perm (a::b::(l1++mid++l2)):=by
 have h1:(l1++a::(mid++b::l2)).Perm (a::(l1++mid++b::l2)):=by
   simpa [lAA] using (lPM (a:=a) (l₁:=l1) (l₂:=mid++b::l2))
 have h2:(l1++mid++b::l2).Perm (b::(l1++mid++l2)) :=
   lPM (a:=b) (l₁:=l1++mid) (l₂:=l2)
 simpa [lAA] using h1.trans (lPC a h2)
lemma q135 (a b d:Nat):Va (Va d b) a=Va a (Va b d):=by
 rw [q7 _ a,q7 d b]
lemma jq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (h:TR f s ((joinF a b,t)::r)) :
   Va (yx c (eW rp c r))
     (Vv (Va (wi c (eL rp c a)) (wi c (eL rp c b)))
              (Va (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,qc,q169 hc] at h0
 rw [q7];exact h0
lemma wq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (h:TR f s ((meetF a b,t)::r)) :
   Va (yx c (eW rp c r))
     (Vv (V9 (wi c (eL rp c a)) (wi c (eL rp c b)))
              (V9 (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,q9,q121 hc] at h0
 rw [q7];exact h0
lemma zx {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)}
   (h:TR f s ((w,tw)::(x,tx)::r)) :
   Va (Va (yx c (eW rp c r)) (wC c (eL rp c x)))
     (wC c (eL rp c w))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp] at h0
 rw [q135];exact h0
lemma zp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
   V9 (Vv c.lok (v4 c (eW rp c r))) (wi c (eL rp c a))=0:=by
 apply q10 hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma zn {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:List (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true) :
   V9 (Vv c.lok (v4 c (eW rp c r))) (k1 c (eL rp c a))=0:=by
 apply jb hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma yj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w x:BFn n} {tw tx:Nat} {r:List (BFn n × Nat)} (hlen:((w,tw)::(x,tx)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(((w,tw)::(x,tx)::r).map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
   z3 c (Yw (Yw (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h1:=vt hc hlen hsym
 simp only [qy,w1] at h1
 have heq:Yw (Yw (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (wV1 c (eL rp c w)) =
     Yw (wV1 c (eL rp c w))
       (Yw (wV1 c (eL rp c x)) (va c (eW rp c r))):=by
   simp only [v8];omega
 rw [show yg c.sh1 c.m1 c.m12 (eL rp c w)=wV1 c (eL rp c w) from rfl,heq]
 exact h1
lemma k2 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t)::r,p.1 u=false/\p.1 v=true) :
   Va (v4 c (eW rp c r)) (wU c (Va (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0;rw [q7];exact h0
lemma yt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t)::r,p.1 u=false/\p.1 v=true) :
   Va (v4 c (eW rp c r)) (wU c (V9 (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0;rw [q7];exact h0
lemma kr {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((joinF a b,t)::r))
   (hlen:((joinF a b,t)::r).length=s+1) :
   qb c (zf c (eW rp c r)) (qi c.m0 (Va (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma k8 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((meetF a b,t)::r))
   (hlen:((meetF a b,t)::r).length=s+1) :
   qb c (zf c (eW rp c r)) (qi c.m0 (V9 (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma vq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((joinF a b,t)::(x,tx)::r))
   (hlen:((joinF a b,t)::(x,tx)::r).length=s+1) :
   qb c (Yw (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (Va (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma vf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((meetF a b,t)::(x,tx)::r))
   (hlen:((meetF a b,t)::(x,tx)::r).length=s+1) :
   qb c (Yw (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (V9 (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma q16 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((invF a,t)::r))
   (hlen:((invF a,t)::r).length=s+1) :
   qb c (zf c (eW rp c r)) (qi c.m0 (Vv (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma q15 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t tx:Nat} {r:List (BFn n × Nat)}
   (htr:TR f s ((invF a,t)::(a,tx)::r))
   (hlen:((invF a,t)::(a,tx)::r).length=s+1) :
   qb c (Yw (zf c (eW rp c r)) (wV0 c (eL rp c a)))
     (qi c.m0 (Vv (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma jf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w:BFn n} {t:Nat} {r:List (BFn n × Nat)} (hlen:((w,t)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(((w,t)::r).map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :
   z3 c (Yw (va c (eW rp c r)) (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h0:=vt hc hlen hsym
 simp only [qy,w1] at h0;rw [qt] at h0;exact h0
lemma q17 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
   (htags:AllTagsLe3 ws_b)
   (htr:TR f (s+1) ws_b)
   (onSurv:List (Nat × Nat)->Bool)
   (hon:∀ zs_b,AllTagsLe3 zs_b ->
     TR f s zs_b ->
     onSurv (eW rp c zs_b)=true) :
   scanAll c s (eW rp c ws_b) onSurv=true:=by
 cases s with
 | zero=> unfold scanAll;simp only [q0,↓reduceIte];exact q81 hc htr
 | succ s' =>
   have hs_nz:V0 (s'+1) 0=false:=q2 (Nat.succ_ne_zero s')
   unfold scanAll;simp only [hs_nz,bFT,↓reduceIte]
   obtain ⟨pl,hprep,hsp⟩:=q82 c (eW rp c ws_b)
   rw [hprep];dsimp only;rw [q187,show (eW rp c ws_b).length=ws_b.length from lLM _]
   have hws_len_le:ws_b.length<=s'+3:=htr.len_le
   have hun_split:∀ {a ta r save},ws_b.Perm ((a,ta)::r) ->
       ta≠1->ta≠2->(ta=3->save=false) ->
       invF a≠(fun _=> false)->invF a≠(fun _=> true)->invF a≠a->(∀ x ∈ r,x.1≠invF a) ->
       TR f (s'+1) ((invF a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
       ∃ l1 l2,ws_b=l1++(a,ta)::l2/\(save=true->ta=0) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (invF a))=true /\
         AllTagsLe3 ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)) /\
         TR f (s'+1)
           ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=by
     intro a ta r save hp h1 h2 h3 h0 h1' hna hnr hsub
     have hvw:=jo hc ws_b (invF a) h0 h1' fun p hpm=> by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm;exact hnr p hpm2
     have htags':=htags.perm hp
     have hta_le:ta<=3:=htags' (a,ta) (by simp)
     have hsave0:save=true->ta=0:=fun hst=> by
       have hne3:ta≠3:=fun e=> by rw [h3 e] at hst;cases hst
       omega
     obtain ⟨l1,l2,hws,hrp⟩:=q68 hp
     have hkp:((invF a,if ta=3 then 2 else 0)::qk save (a,0) r).Perm
         ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)) :=
       lPC _ (by cases save <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _)
     exact ⟨l1,l2,hws,hsave0,hvw,(jc htags').perm hkp,TagRun.perm hkp hsub⟩
   have hor_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
       ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
       joinF a b≠(fun _=> false)->joinF a b≠(fun _=> true)->joinF a b≠a->joinF a b≠b->(∀ x ∈ r,x.1≠joinF a b) ->
       TR f (s'+1)
         ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
         ta'≠2/\tb'≠2/\(ta'=1->ka'=false)/\(tb'=1->kb'=false) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (joinF a' b'))=true /\
         AllTagsLe3 ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))) /\
         TR f (s'+1)
           ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hvw:=jo hc ws_b (joinF a b) h0 h1 fun p hpm=> by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
     have htags':=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) (l1++mid++l2))) :=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(k5 htags').perm hkp,TagRun.perm hkp hsub⟩
     . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF b a,0)::qk kb (b,if tb=3 then 1 else 0) (qk ka (a,if ta=3 then 1 else 0) (l1++mid++l2))):=by
         rw [kv b a];apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [kv a b] at hvw
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(k5 htags').perm hkp,TagRun.perm hkp hsub⟩
   have hand_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
       ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
       meetF a b≠(fun _=> false)->meetF a b≠(fun _=> true)->meetF a b≠a->meetF a b≠b->(∀ x ∈ r,x.1≠meetF a b) ->
       TR f (s'+1)
         ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
         ta'≠1/\tb'≠1/\(ta'≠0->ka'=false)/\(tb'≠0->kb'=false) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (meetF a' b'))=true /\
         AllTagsLe3 ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))) /\
         TR f (s'+1)
           ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hvw:=jo hc ws_b (meetF a b) h0 h1 fun p hpm=> by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
     have htags':=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) (l1++mid++l2))) :=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(yw htags').perm hkp,TagRun.perm hkp hsub⟩
     . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF b a,if tb=3\/ta=3 then 1 else 0)::qk kb (b,0) (qk ka (a,0) (l1++mid++l2))):=by
         have hcond:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=by
           by_cases h1:ta=3 <;> by_cases h2:tb=3 <;> simp [h1,h2]
         rw [ku b a,hcond]
         apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [ku a b] at hvw
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(yw htags').perm hkp,TagRun.perm hkp hsub⟩
   have hacc_rest:∀ (l1 mid l2:List (BFn n × Nat)),
       Va (yx c ([]++eW rp c l1++eW rp c mid)) (yx c (eW rp c l2))=yx c (eW rp c (l1++mid++l2)) /\
       Va (v4 c ([]++eW rp c l1++eW rp c mid)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++mid++l2)) /\
       Yw (zf c ([]++eW rp c l1++eW rp c mid)) (zf c (eW rp c l2))=zf c (eW rp c (l1++mid++l2)) /\
       Yw (va c ([]++eW rp c l1++eW rp c mid)) (va c (eW rp c l2))=va c (eW rp c (l1++mid++l2)) /\
       qx ((eW rp c l1).reverse++[]) (qx (eW rp c mid).reverse (eW rp c l2))=eW rp c (l1++mid++l2):=by
     intro l1 mid l2
     refine ⟨?_,?_,?_,?_,?_⟩
     . rw [← vc];simp [encWs,lAA]
     . rw [← zu];simp [encWs,lAA]
     . rw [← zy];simp [encWs,lAA]
     . rw [← y6];simp [encWs,lAA]
     . simp [q18,encWs,lAA]
   generalize hsl:Vl (Yw (s'+1) 2) ws_b.length=slack
   cases slack with
   | zero =>
     have hlen:ws_b.length=s'+3:=by simp at hsl;omega
     have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc (qf htr hlen)
     simp only [hup,q0,bTA]
     rcases htr.inv_succ with
       ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
     . have hle:=hsub.len_le;have hp_len:=hp.length_eq
       cases save <;> simp [qk] at hlen hle hp_len <;> omega
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩ :=
         hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
       have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg Y7 hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.pToList]
       obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
       apply q5
       have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hch_up:=k2 hc (qf hsub' hch_len)
       have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
       have hval0:=kr hc hs hsub' hch_len
       have hsurv:=hon _ htc hsub'
       simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← qc,hvw,bTA]
       exact hsurv
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩ :=
         hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
       have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg Y7 hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.pToList]
       obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
       apply q4;apply q5
       have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hch_up:=yt hc (qf hsub' hch_len)
       have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
       have hval0:=k8 hc hs hsub' hch_len
       have hsurv:=hon _ htc hsub'
       have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,V1]
       simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← q9,hvw,hwt,bTA]
       exact hsurv
   | succ slack' =>
     cases slack' with
     | zero =>
       have hlen:ws_b.length=s'+2:=by simp at hsl;omega
       have hlen11:ws_b.length<=11:=by omega
       cases hsym1:z3 c (va c (eW rp c ws_b))
       . have hno_sym : ¬ (∀ r0 r1 r2 r3 r4 r5:Fin n->Bool,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
             3<=(ws_b.map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) :=
           fun h=> by rw [vt hc hlen11 h] at hsym1;cases hsym1
         have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc ((qh htr hlen).resolve_right hno_sym)
         simp only [bFT,↓reduceIte,hup,q0,bTA]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . exfalso;have hle:=hsub.len_le;have hp_len:=hp.length_eq
           cases save
           . apply hno_sym;intro r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have hv:=kk hsub (by simp [qk] at hlen hp_len ⊢;omega) r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have hle_s:∀ l:List (BFn n × Nat),(l.map fun p=> v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
                 (l.map fun p=> zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
               intro l;induction l with | nil=> simp | cons x t iht=> simp only [lMC,Ys];have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5);omega
             have hs1:=le_trans hv (hle_s _)
             simp only [qk,bFT,↓reduceIte,lMC,Ys,invF,jp] at hs1
             rw [(hp.map _).sum_eq];exact hs1
           . simp [qk] at hlen hle hp_len;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.pToList]
           obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs=> hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,Ys,joinF] at h1s ⊢
               have:=q14 (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have hch_up:=k2 hc hch_up_p
             have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
             have hsurv:=hon _ htc hsub'
             simp only [hm1,hm2,q0,↓reduceIte];apply q5
             simp only [bTA,← qc,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               have h0:=qf hsub' hch_len;rw [kv] at h0;exact zp hc h0
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [V1]
             have hokB:V0 (V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))) 0=true:=qz hm2
             split
             . apply q4;apply q4
               simp only [q2 htb1,bNF,hokB,hval0,← qc,hvw,bTA,htb3];exact hsurv
             . simp only [hokB,q2 htb1,bNF,bTA,↓reduceIte,hval0,← qc,hvw,htb3];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm1:=zp hc (qf hsub' hch_len)
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [V1]
             simp only [hm1,q0,↓reduceIte]
             apply q4;apply q5
             simp only [q2 hta1,bNF,hval0,← qc,hvw,bTA,hta3];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.pToList]
           obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,V1]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs=> hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,Ys,meetF] at h1s ⊢
               have:=je (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have hch_up:=yt hc hch_up_p
             have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
             have hsurv:=hon _ htc hsub'
             simp only [hm1,hm2,q0,↓reduceIte];apply q5
             simp only [bTA,← q9,hvw,hwt];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               have h0:=qf hsub' hch_len;rw [ku] at h0;exact zn hc h0
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hokB:V0 (V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))) 0=true:=qz hm2
             have hwt0:(if ta'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by subst htb0;simp [V1]
             split
             . apply q4;apply q4
               rw [hwt];simp only [qz htb0,hokB,hval0,← q9,hvw,bTA];exact hsurv
             . rw [hwt0];simp only [hokB,qz htb0,bTA,↓reduceIte,hval0,← q9,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm1:=zn hc (qf hsub' hch_len)
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hm1,q0,↓reduceIte]
             apply q4;apply q5
             rw [hwt];simp only [qz hta0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
       ·
         simp only [↓reduceIte,bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,_,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+l2.length+1=s'+2:=by have:=congrArg Y7 hws;simp at this;omega
           cases save
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+2:=by simp;omega
             have hch_up:Va (v4 c (eW rp c (l1++l2))) (V9 (wC c (eL rp c a)) (wi c (eL rp c a)))=c.lok:=by
               have h0u:=q6 hc (qf hsub' hch_len)
               simp only [qy,vo,qv hc,q168 hc] at h0u
               rw [q7];exact h0u
             have hval0:=q16 hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hsp':PListSpec c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
             apply q130 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 pl hsp' rfl rfl
             intro pl2 hpl2;unfold w7;dsimp only;rw [hpl2.pToList,q18];apply q5
             have h1u:Va (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
             have h1v:Yw (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [V1]
             simp only [h1u,h1v,lANil,lRR,← kj,q2 hta1,q2 hta2,
               bNF,hch_up,q0,hval0,← qv hc,hvw,hta3b,bTA]
             exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (V0 (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=jq hc hsub'
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hch_up:=k2 hc hcu
               have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
               simp only [hws_up,q0,↓reduceIte];apply q5
               simp only [hcov,q0,hm1,hm2,bTA,bTOR,← qc,hvw];exact hsurv
             . have hcs':=jf hc (by omega:((joinF a' b',0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [hcov,q0,← qc,hcs',bOTR,bTA,hvw];exact hsurv
               . simp only [hcov,q0,← qc,hcs',bTA,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               rw [kv] at hcu;exact zp hc hcu
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [V1]
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
             simp only [q2 htb1,bNF,hm2,q0,hval0,← qc,hvw,bTA,htb3];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zp hc hcu
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [V1]
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
             simp only [q2 hta1,bNF,hm1,q0,hval0,← qc,hvw,bTA,hta3];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (V0 (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,V1]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=wq hc hsub'
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hch_up:=yt hc hcu
               have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
               simp only [hws_up,q0,↓reduceIte];apply q5
               simp only [hcov,q0,hm1,hm2,bTA,bTOR,← q9,hvw,hwt];exact hsurv
             . have hcs':=jf hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [hcov,q0,← q9,hcs',bOTR,bTA,hvw,hwt];exact hsurv
               . simp only [hcov,q0,← q9,hcs',bTA,hvw,hwt];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               rw [ku] at hcu;exact zn hc hcu
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
             rw [hwt];simp only [qz htb0,hm2,q0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zn hc hcu
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
             rw [hwt];simp only [qz hta0,hm1,q0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     | succ slack'' =>
       cases slack'' with
       | zero =>
         have hlen:ws_b.length=s'+1:=by simp at hsl;omega
         simp only [bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hl_eq:l1.length+l2.length+1=s'+1:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q128 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold w6;dsimp only;rw [hpl2.pToList,q18];apply q5
           have h1c:Va (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           have h1u:Va (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
           have h1v0:Yw (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
           have h1v1:Yw (va c ([]++eW rp c l1)) (va c (eW rp c l2))=va c (eW rp c (l1++l2)):=by rw [← y6];simp [encWs]
           simp only [h1c,h1u,h1v0,h1v1,lANil,lRR,q2 hta1,q2 hta2,
             bOS,bFT,↓reduceIte,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+1:=by simp;omega
             have hcov:Va (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have hc0:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
             have hor_u:(V0 (Va (v4 c (eW rp c (l1++l2))) (V9 (wC c (eL rp c a)) (wi c (eL rp c a)))) c.lok ||
                 z3 c (Yw (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))))=true:=by
               rcases qh hsub' hch_len with hcu | hcs
               . have h0u:=q6 hc hcu
                 simp only [qy,vo,qv hc,q168 hc] at h0u
                 rw [q7] at h0u;rw [h0u,q0];rfl
               . have h1s:=vt hc (by omega:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length<=11) hcs
                 simp only [qy,w1,qv hc,q200 hc] at h1s
                 have hcomm:Yw (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a)) =
                     Yw (wV1 c (eL rp c a)) (va c (eW rp c (l1++l2))):=by simp;omega
                 rw [hcomm,h1s];simp
             have hsurv:=hon _ htc hsub'
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [V1]
             simp only [hcov,q0,hor_u,← qv hc,hvw,hta3b,← kj,bTA];exact hsurv
           . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl
             rw [h03] at htc hsub'
             have hch_len:((invF a,0)::(a,0)::(l1++l2)).length=s'+2:=by simp;omega
             have hch_up:Va (v4 c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have h0u:=q6 hc (qf hsub' hch_len)
               simp only [qy,vo,qv hc] at h0u
               rw [← qq,q78 hc,q7] at h0u;exact h0u
             have hval0:=q15 hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hta0,q0,hch_up,hval0,← qv hc,hvw,← kj,bTA];exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (V0 (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
           apply q5
           have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [V1]
           have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [V1]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:=jq hc hsub';have hsurv:=hon _ htc hsub'
             split <;> simp only [hcov,q0,← qc,hvw,bTA,bOT]
             . left;left;left;exact hsurv
             . left;left;exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
                 rw [kv] at hcu;exact zp hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;right
               simp only [q2 htb1,bNF,hcov,hm2,q0,bTOR,← qc,hvw,htb3b,bTA]
               exact hsurv
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,htb3b,bTA];exact hsurv
               . right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,hvw,htb3b,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm1:=zp hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
               simp only [q2 hta1,bNF,hcov,hm1,q0,bTOR,← qc,hvw,hta3b,bTA]
               exact hsurv
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,hta3b,bTA];exact hsurv
               . left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,hvw,hta3b,bTA];exact hsurv
           . simp only [qk,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have htot_eq:zf c (eW rp c ((a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)))=zf c (eW rp c ws_b):=by
               have h1:zf c (eW rp c ws_b)=zf c (eW rp c ((a',ta')::(b',tb')::(l1++mid++l2))):=by
                 rw [hws];exact vu c ((ql l1 mid l2 _ _).map _)
               rw [h1];rfl
             have hval0:=kr hc hs hsub' hch_len;rw [htot_eq] at hval0
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte,bOT];right
             simp only [q2 hta1,q2 htb1,bNF,hval0,← qc,hvw,hta3b,htb3b,bTA]
             exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg Y7 hws;simp at this;omega
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (V0 (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,V1]
           have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [V1]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:=wq hc hsub';have hsurv:=hon _ htc hsub'
             split <;> simp only [hcov,q0,← q9,hvw,bTA,bOT,hwt_or]
             . left;left;left;exact hsurv
             . left;left;exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm2:V9 (Vv c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
                 rw [ku] at hcu;exact zn hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;right
               rw [hwt_or];simp only [qz htb0,hcov,hm2,q0,bTOR,← q9,hvw,bTA];exact hsurv
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
               . right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm1:=zn hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
               rw [hwt_or];simp only [qz hta0,hcov,hm1,q0,bTOR,← q9,hvw,bTA];exact hsurv
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
               . left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
           . have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have hch_len:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv=> by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
             have hval0:=k8 hc hs (TagRun.perm hch_perm hsub') (by rw [← hch_perm.length_eq];exact hch_len)
             have hsurv:=hon _ (htc.perm hch_perm) (TagRun.perm hch_perm hsub')
             simp only [hws_up,q0,↓reduceIte,bOT];right
             simp only [hta0,htb0,q0,hval0,← q9,hvw,bTA];exact hsurv
       | succ _ =>
         simp only [bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q126 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 pl hsp' rfl
           intro pl2 hpl2;unfold w5;dsimp only;rw [hpl2.pToList,q18];apply q5
           have h1c:Va (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           simp only [h1c,lANil,lRR,q2 hta1,q2 hta2,
             bNF,bTA,← qv hc,hvw,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:Va (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have hc0:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
             have hsurv:=hon _ htc hsub'
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [V1]
             simp only [hcov,q0,bTA,hta3b,← kj];exact hsurv
           . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl;rw [h03] at htc hsub'
             have hch_perm:((invF a,0)::(a,0)::(l1++l2)).Perm ((invF a,0)::ws_b) :=
               lPC _ (by rw [hws,hta0];exact List.perm_middle.symm)
             have hsurv:=hon _ (htc.perm hch_perm) (TagRun.perm hch_perm hsub')
             simp only [hta0,q0,bTA];exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
           apply q5
           have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [V1]
           have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [V1]
           simp only [q2 hta',q2 htb',bNF,bTA,← qc,hvw,bOT]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [jq hc hsub',q0,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             left;right;simp only [q2 htb1,bNF,hcov,q0,htb3b,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             left;left;right;simp only [q2 hta1,bNF,hcov,q0,hta3b,bTA];exact hon _ htc hsub'
           . simp only [qk,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e=> by have:=hka' e;cases this
             have htb1:tb'≠1:=fun e=> by have:=hkb' e;cases this
             right;simp only [q2 hta1,q2 htb1,bNF,hta3b,htb3b,bTA];exact hon _ htc hsub'
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩ :=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hsp':PListSpec c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.pToList]
           obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
           apply q4;apply q5
           have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [V1]
           simp only [q2 hta',q2 htb',bNF,bTA,← q9,hvw,bOT,hwt_or]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [wq hc hsub',q0,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             left;right;simp only [qz htb0,q0,hcov,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             left;left;right;simp only [qz hta0,q0,hcov,bTA];exact hon _ htc hsub'
           . have hta0:ta'=0:=Classical.byContradiction fun hne=> by have:=hka' hne;cases this
             have htb0:tb'=0:=Classical.byContradiction fun hne=> by have:=hkb' hne;cases this
             simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
             right;simp only [hta0,htb0,q0,bTA]
             exact hon _ (htc.perm hch_perm) (TagRun.perm hch_perm hsub')
lemma wj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:List (BFn n × Nat)}
   (htags:AllTagsLe3 ws_b)
   (htr:TR f (s+1) ws_b) :
   scanInline c s (eW rp c ws_b)=true:=by
 rw [wu]
 exact q17 hc hs htags htr (fun _=> true) (fun _ _ _=> rfl)
def ki {n:Nat}:Nat->List (BFn n × Nat)->BFn n × Nat
 | _,[]=> ((fun _=> false),0)
 | 0,a::_=> a
 | k+1,_::rest=> ki k rest
def yl {n:Nat}:Nat->List (BFn n × Nat)->List (BFn n × Nat)
 | _,[]=> []
 | 0,_::rest=> rest
 | k+1,a::rest=> a::yl k rest
def q136 {n:Nat} (code:Nat) (ws:List (BFn n × Nat)):List (BFn n × Nat) :=
 if V2 code 32 then
   let c:=Vl code 1;let i:=Vj c 1;let save:=V0 (V9 c 1) 1
   let (a,ta):=ki i ws;let wt:=if V0 ta 3 then 2 else 0
   let w:=invF a;let r:=yl i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   let rem:=Vl code 33
   let kb:=V0 (V9 rem 1) 1
   let ka:=V0 (V9 (Vj rem 1) 1) 1
   let conj:=V0 (V9 (Vj rem 2) 1) 1
   let (i,j):=q42 (Vj rem 3) 16 1
   let (a,ta):=ki i ws;let (b,tb):=ki j ws
   let r:=yl i (yl j ws)
   if conj then
     let wt:=if V0 ta 3||V0 tb 3 then 1 else 0
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (meetF a b,wt)::r2
   else
     let r1:=if kb then (b,if V0 tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if V0 ta 3 then 1 else 0)::r1 else r1
     (joinF a b,0)::r2
def q31 {n:Nat} (xs_b:List (BFn n × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->List (BFn n × Nat)
 | 0,_,_=> xs_b
 | d+1,s,j =>
   let e:=q192 (PT s) j;let code:=V9 e 1023
   if V0 code 0 then xs_b
   else q136 code (q31 xs_b PT d (Yw s 1) (V9 (Vj e 10) 8191))
def RgenB {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):List (BFn n × Nat) :=
 q31 xs_b PT (Vl cap s) s j
lemma q27 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
   jw i (encWs rows ws)=(encL rows (ki i ws).1,(ki i ws).2):=by
 induction i generalizing ws with
 | zero=> cases ws with | nil=> simp [jw,ki,encWs,q39] | cons _ _=> rfl
 | succ k ih=> cases ws with | nil=> simp [jw,ki,encWs,q39] | cons _ t=> exact ih t
lemma q28 {n:Nat} (rows:List Nat) (i:Nat) (ws:List (BFn n × Nat)) :
   q38 i (encWs rows ws)=encWs rows (yl i ws):=by
 induction i generalizing ws with
 | zero=> cases ws <;> rfl
 | succ k ih=> cases ws with | nil=> rfl | cons p t=> simp only [qy,q38,yl,ih]
lemma q153 {n:Nat} (rows:List Nat) (code:Nat) (ws:List (BFn n × Nat)) :
   q203 (2 ^ rows.length - 1) code (encWs rows ws)=encWs rows (q136 code ws):=by
 unfold q203 q136;simp only [v5]
 split
 . simp only [q27,q28];split <;> simp [encWs,q145]
 . simp only [q27,q28]
   split
   . cases V0 (V9 (Vl code 33) 1) 1 <;> cases V0 (V9 (Vj (Vl code 33) 1) 1) 1 <;> simp [encWs,q9]
   . cases V0 (V9 (Vl code 33) 1) 1 <;> cases V0 (V9 (Vj (Vl code 33) 1) 1) 1 <;> simp [encWs,qc]
lemma q119 {n:Nat} (rows:List Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (d s j:Nat) :
   q120 (2 ^ rows.length - 1) (encWs rows xs_b) PT d s j=encWs rows (q31 xs_b PT d s j):=by
 induction d generalizing s j with
 | zero=> rfl
 | succ d ih=> simp only [q120,q31,v5];split;rfl;rw [ih,q153]
lemma q102 {n:Nat} (rows:List Nat) (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
   Rgen (2 ^ rows.length - 1) cap (encWs rows xs_b) PT s j=encWs rows (RgenB cap xs_b PT s j) :=
 q119 rows xs_b PT (Vl cap s) s j
lemma q150 {n:Nat} (cap:Nat) (xs_b:List (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat) :
   Rgen (2 ^ (2 ^ n) - 1) cap (encTTWs n xs_b) PT s j=encTTWs n (RgenB cap xs_b PT s j):=by
 have hlen:(Yr (2 ^ n)).length=2 ^ n:=List.length_range
 simpa [encTTWs,encWs,encTT,hlen] using q102 (Yr (2 ^ n)) cap xs_b PT s j
lemma wm {n:Nat} (i:Nat) (ws:List (BFn n × Nat)):(yl i ws).Sublist ws:=by
 induction i generalizing ws with
 | zero=> cases ws with | nil=> exact List.Sublist.slnil | cons a t=> exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih=> cases ws with | nil=> exact List.Sublist.slnil | cons a t=> exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Bool) (x : α × Nat) (l:List (α × Nat))
   (hx:x.2<=3) (hl:AllTagsLe3 l):AllTagsLe3 (if b then x::l else l):=by
 intro p hp;cases b
 . exact hl p hp
 . rcases List.mem_cons.1 hp with rfl | h'
   . exact hx
   . exact hl p h'
lemma vn {α:Type} (x : α × Nat) (l:List (α × Nat))
   (hx:x.2<=3) (hl:AllTagsLe3 l):AllTagsLe3 (x::l):=by
 intro p hp;rcases List.mem_cons.1 hp with rfl | h';exact hx;exact hl p h'
lemma q43 {n:Nat} (code:Nat) {ws:List (BFn n × Nat)} (h:AllTagsLe3 ws) :
   AllTagsLe3 (q136 code ws):=by
 unfold q136
 have her:∀ i,AllTagsLe3 (yl i ws):=fun i p hp=> h p ((wm i ws).subset hp)
 have her2:∀ i j,AllTagsLe3 (yl i (yl j ws)):=fun i j p hp=> her j p ((wm i _).subset hp)
 split
 . dsimp only;split
   . exact vn _ _ (by split <;> omega) (vn _ _ (by omega) (her _))
   . exact vn _ _ (by split <;> omega) (her _)
 . dsimp only;split
   . exact vn _ _ (by split <;> omega)
       (vj _ _ _ (by omega) (vj _ _ _ (by omega) (her2 _ _)))
   . exact vn _ _ (by omega)
       (vj _ _ _ (by split <;> omega) (vj _ _ _ (by split <;> omega) (her2 _ _)))
lemma q59 {n:Nat} (cap:Nat) {xs_b:List (BFn n × Nat)} (h:AllTagsLe3 xs_b)
   (PT:Nat->Nat) (s j:Nat):AllTagsLe3 (RgenB cap xs_b PT s j):=by
 unfold RgenB;generalize Vl cap s=d
 induction d generalizing s j with
 | zero=> exact h
 | succ d ih=> simp only [q31];split;exact h;exact q43 _ (ih _ _)
lemma q195 (T h fuel lo hi:Nat) (hlo:lo < hi):q167 T h fuel lo hi < hi:=by
 induction fuel generalizing lo hi with
 | zero=> exact hlo
 | succ fuel ih =>
   simp only [q167,v5];split
   . rename_i hle;have hle':lo+2<=hi:=Eq.mp V3 hle
     have hdiv:Nat.div (Yw lo hi) 2=(lo+hi) / 2:=rfl
     have hmid_lt:Nat.div (Yw lo hi) 2 < hi:=by rw [hdiv];omega
     have hlo_lt_mid:lo < Nat.div (Yw lo hi) 2:=by rw [hdiv];omega
     split;exact ih _ hi hmid_lt;exact lt_trans (ih lo _ hlo_lt_mid) hmid_lt
   . exact hlo
lemma j8 (NN FL HT:Nat->Nat) (s h:Nat) (hne:q85 NN FL HT s h≠999999) :
   q85 NN FL HT s h < NN s:=by
 unfold q85 at hne ⊢;simp only [v5] at hne ⊢
 cases hz:V0 (NN s) 0
 . rw [hz] at hne;simp only [bFT,↓reduceIte] at hne ⊢
   have hpos : 0 < NN s:=by have:=y3 hz;omega
   cases hm:V0 (q205 (HT s) (q167 (HT s) h (FL s) 0 (NN s))) h
   . rw [hm] at hne;simp only [bFT,↓reduceIte] at hne;exact absurd rfl hne
   . simp only [↓reduceIte];exact q195 (HT s) h (FL s) 0 (NN s) hpos
 . rw [hz] at hne;exact absurd rfl hne
lemma q181 (a b:Nat × Nat):twEq a b=true ↔ a=b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp [twEq,V1]
lemma q142 (x:Nat × Nat) (bs bs':List (Nat × Nat)) (h:jy x bs=some bs'):bs.Perm (x::bs'):=by
 induction bs generalizing bs' with
 | nil=> simp [jy] at h
 | cons a t ih =>
   simp only [jy] at h;split at h
   . rename_i heq;cases h;rw [(q181 x a).1 heq]
   . cases he:jy x t with
     | none=> rw [he] at h;cases h
     | some r=> rw [he] at h;cases h;exact (lPC a (ih r he)).trans (List.Perm.swap x a r)
lemma y5 (xs ys:List (Nat × Nat)) (h:jk xs ys=true):xs.Perm ys:=by
 induction xs generalizing ys with
 | nil=> cases ys with | nil=> exact List.Perm.nil | cons _ _=> simp [jk] at h
 | cons a t ih =>
   simp only [jk] at h
   cases he:jy a ys with
   | none=> rw [he] at h;cases h
   | some ys' => rw [he] at h;exact (lPC a (ih ys' h)).trans (q142 a ys ys' he).symm
lemma q113 (x:Nat × Nat) (xs:List (Nat × Nat)):(q62 x xs).Perm (x::xs):=by
 induction xs with | nil=> exact lPR _ | cons a t ih=> simp only [q62];split;exact lPR _;exact (lPC a ih).trans (List.Perm.swap x a t)
lemma q64 (xs:List (Nat × Nat)):(q125 xs).Perm xs:=by
 induction xs with | nil=> exact List.Perm.nil | cons a t ih=> exact (q113 a (q125 t)).trans (lPC a ih)
lemma kg {n:Nat} (rp shTT:Nat) (ws:List (BFn n × Nat)) :
   q72 shTT (encWs (allRows n rp shTT) ws)=encTTWs n ws:=by
 induction ws with
 | nil=> rfl
 | cons p t ih =>
   rcases p with ⟨g,tg⟩;simp only [qy,q49,q72,v5,ih]
   have hsh:=q116 (n:=n) (q106 rp shTT) g
   rw [jj rp shTT] at hsh;rw [allRows,hsh]
lemma yk {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g) (ws:List (BFn n × Nat)) :
   ∃ π:(Fin n->Bool)->(Fin n->Bool),Jf π/\(∀ x,f (π x)=f x) /\
     wx g (encTTWs n ws)=encTTWs n (ws.map fun p=> ((fun x=> p.1 (π x)),p.2)):=by
 obtain ⟨π,hbij,hfix,happ⟩:=hg;refine ⟨π,hbij,hfix,?_⟩
 induction ws with | nil=> rfl | cons p t ih=> rcases p with ⟨h,tg⟩;simp only [q49,lMC,wx,v5,happ,ih]
lemma yv {α β:Type} {f : α->β} (hf:Jg f) :
   ∀ {xs ys:List α},(xs.map f).Perm (ys.map f)->xs.Perm ys
 | [],ys,hp=> by cases ys with | nil=> exact List.Perm.nil | cons _ _=> exact absurd hp.length_eq (by simp)
 | x::xs,ys,hp=> by
   have hmem:f x ∈ ys.map f:=hp.subset (by simp)
   obtain ⟨y,hy,heq⟩:=List.mem_map.1 hmem
   have hxy:y=x:=hf heq;subst hxy
   obtain ⟨l1,l2,rfl⟩:=Js hy
   have hp2:(f y::xs.map f).Perm (f y::(l1++l2).map f) :=
     hp.trans (by simpa [lMA] using (lPM (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
   exact (lPC y (yv hf (List.Perm.cons_inv hp2))).trans List.perm_middle.symm
lemma zv {n:Nat} (xs ys:List (BFn n × Nat)):(encTTWs n xs).Perm (encTTWs n ys) ↔ xs.Perm ys:=by
 constructor
 . intro hp
   have hinj:Jg (fun p:BFn n × Nat=> (encTT n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e=> by
     simp only [Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
   exact yv hinj hp
 . exact fun hp=> hp.map _
lemma q19 {n:Nat} {f:BFn n} {g:List (Nat × Nat × Nat × Nat)} (hg:vh f g)
   (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (encTTWs n ws_b)) :
   ∃ π:(Fin n->Bool)->(Fin n->Bool),Jf π/\(∀ x,f (π x)=f x) /\
     (q69 g ws).Perm (encTTWs n (ws_b.map fun p=> ((fun x=> p.1 (π x)),p.2))):=by
 unfold q69;dsimp only;split
 . obtain ⟨π,hbij,hfix,hmg⟩:=yk hg ws_b;refine ⟨π,hbij,hfix,?_⟩
   have hmap_eq:∀ l,wx g l=l.map (fun p=> (ym g p.1,p.2)):=fun l=> by
     induction l with | nil=> rfl | cons p t ih=> simp [wx,v5,ih]
   have hmgp:(wx g ws).Perm (wx g (encTTWs n ws_b)):=by rw [hmap_eq,hmap_eq];exact hp.map _
   exact (q64 _).trans (hmgp.trans (by rw [hmg]))
 . exact ⟨id,Jh,fun _=> rfl,by simpa using hp⟩
lemma q20 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws:List (Nat × Nat)) (ws_b:List (BFn n × Nat)) (hp:ws.Perm (encTTWs n ws_b)) :
   ∃ π:(Fin n->Bool)->(Fin n->Bool),Jf π/\(∀ x,f (π x)=f x) /\
     (q35 gens ws).Perm (encTTWs n (ws_b.map fun p=> ((fun x=> p.1 (π x)),p.2))):=by
 induction gens generalizing ws ws_b with
 | nil=> exact ⟨id,Jh,fun _=> rfl,by simpa [q35] using hp⟩
 | cons g rest ih =>
   obtain ⟨π1,hb1,hf1,hp1⟩:=q19 (hgens g (by simp)) ws ws_b hp
   obtain ⟨π2,hb2,hf2,hp2⟩:=ih (fun g' hm=> hgens g' (Yi g hm)) (q69 g ws) _ hp1
   exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=> by simp [hf1,hf2],by simpa [q35,lMMp,fCD] using hp2⟩
lemma q152 {n:Nat} {f:BFn n} (gens:List (List (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws_b:List (BFn n × Nat)) :
   ∃ π:(Fin n->Bool)->(Fin n->Bool),Jf π/\(∀ x,f (π x)=f x) /\
     (q186 gens (encTTWs n ws_b)).Perm (encTTWs n (ws_b.map fun p=> ((fun x=> p.1 (π x)),p.2))):=by
 unfold q186;have hs0:=q64 (encTTWs n ws_b)
 cases gens with
 | nil=> exact ⟨id,Jh,fun _=> rfl,by simpa using hs0⟩
 | cons g rest =>
   cases rest with
   | nil=> exact q19 (hgens g (by simp)) _ ws_b hs0
   | cons g2 rest2 =>
     obtain ⟨π1,hb1,hf1,hp1⟩:=q20 (g::g2::rest2) hgens _ ws_b hs0
     obtain ⟨π2,hb2,hf2,hp2⟩:=q20 (g::g2::rest2) hgens _ _ hp1
     exact ⟨π1 ∘ π2,hb1.comp hb2,fun x=> by simp [hf1,hf2],by simpa [lMMp,fCD] using hp2⟩
def w2 {n:Nat} (f:BFn n) (rows:List Nat) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->List (BFn n × Nat)) (findFn:Nat->List (Nat × Nat)->Bool):Prop :=
 ∀ s zs_b,findFn s (encWs rows zs_b)=true ->
   ∃ j < NN s,∃ π:(Fin n->Bool)->(Fin n->Bool),
     Jf π/\(∀ x,f (π x)=f x) /\
     (zs_b.map fun p=> ((fun x=> p.1 (π x)),p.2)).Perm (R_bfn s j)
lemma q86 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (g0:List (Nat × Nat × Nat × Nat)) (hg0:vh f g0) (NN FL HT:Nat->Nat)
   (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=encTTWs n (R_bfn s j)) :
   w2 f (allRows n rp shTT) NN R_bfn (findAut2 shTT salt g0 Rtt NN FL HT):=by
 intro s zs_b h;unfold findAut2 at h;simp only [v5,kg] at h
 split at h
 . rename_i h0;simp only [bAT,bNT,zh] at h0
   obtain ⟨hne,hpeq⟩:=h0;rw [hRtt] at hpeq
   exact ⟨_,j8 NN FL HT s _ hne,id,Jh,fun _=> rfl,
     by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
 . simp only [bAT,bNT,zh] at h
   obtain ⟨hne,hpeq⟩:=h;obtain ⟨π,hbij,hfix,hmg⟩:=yk hg0 zs_b
   rw [hmg] at hne hpeq;rw [hRtt] at hpeq
   exact ⟨_,j8 NN FL HT s _ hne,π,hbij,hfix,(zv _ _).1 (y5 _ _ hpeq)⟩
lemma q37 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (path:List (List (Nat × Nat × Nat × Nat))) (hpath:∀ g ∈ path,vh f g)
   (NN FL HT:Nat->Nat) (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=encTTWs n (R_bfn s j)) :
   w2 f (allRows n rp shTT) NN R_bfn (findAutPath shTT salt path Rtt NN FL HT):=by
 have hloop:∀ p:List (List (Nat × Nat × Nat × Nat)),(∀ g ∈ p,vh f g)->∀ s (zs_b:List (BFn n × Nat)),
     vm salt Rtt NN FL HT s p (encTTWs n zs_b)=true ->
     ∃ j < NN s,∃ π:(Fin n->Bool)->(Fin n->Bool),Jf π/\(∀ x,f (π x)=f x) /\
       (zs_b.map fun q=> ((fun x=> q.1 (π x)),q.2)).Perm (R_bfn s j):=by
   intro p;induction p with
   | nil =>
     intro _ s zs_b h
     simp only [vm,v5,bAT,bNT,zh] at h
     obtain ⟨hne,hpeq⟩:=h;rw [hRtt] at hpeq
     exact ⟨_,j8 NN FL HT s _ hne,id,Jh,fun _=> rfl,
       by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
   | cons g rest ih =>
     intro hp s zs_b h;simp only [vm,v5] at h
     split at h
     . rename_i h0;simp only [bAT,bNT,zh] at h0
       obtain ⟨hne,hpeq⟩:=h0;rw [hRtt] at hpeq
       exact ⟨_,j8 NN FL HT s _ hne,id,Jh,fun _=> rfl,
         by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
     . obtain ⟨π1,hb1,hf1,hmg⟩:=yk (hp g (by simp)) zs_b;rw [hmg] at h
       obtain ⟨j,hj,π2,hb2,hf2,hperm⟩:=ih (fun g' hm=> hp g' (Yi g hm)) s _ h
       exact ⟨j,hj,π1 ∘ π2,hb1.comp hb2,fun x=> by simp [hf1,hf2],by simpa [lMMp,fCD] using hperm⟩
 intro s zs_b h;unfold findAutPath at h;rw [kg] at h;exact hloop path hpath s zs_b h
lemma q55 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (gens:List (List (Nat × Nat × Nat × Nat))) (hgens:∀ g ∈ gens,vh f g)
   (aut:Nat->List (Nat × Nat × Nat × Nat)) (haut:∀ k,vh f (aut k))
   (NN FL HT PT:Nat->Nat) (R_bfn:Nat->Nat->List (BFn n × Nat)) (Rtt:Nat->Nat->List (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=encTTWs n (R_bfn s j)) :
   w2 f (allRows n rp shTT) NN R_bfn (findAutGen shTT salt gens aut Rtt NN FL HT PT):=by
 intro s zs_b h;unfold findAutGen at h;simp only [v5,kg] at h
 split at h;· cases h
 . rename_i hne_b
   have hne:=y3 (Bool.eq_false_iff.2 hne_b)
   set j:=q85 NN FL HT s (q75 salt (q186 gens (encTTWs n zs_b)))
   have hj:j < NN s:=j8 NN FL HT s _ hne
   set aidx:=Vj (q192 (PT s) j) 23
   obtain ⟨π1,hb1,hf1,hori⟩:=q152 gens hgens zs_b
   obtain ⟨π2,hb2,hf2,hmg⟩:=yk (haut aidx) (R_bfn s j)
   rw [hRtt,hmg] at h
   have hperm_b:=(zv _ _).1 (hori.symm.trans (y5 _ _ h))
   obtain ⟨π2_inv,hleft,hright⟩:=Function.bijective_iff_has_inverse.1 hb2
   have hinv_bij:Jf π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,hright,hleft⟩
   have hinv_fix:∀ x,f (π2_inv x)=f x:=fun x=> by have:=hf2 (π2_inv x);rw [hright x] at this;exact this.symm
   refine ⟨j,hj,π1 ∘ π2_inv,hb1.comp hinv_bij,fun x=> by simp [hf1,hinv_fix],?_⟩
   have hmap_inv:=hperm_b.map (fun p:BFn n × Nat=> ((fun x=> p.1 (π2_inv x)),p.2))
   have hrhs:(((R_bfn s j).map fun p=> ((fun x=> p.1 (π2 x)),p.2)).map fun p=> ((fun x=> p.1 (π2_inv x)),p.2))=R_bfn s j:=by
     rw [lMMp]
     have hfg:((fun p:BFn n × Nat=> ((fun x=> p.1 (π2_inv x)),p.2)) ∘ fun p:BFn n × Nat=> ((fun x=> p.1 (π2 x)),p.2))=id:=by
       funext ⟨g,tg⟩;simp only [fCD,id];congr 1;funext x;exact congrArg g (hright x)
     rw [hfg,List.map_id]
   rw [hrhs] at hmap_inv
   simpa [lMMp,fCD] using hmap_inv
lemma span_sound (P:Nat->Bool) (len start:Nat) (h:span P len start=true) :
   ∀ i,start<=i->i < start+len->P i=true:=by
 induction len generalizing start with
 | zero=> intro i h1 h2;omega
 | succ m ih =>
   simp only [span,bAT] at h;intro i h1 h2
   by_cases heq:i=start
   . subst heq;exact h.1
   . exact ih (start+1) h.2 i (by omega) (by omega)
lemma q179 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (cap:Nat) (hcap:cap<=11) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->List (BFn n × Nat)) (R:Nat->Nat->List (Nat × Nat))
   (hR:∀ s j,R s j=eW rp c (R_bfn s j))
   (hTags:∀ s j,AllTagsLe3 (R_bfn s j))
   (findFn:Nat->List (Nat × Nat)->Bool)
   (hFind:w2 f (aR n rp c) NN R_bfn findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn R s i=true) :
   ∀ s ≤ cap,∀ i < NN s,
     ¬ TR f s (R_bfn s i):=by
 intro s;induction s with
 | zero =>
   intro _ i hi htr;have hb:=hBar 0 (nZL cap) i hi;obtain ⟨tg,heq⟩:=htr.inv_zero
   simp only [bar,hR,heq,encWs,lMC,Yf,hc.goalv_eq,q0] at hb;cases hb
 | succ s ih =>
   intro hs i hi htr
   have hih:=ih (by omega)
   have hb:=hBar (s+1) hs i hi
   simp only [bar,v8] at hb
   have hscan_false:scanAll c s (R (s+1) i)
       (fun zs=> !(findFn s zs)&&(V0 s 0||scanInline c (Vl s 1) zs))=false:=by simpa using hb
   have hscan_true:scanAll c s (eW rp c (R_bfn (s+1) i))
       (fun zs=> !(findFn s zs)&&(V0 s 0||scanInline c (Vl s 1) zs))=true:=by
     apply q17 hc (by omega:s<=10) (hTags (s+1) i) htr
     intro zs_b hzt htr_z
     have hnf:findFn s (eW rp c zs_b)=false:=by
       cases hf:findFn s (eW rp c zs_b)
       . rfl
       . exfalso;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s zs_b hf
         exact hih j hj (TagRun.perm hperm (wp π hbij hfix htr_z))
     simp only [hnf,bNF,bTA]
     cases s with
     | zero=> rfl
     | succ s' =>
       simp only [q2 (Nat.succ_ne_zero s'),Bool.false_or]
       exact wj hc (by omega:s'<=10) hzt htr_z
   rw [hR,hscan_true] at hscan_false;cases hscan_false
def checkGenList (n:Nat) (f:BFn n):List (List (Nat × Nat × Nat × Nat))->List (List (Nat × Nat))->Bool
 | [],[]=> true
 | sw::sws,ps::pss =>
   kq n ps&&(q163 n ps==sw)&&(ym sw (encTT n f)==encTT n f)&&checkGenList n f sws pss
 | _,_=> false
lemma ye (n:Nat) (f:BFn n) (gsw:List (List (Nat × Nat × Nat × Nat)))
   (gsp:List (List (Nat × Nat))) (h:checkGenList n f gsw gsp=true) :
   ∀ sw ∈ gsw,vh f sw:=by
 induction gsw generalizing gsp with
 | nil=> intro _ hm;cases hm
 | cons sw sws ih =>
   cases gsp with
   | nil=> simp [checkGenList] at h
   | cons ps pss =>
     simp only [checkGenList,bAT,beq_iff_eq] at h
     obtain ⟨⟨⟨hv,hmk⟩,hfix⟩,hrest⟩:=h
     intro g hg;rcases List.mem_cons.1 hg with rfl | hg2
     . rw [← hmk] at hfix ⊢;exact kw f ps hv hfix
     . exact ih pss hrest g hg2
def checkAutFn (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat))):Bool :=
 (Yr autp.length).all fun i =>
   let ps:=autp.getD i []
   kq n ps&&(q163 n ps==aut i)&&(ym (aut i) (encTT n f)==encTT n f)
lemma q58 (n:Nat) (f:BFn n) (aut:Nat->List (Nat × Nat × Nat × Nat))
   (autp:List (List (Nat × Nat))) (h:checkAutFn n f aut autp=true) (hdef:∀ i ≥ autp.length,aut i=[]) :
   ∀ i,vh f (aut i):=by
 intro i;by_cases hi:i < autp.length
 . have h1:=List.all_eq_true.1 h i (List.mem_range.2 hi)
   simp only [bAT,beq_iff_eq] at h1
   obtain ⟨⟨hv,hmk⟩,hfix⟩:=h1;rw [← hmk] at hfix ⊢;exact kw f (autp.getD i []) hv hfix
 . rw [hdef i (by omega)];exact q138 f
def w8 (n:Nat) (f:BFn n):Bool :=
 let t:=encTT n f;!(V0 t 0)&&!(V0 t (2 ^ (2 ^ n) - 1))
lemma ju (n:Nat) (f:BFn n) (h:w8 n f=true) :
   ∃ y y':Fin n->Bool,f y≠f y':=by
 unfold w8 at h;simp only [bAT,bNT,zh] at h
 obtain ⟨hne0,hne1⟩:=h
 have hex1:∃ r < 2 ^ n,f (q1 n r)=true:=by
   by_contra hall;push Not at hall;apply hne0;apply nEQ;intro r
   rw [vr,nZT];split;exact Bool.eq_false_iff.2 (hall r ‹_›);rfl
 have hex0:∃ r < 2 ^ n,f (q1 n r)=false:=by
   by_contra hall;push Not at hall;apply hne1;apply nEQ;intro r
   rw [vr,nTB];split
   . rename_i hr;have:f (q1 n r)=true:=by cases hf:f (q1 n r);exact absurd hf (hall r hr);rfl
     simp [hr,this]
   . rename_i hr;simp [hr]
 obtain ⟨r1,_,h1⟩:=hex1;obtain ⟨r0,_,h0⟩:=hex0
 exact ⟨q1 n r1,q1 n r0,by rw [h1,h0];decide⟩
def q77 (n:Nat) (f:BFn n):Bool :=
 (Jv n).all fun v =>
   (Yr (2 ^ n)).any fun r=> let x:=q1 n r;f (Ji x v (!x v))!=f x
lemma q44 (n:Nat) (f:BFn n) (h:q77 n f=true) :
   ∀ v:Fin n,∃ x:Fin n->Bool,f (Ji x v (!x v))≠f x:=by
 intro v;have h1:=List.all_eq_true.1 h v (Yk v)
 obtain ⟨r,_,hr⟩:=List.any_eq_true.1 h1;exact ⟨q1 n r,bne_iff_ne.1 hr⟩
def q147 (c:Cfg) (findFn:Nat->List (Nat × Nat)->Bool) (xs:List (Nat × Nat)) (s0:Nat):Bool :=
 findFn s0 xs||!(V0 s0 0||scanInline c (Vl s0 1) xs)
def verifyBase (n cap:Nat) (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (findFn:Nat->List (Nat × Nat)->Bool):Bool :=
 let rows:=aR n rp c
 let xs_b:=Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)
 V2 cap 11&&w3 n f rp c&&w8 n f&&q77 n f &&
 ((Jv n).all fun i=> V2 (initTags i) 3) &&
 (xs==encWs rows xs_b)&&(xstt==encTTWs n xs_b) &&
 ((Yr (cap+1)).all fun s0=> Nat.blt (Yw s0 1) n||q147 c findFn xs s0)
lemma prove_base {n cap:Nat} (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (NN PT:Nat->Nat) (findFn:Nat->List (Nat × Nat)->Bool)
   (hBase:verifyBase n cap f rp c initTags xs xstt findFn=true)
   (hFind:w2 f (aR n rp c) NN
     (RgenB cap (Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)) PT) findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 2<=s')) :
   ∀ t:Nat,H n f t->cap+1<=t:=by
 unfold verifyBase at hBase
 simp only [bAT,V3,beq_iff_eq] at hBase
 rcases hBase with ⟨⟨⟨⟨⟨⟨⟨hcap,hcfg_b⟩,hnc_b⟩,hdep_b⟩,htags_b⟩,hxs⟩,hxstt⟩,hroots⟩
 have hc:=jn n f rp c hcfg_b
 have hnc:=ju n f hnc_b
 have hdep:=q44 n f hdep_b
 set xs_b:List (BFn n × Nat):=Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)
 have hTags_xs:AllTagsLe3 xs_b:=fun p hp=> by
   rw [List.mem_ofFn] at hp;obtain ⟨i,rfl⟩:=hp
   exact Eq.mp V3 (List.all_eq_true.1 htags_b i (Yk i))
 have hlen_rows:=zl n rp c.shTT
 have hR:∀ s j,Rgen c.all1v cap xs PT s j=eW rp c (RgenB cap xs_b PT s j):=fun s j=> by
   rw [hxs,hc.all1v_eq,← hlen_rows,q102]
 have hNoRun:=q179 hc cap hcap NN (RgenB cap xs_b PT) (Rgen c.all1v cap xs PT) hR
   (fun s j=> q59 cap hTags_xs PT s j) findFn hFind hBar
 intro t hcirc;by_contra hlt;have hle:t<=cap:=by omega
 obtain ⟨s0,hs0,htr⟩:=q88 f cap initTags hnc hdep htag t hle hcirc
 have hroot:=List.all_eq_true.1 hroots s0 (List.mem_range.2 (by omega))
 simp only [bOT] at hroot
 rcases hroot with hlen_small | hchk
 . have hlt_n:s0+1 < n:=by simpa [Nat.blt_eq,v8] using hlen_small
   have htr_len:n<=s0+1:=by simpa using htr.len_le
   omega
 . unfold q147 at hchk;simp only [bOT] at hchk
   rcases hchk with hfound | hkill
   . rw [hxs] at hfound;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s0 xs_b hfound
     exact hNoRun s0 hs0 j hj (TagRun.perm hperm (wp π hbij hfix htr))
   . simp only [bNT,J4,zh] at hkill
     obtain ⟨hs0_nz,hinl_f⟩:=hkill
     cases s0 with
     | zero=> exact hs0_nz rfl
     | succ s' =>
       rw [hxs] at hinl_f;have hinl_t:=wj hc (by omega:s'<=10) hTags_xs htr
       change scanInline c s' (eW rp c xs_b)=false at hinl_f
       rw [hinl_t] at hinl_f;cases hinl_f
lemma Rgen_encTTWs_eq {n all1tt cap:Nat} (hall:all1tt=2 ^ 2 ^ n - 1)
   (xs_b:List (BFn n × Nat)) (xstt:List (Nat × Nat)) (hxs:xstt=encTTWs n xs_b)
   (PT:Nat->Nat) (s j:Nat) :
   Rgen all1tt cap xstt PT s j=encTTWs n (RgenB cap xs_b PT s j):=by
 rw [hall,hxs];exact q150 cap xs_b PT s j
lemma span_all_sound {P:Nat->Nat->Bool} {cap:Nat} {NN:Nat->Nat}
   (h:(Yr (cap+1)).all (fun s=> span (P s) (NN s) 0)=true) :
   ∀ s ≤ cap,∀ i < NN s,P s i=true:=fun s hs i hi =>
 span_sound (P s) (NN s) 0 (List.all_eq_true.1 h s (List.mem_range.2 (by omega))) i (nZL _) (by omega)
lemma span_chunk3 {P:Nat->Bool} {a b d:Nat}
   (h1:span P a 0=true) (h2:span P b a=true) (h3:span P (d - (a+b)) (a+b)=true) :
   ∀ i < d,P i=true:=fun i hi=> by
 by_cases h1i:i < a
 . exact span_sound P a 0 h1 i (nZL _) (by omega)
 . by_cases h2i:i < a+b
   . exact span_sound P b a h2 i (by omega) (by omega)
   . exact span_sound P (d - (a+b)) (a+b) h3 i (by omega) (by omega)
lemma fun_eq_of_encTT {n:Nat} (f g:BFn n) (h:V0 (encTT n f) (encTT n g)=true):f=g :=
 yc (Eq.mp V1 h)
lemma prove_base2 {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (g0:List (Nat × Nat × Nat × Nat)) (g0p:List (Nat × Nat))
   (NN FL HT PT:Nat->Nat)
   (hall:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=encTTWs n (Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)))
   (hg0:checkGenList n f [g0] [g0p]=true)
   (hBase:verifyBase n cap f rp c initTags xs xstt
     (findAut2 c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (findAut2 c.shTT salt g0 (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 2<=s')) :
   ∀ t:Nat,H n f t->cap+1<=t :=
 prove_base f rp c initTags xs xstt NN PT _ hBase
   (q86 f rp c.shTT salt g0 (ye n f [g0] [g0p] hg0 g0 (by simp))
     NN FL HT _ _ (Rgen_encTTWs_eq hall _ xstt hxstt PT)) hBar htag
lemma prove_basePath {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (gsw path:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (hall:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=encTTWs n (Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)))
   (hgen:checkGenList n f gsw gsp=true)
   (hsub:path.all (fun g=> gsw.contains g)=true)
   (hBase:verifyBase n cap f rp c initTags xs xstt
     (findAutPath c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (findAutPath c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 2<=s')) :
   ∀ t:Nat,H n f t->cap+1<=t:=by
 have hg:=ye n f gsw gsp hgen
 have hp:∀ g ∈ path,vh f g:=fun g hgp =>
   hg g (List.contains_iff_mem.1 (List.all_eq_true.1 hsub g hgp))
 exact prove_base f rp c initTags xs xstt NN PT _ hBase
   (q37 f rp c.shTT salt path hp NN FL HT _ _ (Rgen_encTTWs_eq hall _ xstt hxstt PT)) hBar htag
lemma prove_baseGen {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fin n->Nat)
   (xs xstt:List (Nat × Nat)) (gsw:List (List (Nat × Nat × Nat × Nat))) (gsp:List (List (Nat × Nat)))
   (aut:Nat->List (Nat × Nat × Nat × Nat)) (autp:List (List (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (hall:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=encTTWs n (Yo fun i:Fin n=> ((fun x:Fin n->Bool=> x i),initTags i)))
   (hgen:checkGenList n f gsw gsp=true)
   (haut:checkAutFn n f aut autp=true)
   (hdef:∀ i ≥ autp.length,aut i=[])
   (hBase:verifyBase n cap f rp c initTags xs xstt
     (findAutGen c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (findAutGen c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fin n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H n (fun x=> f (Ji x v false)) s'->cap - 2<=s')) :
   ∀ t:Nat,H n f t->cap+1<=t :=
 prove_base f rp c initTags xs xstt NN PT _ hBase
   (q55 f rp c.shTT salt gsw (ye n f gsw gsp hgen)
     aut (q58 n f aut autp haut hdef) NN FL HT PT _ _ (Rgen_encTTWs_eq hall _ xstt hxstt PT)) hBar htag
structure BaseEntry where
 k:Nat
 E:List (Fin k × Fin k)
 lb:Nat
def BaseTableOk (bs:List BaseEntry):Prop :=
 ∀ b ∈ bs,∀ s:Nat,H b.k (gfn [] b.E) s->b.lb<=s
def q61 {n:Nat}:List (Fin n)->Bool
 | []=> true
 | a::t=> !t.contains a&&q61 t
lemma q83 {n:Nat} (l:List (Fin n)) (h:q61 l=true):l.Nodup:=by
 induction l with
 | nil=> exact List.nodup_nil
 | cons a t ih =>
   simp only [q61,bAT,bNT] at h
   exact List.nodup_cons.2 ⟨by simpa [Jt] using h.1,ih h.2⟩
inductive GTree (n:Nat) where
 | emp
 | base (idx:Nat) (π:List Nat)
 | f0 (p:Fin n) (t:GTree n)
 | f1 (p:Fin n) (t:GTree n)
 | b2 (p:Fin n) (t0 t1:GTree n)
def checkGTree (bs:List BaseEntry) (n:Nat)
   (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat):GTree (n+1)->Bool
 | GTree.emp=> E.isEmpty&&q61 A&&V2 req (A.length - 1)
 | GTree.base idx π =>
   match bs[idx]? with
   | none=> false
   | some b =>
     if h : 0 < b.k then
       A.isEmpty&&V2 req b.lb &&
       isoCheck E b.E (fun i=> ⟨π.getD i.1 0 % b.k,Vd _ h⟩)
     else false
 | GTree.f0 p t =>
   let A':=fix0A A p;let E':=fix0E E p
   depCheck A E p&&(!A'.isEmpty||!E'.isEmpty)&&checkGTree bs n A' E' (req - 1) t
 | GTree.f1 p t =>
   let A':=fix1A A E p;let E':=fix1E A E p
   depCheck A E p&&!A.contains p&&E.all (fun e=> e.1!=e.2) &&
     (!A'.isEmpty||!E'.isEmpty)&&checkGTree bs n A' E' (req - 1) t
 | GTree.b2 p t0 t1 =>
   let A0:=fix0A A p;let E0:=fix0E E p
   let A1:=fix1A A E p;let E1:=fix1E A E p
   depCheck A E p&&!A.contains p&&E.all (fun e=> e.1!=e.2) &&
     (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty) &&
     checkGTree bs n A0 E0 (req - 2) t0&&checkGTree bs n A1 E1 (req - 2) t1
lemma checkGTree_sound (bs:List BaseEntry) (hbs:BaseTableOk bs) {n:Nat}
   (t:GTree (n+1)) (A:List (Fin (n+1))) (E:List (Fin (n+1) × Fin (n+1))) (req:Nat)
   (h:checkGTree bs n A E req t=true) :
   ∀ s:Nat,H (n+1) (gfn A E) s->req<=s:=by
 induction t generalizing A E req with
 | emp =>
   simp only [checkGTree,bAT,List.isEmpty_iff] at h
   rcases h with ⟨⟨rfl,hnd⟩,hle⟩
   intro s hs;have h1:=q176 A (q83 A hnd) s hs
   have h2:req<=A.length - 1:=Eq.mp V3 hle;omega
 | base idx π =>
   unfold checkGTree at h
   cases hb:bs[idx]? with
   | none=> rw [hb] at h;cases h
   | some b =>
     rw [hb] at h;dsimp only at h
     split at h
     . rename_i hk
       simp only [bAT,List.isEmpty_iff] at h
       rcases h with ⟨⟨rfl,hle⟩,hiso⟩
       have hbmem:b ∈ bs:=List.mem_of_getElem? hb
       intro s hs
       have h1:=q191 E b.E (fun i=> ⟨π.getD i.1 0 % b.k,Vd _ hk⟩) hiso (hbs b hbmem) s hs
       have h2:req<=b.lb:=Eq.mp V3 hle;omega
     . cases h
 | f0 p t ih =>
   simp only [checkGTree,bAT] at h
   rcases h with ⟨⟨hdep,hnc⟩,hsub⟩
   intro s hs;have h1:=q190 A E p (fix0A A p) (fix0E E p) (req - 1) hdep rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | f1 p t ih =>
   simp only [checkGTree,bAT] at h
   rcases h with ⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc⟩,hsub⟩
   intro s hs;have h1:=q189 A E p (fix1A A E p) (fix1E A E p) (req - 1) hdep hpA hloop rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | b2 p t0 t1 ih0 ih1 =>
   simp only [checkGTree,bAT] at h
   rcases h with ⟨⟨⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc0⟩,hnc1⟩,hsub0⟩,hsub1⟩
   intro s hs
   have h1:=q155 A E p (fix0A A p) (fix0E E p) (fix1A A E p) (fix1E A E p) (req - 2)
     hdep hpA hloop rfl rfl rfl rfl hnc0 hnc1 (ih0 _ _ _ hsub0) (ih1 _ _ _ hsub1) s hs;omega
def checkTags (bs:List BaseEntry) (n cap:Nat) (E:List (Fin (n+1) × Fin (n+1)))
   (initTags:Fin (n+1)->Nat) (trees:List (GTree (n+1))):Bool :=
 (Jv (n+1)).all fun v =>
   let tg:=initTags v
   let E0:=fix0E E v
   let tr:=trees.getD v.1 GTree.emp
   V0 tg 0 ||
   (V0 tg 1&&!E0.isEmpty&&checkGTree bs n [] E0 (cap - 1) tr) ||
   (V0 tg 3&&!E0.isEmpty&&checkGTree bs n [] E0 (cap - 2) tr)
lemma checkTags_sound (bs:List BaseEntry) (hbs:BaseTableOk bs) {n cap:Nat}
   (f:BFn (n+1)) (E:List (Fin (n+1) × Fin (n+1))) (initTags:Fin (n+1)->Nat)
   (trees:List (GTree (n+1)))
   (hf:V0 (encTT (n+1) f) (encTT (n+1) (gfn [] E))=true)
   (h:checkTags bs n cap E initTags trees=true) :
   ∀ v:Fin (n+1),initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H (n+1) (fun x=> f (Ji x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Ji x v false)≠f (Ji y v false)) /\
       ∀ s',H (n+1) (fun x=> f (Ji x v false)) s'->cap - 2<=s'):=by
 have hfeq:f=gfn [] E:=fun_eq_of_encTT _ _ hf
 intro v
 have hv:=List.all_eq_true.1 h v (Yk v)
 simp only [bOT,bAT] at hv
 rcases hv with (h0 | ⟨⟨h1,hnc⟩,htr⟩) | ⟨⟨h3,hnc⟩,htr⟩
 . exact Vx (Eq.mp V1 h0)
 . refine Vy (Vx ⟨Eq.mp V1 h1,?_,?_⟩)
   . have hres:(fun x=> f (Ji x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x=> f (Ji x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact checkGTree_sound bs hbs _ [] (fix0E E v) (cap - 1) htr s' hs'
 . refine Vy (Vy ⟨Eq.mp V1 h3,?_,?_⟩)
   . have hres:(fun x=> f (Ji x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x=> f (Ji x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact checkGTree_sound bs hbs _ [] (fix0E E v) (cap - 2) htr s' hs'
lemma baseTable_cons (b:BaseEntry) (bs:List BaseEntry)
   (hb:∀ s:Nat,H b.k (gfn [] b.E) s->b.lb<=s)
   (hbs:BaseTableOk bs):BaseTableOk (b::bs):=fun x hx=> by
 rcases List.mem_cons.1 hx with rfl | hx2;exact hb;exact hbs x hx2
lemma baseEntry_of_f {k lb:Nat} (f:BFn k) (E:List (Fin k × Fin k))
   (hf:V0 (encTT k f) (encTT k (gfn [] E))=true)
   (h:∀ s:Nat,H k f s->lb<=s) :
   ∀ s:Nat,H k (gfn [] E) s->lb<=s:=by
 rw [← fun_eq_of_encTT _ _ hf];exact h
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
def mk10:=0x3fffffff
def mk11:=0x1041041
def mk12:=0x1d75d75d
def mk13:=0x20820820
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
def g0_0:=[sw0]
def g0_1:=[sw1]
def gs0:=[g0_0,g0_1]
def pa0:=[g0_0,g0_1,g0_0,g0_1,g0_0]
lemma b0_ok:(Yr 4).all (fun s=>span ((bar c0 (findAutPath c0.shTT mk0 pa0 (Rgen a1t3 3 xt0 P0) N0 L0 H0) (Rgen c0.all1v 3 x0 P0)) s) (N0 s) 0)=true:=by decide +kernel
lemma lb0:∀ t,H 3 f0 t->4<=t:=prove_basePath f0 r0 mk0 c0 (fun _=>0) x0 xt0 gs0 pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (span_all_sound b0_ok) (fun _=>Vx rfl)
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
lemma b6_ok:(Yr 9).all (fun s=>span ((bar c6 (findAut2 c6.shTT mk0 g6 (Rgen a1t6 8 xt6 P6) N6 L6 H6) (Rgen c6.all1v 8 x6 P6)) s) (N6 s) 0)=true:=by decide +kernel
lemma lb6:∀ t,H 6 f6 t->9<=t:=prove_base2 f6 r6 mk0 c6 (fun _=>0) x6 xt6 g6 [(3,4),(0,1)] N6 L6 H6 P6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (span_all_sound b6_ok) (fun _=>Vx rfl)
def bsT1 : List BaseEntry:= [⟨3,E0,4⟩]
lemma hT1 : BaseTableOk bsT1:= baseTable_cons _ _ lb0 (by intro x hx; simp at hx)
def E7:List (Fin 6×Fin 6):=[(0,1),(0,2),(0,3),(1,2),(3,4),(3,5),(4,5)]
def f7:BFn 6:=fun x=> (x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 3&&x 4)||(x 3&&x 5)||(x 4&&x 5)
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
lemma b7_ok:(Yr 10).all (fun s=>span ((bar c7 (findAutGen c7.shTT mk0 gs7 au7 (Rgen a1t6 9 xt7 P7) N7 L7 H7 P7) (Rgen c7.all1v 9 x7 P7)) s) (N7 s) 0)=true:=by decide +kernel
lemma lb7:∀ t,H 6 f7 t->10<=t:=prove_baseGen f7 r7 mk0 c7 tg7 x7 xt7 gs7 [[(4,5)],[(1,2)],[(2,5),(1,4),(0,3)]] au7 ap7 N7 L7 H7 P7 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 5<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (span_all_sound b7_ok) (checkTags_sound bsT1 hT1 f7 E7 tg7 [.emp,.b2 2 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.b2 1 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.emp,.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2])),.b2 4 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))] (by decide +kernel) (by decide))
def bsT2 : List BaseEntry:= [⟨6,E7,10⟩,⟨6,E6,9⟩]
lemma hT2 : BaseTableOk bsT2 :=
  baseTable_cons _ _ (baseEntry_of_f f7 E7 (by decide +kernel) lb7)
    (baseTable_cons _ _ lb6 (by intro x hx; simp at hx))
def E20:List (Fin 7×Fin 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(3,6),(4,5),(5,6)]
def f20:BFn 7:=fun x=> (x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 3&&x 6)||(x 4&&x 5)||(x 5&&x 6)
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
abbrev bf20:=bar c20 (findAut2 c20.shTT mk0 g20 (Rgen a1t7 11 xt20 P20) N20 L20 H20) (Rgen c20.all1v 11 x20 P20)
lemma b20_sm:([6,7,10,11]).all (fun s=>span (bf20 s) (N20 s) 0)=true:=by decide +kernel
lemma b20_8_0:span (bf20 8) 200 0=true:=by decide +kernel
lemma b20_8_1:span (bf20 8) 200 200=true:=by decide +kernel
lemma b20_8_2:span (bf20 8) (557-(200+200)) (200+200)=true:=by decide +kernel
lemma b20_9_0:span (bf20 9) 200 0=true:=by decide +kernel
lemma b20_9_1:span (bf20 9) 200 200=true:=by decide +kernel
lemma b20_9_2:span (bf20 9) (410-(200+200)) (200+200)=true:=by decide +kernel
lemma lb20:∀ t,H 7 f20 t->12<=t:=prove_base2 f20 r20 mk0 c20 tg20 x20 xt20 g20 [(2,6),(1,5),(0,3)] N20 L20 H20 P20 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun s hs=>match s,hs with | 0,_=>fun i hi=>by simp [N20] at hi | 1,_=>fun i hi=>by simp [N20] at hi | 2,_=>fun i hi=>by simp [N20] at hi | 3,_=>fun i hi=>by simp [N20] at hi | 4,_=>fun i hi=>by simp [N20] at hi | 5,_=>fun i hi=>by simp [N20] at hi | 6,_=>fun i hi=>span_sound (bf20 6) (N20 6) 0 (lAL.1 b20_sm 6 (by decide)) i (nZL _) (by omega) | 7,_=>fun i hi=>span_sound (bf20 7) (N20 7) 0 (lAL.1 b20_sm 7 (by decide)) i (nZL _) (by omega) | 8,_=>span_chunk3 b20_8_0 b20_8_1 b20_8_2 | 9,_=>span_chunk3 b20_9_0 b20_9_1 b20_9_2 | 10,_=>fun i hi=>span_sound (bf20 10) (N20 10) 0 (lAL.1 b20_sm 10 (by decide)) i (nZL _) (by omega) | 11,_=>fun i hi=>span_sound (bf20 11) (N20 11) 0 (lAL.1 b20_sm 11 (by decide)) i (nZL _) (by omega) | _+12,hs=>by omega) (checkTags_sound bsT2 hT2 f20 E20 tg20 [.emp,.emp,.base 1 [3,5,0,0,4,1,2],.emp,.base 0 [0,1,2,3,0,4,5],.emp,.base 1 [0,1,2,3,4,5]] (by decide +kernel) (by decide))
theorem lower (t : ℕ) (h : H 7
    (fun x : Fin 7 → Bool=> (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) ||
      (x 1 && x 2) || (x 1 && x 4) || (x 3 && x 5) || (x 3 && x 6) ||
      (x 4 && x 5) || (x 5 && x 6)) t) : 12 ≤ t :=
  lb20 t h
end Residual
namespace Maj.Helpers
def k108 (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g=> w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) w
theorem k109 (gs gs' : List Gate) (w : List Bool) :
    k108 (gs ++ gs') w = k108 gs' (k108 gs w):= by
  simp [k108,Jw]
theorem k110 (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool,k108 gs w = w ++ t ∧ t.length = gs.length:= by
  induction gs with
  | nil=> intro w; exact ⟨[],by simp [k108],rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t,ht,hl⟩:= ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=> w.getD i false) :: t,?_,by simp [hl]⟩
    have : k108 (g :: gs) w
        = k108 gs (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]):= rfl
    rw [this,ht]; simp
theorem k68 (gs : List Gate) (w : List Bool) :
    (k108 gs w).length = w.length + gs.length:= by
  obtain ⟨t,ht,hl⟩:= k110 gs w
  rw [ht]; simp [hl]
theorem k61 (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (k108 gs w).getD i false = w.getD i false:= by
  obtain ⟨t,ht,_⟩:= k110 gs w
  rw [ht,Jx _ _ _ _ h]
def Ok (g : Gate) : Prop :=
  g.op ∈ ({Jm,Jp,Jo} : Set GateOp) ∧ g.inputs.length ≤ 2
end Maj.Helpers
namespace Maj.Helpers
variable {n : ℕ}
theorem k60 {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d:= by
  by_cases hj : j < L.length
  · exact Jx _ _ _ _ hj
  · rw [Jy _ _ (by simp; omega),Jy _ _ (by omega)]
theorem k58 {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S:= by
  simp
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a=> L.getD a ∅).foldr (· ∪ ·) ∅
theorem k69 (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:= by
  induction l with
  | nil=> simp
  | cons b l ih=> simp [ih]
theorem k70 (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
  k69 _ _ _
def k99 (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g=> L ++ [gateSupp L g]) L
def k63 (n : ℕ) : List (Finset (Fin n)):= Yo fun i : Fin n=> {i}
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i = y i) → w.getD j false = w'.getD j false
theorem k15 (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool),Agree x y L w w' →
      Agree x y (k99 gs L) (k108 gs w) (k108 gs w'):= by
  induction gs with
  | nil=> intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:= h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i=> w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2],?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [k58] at hj
      rw [h1,k58,h2,k58]
      congr 1
      apply Yd
      intro a ha
      exact h3 a (fun i hi=> hj i ((k70 L g i).2 ⟨a,ha,hi⟩))
    · rw [k60 _ _ _ _ hjl] at hj
      rw [k60 _ _ _ _ (by omega),k60 _ _ _ _ (by omega)]
      exact h3 j hj
theorem k14 (x y : Fin n → Bool) :
    Agree x y (k63 n) (Yo x) (Yo y):= by
  refine ⟨by simp [k63],by simp,?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j,hjn⟩ = y ⟨j,hjn⟩:= hj _ (by simp [k63,hjn])
    simp [hjn,hx]
  · rw [Jy _ _ (by simp; omega),Jy _ _ (by simp; omega)]
end Maj.Helpers
namespace Maj.Helpers
def NOk (g : Gate) : Prop:= Ok g ∧ (g.op = Jo → g.inputs.length ≤ 1)
inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c=> c
  | Stat.wire j=> w.getD j false
def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _=> True
  | Stat.wire j=> j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | []=> (none,Stat.const true)
  | Stat.const c :: _=> (none,Stat.const (!c))
  | Stat.wire j :: _=> (some ⟨Jo,[j]⟩,Stat.wire m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | []=> (none,Stat.const true)
  | [Stat.const c]=> (none,Stat.const c)
  | [Stat.wire j]=> (none,Stat.wire j)
  | [Stat.const c,Stat.const d]=> (none,Stat.const (c && d))
  | [Stat.const c,Stat.wire j]=> (none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.const c]=> (none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.wire k]=> (some ⟨Jm,[j,k]⟩,Stat.wire m)
  | _=> (none,Stat.const false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | []=> (none,Stat.const false)
  | [Stat.const c]=> (none,Stat.const c)
  | [Stat.wire j]=> (none,Stat.wire j)
  | [Stat.const c,Stat.const d]=> (none,Stat.const (c || d))
  | [Stat.const c,Stat.wire j]=> (none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.const c]=> (none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.wire k]=> (some ⟨Jp,[j,k]⟩,Stat.wire m)
  | _=> (none,Stat.const false)
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | Jm=> simpAnd m ins
  | Jp=> simpOr m ins
  | Jo=> simpNot m ins
  | _=> (none,Stat.const false)
theorem k86 (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = Jm ∨ op = Jp ∨ op = Jo) (hlen : ins.length ≤ 2)
    (hnot : op = Jo → ins.length ≤ 1) (hc : ∃ c,Stat.const c ∈ ins) :
    (simplify op m ins).1 = none:= by
  obtain ⟨c,hc⟩:= hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpAnd]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpOr]
  · have:= hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]
theorem k87 (op : GateOp) (hop : op = Jm ∨ op = Jp ∨ op = Jo)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins,s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (k108 (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)):= by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpAnd,Stat.Valid,Stat.val,Jn]
    · cases a <;> simp_all [simplify,simpAnd,Stat.Valid,Stat.val,Jn,k108]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpAnd,Stat.Valid,Stat.val,Jn,k108]
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpOr,Stat.Valid,Stat.val,Jn]
    · cases a <;> simp_all [simplify,simpOr,Stat.Valid,Stat.val,Jn,k108]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpOr,Stat.Valid,Stat.val,Jn,k108]
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · simp [simplify,simpNot,Stat.Valid,Stat.val,Jn]
    · cases a <;> simp_all [simplify,simpNot,Stat.Valid,Stat.val,Jn,k108]
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem k59 {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S:= by
  subst h; simp
theorem k38 (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d:= by
  induction gs with
  | nil=> intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g):= rfl
    rw [h3,ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact k60 _ _ _ _ (by omega)
theorem k102 {α : Type} (o : Option α) : o.toList.length ≤ 1:= by
  cases o <;> simp
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length:= by
  induction gs with
  | nil=> intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1:= ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1:= by
      simp only [elimStep,Y8]
      have:= k102 (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g):= rfl
    rw [h3,Y9]; omega
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat,s.Valid m → s.Valid m'
  | Stat.const _,_=> trivial
  | Stat.wire _,hj=> lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat,s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _,_=> rfl
  | Stat.wire _,hj=> Jx _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (k108 acc.2 y) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Inv n y (k108 gs w) (elim n gs acc):= by
  induction gs with
  | nil=> intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (Yi _ hg'))
    obtain ⟨hl,hi⟩:= h
    set w' := k108 acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length:= by rw [hw',k68,hy]
    set ins:= g.inputs.map fun i=> acc.1.getD i (Stat.const false) with hins
    have hgok:= hok g Yj
    have hs:= k87 g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩:= List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r:= simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i=> w.getD i false:= by
      rw [hins,List.map_map]
      apply Yd
      intro a _
      exact (hi a).2
    have hnew : k108 (acc.2 ++ r.1.toList) y = k108 r.1.toList w' := by
      rw [k109]
    obtain ⟨t,ht,htl⟩:= k110 r.1.toList w'
    refine ⟨by simp [elimStep,hl],?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (k108 (acc.2 ++ r.1.toList) y) = _
    rw [hnew,Y8,← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [k58,hl,k58]
      exact ⟨hs.1,by rw [hs.2,hvals]⟩
    · rw [k60 _ _ _ _ hil,k60 _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1,?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
end Maj.Helpers
namespace Maj.Helpers
theorem k35 (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g):= rfl
theorem k34 (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc):= by
  simp [elim,Jw]
theorem k37 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length:= by
  induction gs with
  | nil=> intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [k35,ih]
    simp only [elimStep,Y8,Y9,Ya]
    omega
theorem k85 (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = Jm ∨ op = Jp ∨ op = Jo) (hlen : ins.length ≤ 2)
    (hnot : op = Jo → ins.length ≤ 1) (b : Bool)
    (hand : op = Jm → b = false) (hor : op = Jp → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c,(simplify op m ins).2 = Stat.const c:= by
  rcases hop with rfl | rfl | rfl
  · have:= hand rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpAnd]
  · have:= hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpOr]
  · have:= hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]
theorem k33 (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length:= by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1 = none:= by
    apply k86
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp
def fixBit (g : Gate) : Bool :=
  match g.op with
  | Jp=> true
  | _=> false
theorem k32 (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c,(elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c:= by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).2:= k58 _ _ _
  rw [e]
  apply k85 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=> by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit,h]
  · intro h; simp [fixBit,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩
theorem k100 {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    k99 (pre ++ post) L = k99 post (k99 pre L):= by
  simp [k99,Jw]
theorem k67 {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (k99 gs L).length = L.length + gs.length:= by
  induction gs with
  | nil=> intro L; rfl
  | cons g gs ih =>
    intro L
    have h : k99 (g :: gs) L = k99 gs (L ++ [gateSupp L g]):= rfl
    rw [h,ih]
    simp only [Y8,Y9,Ya]
    omega
end Maj.Helpers
namespace Maj.Helpers
def k10 (m : ℕ) (g : Gate) : Prop :=
  (g.op = Jo ∧ ∃ j,j < m ∧ g.inputs = [j]) ∨
  ((g.op = Jm ∨ g.op = Jp) ∧ ∃ j k,j < m ∧ k < m ∧ g.inputs = [j,k])
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate),gs[p]? = some g → k10 (m + p) g
theorem k10.nok {m : ℕ} {g : Gate} (h : k10 m g) : NOk g:= by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1]; exact Vy (Vy rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1]; exact Vx rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1]; exact Vy (Vx rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem k10.lt {m : ℕ} {g : Gate} (h : k10 m g) : ∀ a ∈ g.inputs,a < m:= by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem k23 (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs,NOk g:= by
  intro g hg
  obtain ⟨p,hp⟩:= List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem k84 (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins,s.Valid m) :
    ∀ g ∈ (simplify op m ins).1,k10 m g:= by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Vy ⟨Vx rfl,_,_,?_,?_,rfl⟩
    · exact hv _ Yj
    · exact hv _ (Yi _ Yj)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Vy ⟨Vy rfl,_,_,?_,?_,rfl⟩
    · exact hv _ Yj
    · exact hv _ (Yi _ Yj)
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Vx ⟨rfl,_,?_,rfl⟩
    exact hv _ Yj
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o:= by
  cases o with
  | none=> simp at h
  | some b =>
    cases k with
    | zero=> simp at h; simp [h]
    | succ k=> simp at h
theorem k22 (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2:= by
  induction gs with
  | nil=> intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (k108 [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (Yi _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [Y0 hlt] at hp'
      exact hcl p g' hp'
    · rw [Y1 (by omega)] at hp'
      obtain ⟨h0,hmem⟩:= toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length:= by omega
      rw [hpl]
      exact k84 _ _ _ (fun s hs=> by
        obtain ⟨a,_,rfl⟩:= List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem
def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ),CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool,(k108 gs (Yo x)).getD o false = f x
def idStats (n : ℕ) : List Stat:= Yo (fun i : Fin n=> Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (Yo y) (Yo y) (idStats n,[]):= by
  refine ⟨by simp [idStats],?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats,hlt,Stat.Valid,Stat.val,k108]
  · rw [Jy _ _ (by simp [idStats]; omega),
      Jy _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩
theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool,f y ≠ f y') (h : H n f s) : HasClean n f s:= by
  obtain ⟨C,ok,hsz,hev⟩:= h
  have hsz' : C.gates.length ≤ s:= hsz
  have hok : ∀ g ∈ C.gates,Ok g:= ok
  set acc:= elim n C.gates (idStats n,[]) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (Yo y) (k108 C.gates (Yo y)) acc :=
    fun y=> inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (k108 acc.2 (Yo y)) = f y:= by
    intro y
    rw [((hinv y).2 C.output).2,← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y,y',hne⟩:= hnc
    apply hne
    rw [← hval y,← hval y',hst]; rfl
  | wire j =>
    refine ⟨acc.2,j,?_,?_,?_⟩
    · exact k22 n (Yo fun _ : Fin n=> false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have:= elim_len n C.gates (idStats n,[])
      rw [← hacc] at this
      simp only [Ya,zero_add] at this
      omega
    · intro y
      have:= hval y
      rw [hst] at this
      exact this
theorem k57 {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (Yo F).getD j d = F j:= by
  simp
def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  Yo (J7 i (Stat.const b) (fun k : Fin n=> Stat.wire k) : Fin (n + 1) → Stat)
theorem k95 (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1:= by
  simp [statAt]
theorem k94 (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b:= by
  rw [statAt,k57,Fin.insertNth_apply_same]
theorem k93 (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k:= by
  rw [statAt,k57,J8]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (Yo y) (Yo (J7 i b y : Fin (n + 1) → Bool))
      (statAt n i b,[]):= by
  refine ⟨by simp [statAt],?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (Yo y)
        = (Yo (J7 i b y : Fin (n + 1) → Bool)).getD j false:= by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [k94,k57,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [k93,k57,J8]
      refine ⟨?_,?_⟩
      · show (k : ℕ) < n + 0
        have:= k.isLt
        omega
      · show (Yo y).getD k false = y k
        exact k57 n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j,hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (Yo y)
        = (Yo (J7 i b y : Fin (n + 1) → Bool)).getD j false
    rw [Jy _ _ (by rw [k95]; omega),
      Jy _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b,[])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b:= by
  show (elim n gs (statAt n i b,[])).1.getD i (Stat.const false) = _
  rw [k38 n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [k95]; exact i.isLt)]
  exact k94 n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α),l[p]? = some g →
    ∃ pre post,l = pre ++ g :: post ∧ pre.length = p:= by
  intro l
  induction l with
  | nil=> intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[],l,rfl,rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre,post,rfl,rfl⟩:= ih p g h
      exact ⟨x :: pre,post,rfl,rfl⟩
theorem k40 (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d:= by
  rw [k34,k35,k38 n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [Y8,k37,Yb]; omega)]
theorem k41 (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d:= by
  rw [k40 n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact k60 _ _ _ _ (by rw [k37]; omega)
theorem k24 (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c,(elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c:= by
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hp
  rw [k41 n pre g post acc a _ hlt] at hc
  obtain ⟨c,hc'⟩:= k32 n (elim n pre acc) g hg a ha hc
  refine ⟨c,?_⟩
  rw [k40 n pre g post acc _ _ (le_refl _)]
  rw [k37] at hc'
  exact hc'
theorem k36 (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs,NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S,∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,a < acc.1.length + p ∧
        ∃ c,(elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length:= by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩:= hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g:= by
      rw [k34]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat),a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h=> k41 n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs,NOk g' := fun g' h=> hok g' (Yg _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne,hpS⟩:= Finset.mem_erase.1 hp
      obtain ⟨g',hg',a,ha,hlt,c,hc⟩:= hS p hpS
      have hpl : p < gs.length:= by
        obtain ⟨h1,_⟩:= List.getElem?_eq_some_iff.1 hg'
        rw [Y8,Yb] at h1
        omega
      rw [Y0 hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g',hg',a,ha,hlt,c,hc⟩)
    rw [hstep,Y8,Yb]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g',hg',a,ha,hlt,c,hc⟩:= hS _ hin
      have hgg : g' = g:= by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2:= k33 n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard:= Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card:= Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1:= by
        simp only [elimStep,Y8]
        have:= k102 (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i=> (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,∃ c,stF n gs i b a = Stat.const c
end Maj.Helpers
namespace Maj.Helpers
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (k108 gs (Yo u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j,h⟩:= by
  unfold vl
  rw [k61 gs _ j (by simpa using h)]
  exact k57 k u false ⟨j,h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)):= by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hp
  have hwl : (k108 pre (Yo u)).length = k + pre.length:= by
    rw [k68]; simp
  have e : k108 (pre ++ g :: post) (Yo u)
      = k108 post (k108 pre (Yo u) ++
        [g.op.eval (g.inputs.map fun i=> (k108 pre (Yo u)).getD i false)]):= by
    rw [k109]; rfl
  have full : ∀ j,j < k + pre.length →
      (k108 (pre ++ g :: post) (Yo u)).getD j false
        = (k108 pre (Yo u)).getD j false:= by
    intro j hj
    rw [e,k61 _ _ j (by simp [hwl]; omega),k60 _ _ _ _ (by omega)]
  have top : (k108 (pre ++ g :: post) (Yo u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i=> (k108 pre (Yo u)).getD i false):= by
    rw [e,k61 _ _ _ (by simp [hwl]),k59 _ _ _ _ hwl]
  show (k108 (pre ++ g :: post) (Yo u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j=> (k108 (pre ++ g :: post) (Yo u)).getD j false)
  rw [top]
  congr 1
  apply Yd
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs,vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p):= by
  rw [vl_gate gs hcl u p g hp,vl_gate gs hcl u' p g hp]
  congr 1
  exact Yd h
theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = Jm ∨ g.op = Jp) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g:= by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false:= by simp [fixBit,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf : fixBit g = true:= by simp [fixBit,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j,j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g,gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs,B a) →
      (∀ j,j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j,j < L → ¬ B j → vl gs u j = vl gs u' j:= by
  intro j
  induction j using Vk with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p,rfl⟩ : ∃ p,j = k + p:= ⟨j - k,by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p:= List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool,vl gs v (k + p) = false:= by
          intro v
          unfold vl
          exact Jy _ _ (by rw [k68]; simp; omega)
        rw [h1,h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs,B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have:= (hcl p g hp).lt a ha; omega)
              (fun hBa=> hr ⟨a,ha,hBa⟩))
theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem k103 {m : ℕ} {g : Gate} (hg : k10 m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b:= by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem k30 (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool,S.Valid (k + (elim k pre (idStats k,[])).2.length) ∧
      S.val (k108 (elim k pre (idStats k,[])).2 (Yo y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool,vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o',CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool,vl gs' y o' = vl (pre ++ g :: post) y o:= by
  have hok : ∀ g' ∈ pre ++ g :: post,Ok g' := fun g' hg' => (k23 _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre,Ok g' := fun g' h=> hok g' (Yg _ h)
  have hokpost : ∀ g' ∈ post,Ok g' :=
    fun g' h=> hok g' (Yh _ (Yi _ h))
  have inv1 : ∀ y : Fin k → Bool,Inv k (Yo y) (k108 pre (Yo y))
      (elim k pre (idStats k,[])) :=
    fun y=> inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool,(k108 pre (Yo y)).length = k + pre.length:= by
    intro y; rw [k68]; simp
  have hfull : ∀ y : Fin k → Bool,k108 (pre ++ g :: post) (Yo y)
      = k108 post (k108 pre (Yo y) ++
        [g.op.eval (g.inputs.map fun a=> (k108 pre (Yo y)).getD a false)]):= by
    intro y; rw [k109]; rfl
  have hgv : ∀ y : Fin k → Bool,vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a=> (k108 pre (Yo y)).getD a false):= by
    intro y
    show (k108 (pre ++ g :: post) (Yo y)).getD (k + pre.length) false = _
    rw [hfull,k61 _ _ _ (by simp [hwl y]),k59 _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool,Inv k (Yo y)
      (k108 pre (Yo y) ++
        [g.op.eval (g.inputs.map fun a=> (k108 pre (Yo y)).getD a false)])
      ((elim k pre (idStats k,[])).1 ++ [S],(elim k pre (idStats k,[])).2):= by
    intro y
    obtain ⟨hl,hi⟩:= inv1 y
    refine ⟨by simp [hl],?_⟩
    intro a
    show (((elim k pre (idStats k,[])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k,[])).2.length) ∧
      (((elim k pre (idStats k,[])).1 ++ [S]).getD a (Stat.const false)).val
        (k108 (elim k pre (idStats k,[])).2 (Yo y)) = _
    by_cases hal : a = (elim k pre (idStats k,[])).1.length
    · rw [hal,k58,hl,k58]
      exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
    · rw [k60 _ _ _ _ hal,k60 _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool,Inv k (Yo y)
      (k108 (pre ++ g :: post) (Yo y))
      (elim k post ((elim k pre (idStats k,[])).1 ++ [S],(elim k pre (idStats k,[])).2)):= by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k,[])).2 :=
    k22 k (Yo fun _ : Fin k=> false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k,[])).1 ++ [S],(elim k pre (idStats k,[])).2)).2 :=
    k22 k (Yo fun _ : Fin k=> false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k,[])).1 ++ [S],
      (elim k pre (idStats k,[])).2)).2.length + 1 ≤ (pre ++ g :: post).length:= by
    have h1 : (elim k post ((elim k pre (idStats k,[])).1 ++ [S],
        (elim k pre (idStats k,[])).2)).2.length
        ≤ (elim k pre (idStats k,[])).2.length + post.length:= elim_len k post _
    have h2 : (elim k pre (idStats k,[])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k,[])
    simp only [Y8,Y9]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k,[])).1 ++ [S],
        (elim k pre (idStats k,[])).2)).1.getD o (Stat.const false)).val
        (k108 (elim k post ((elim k pre (idStats k,[])).1 ++ [S],
          (elim k pre (idStats k,[])).2)).2 (Yo y))
      = vl (pre ++ g :: post) y o:= fun y=> ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k,[])).1 ++ [S],
      (elim k pre (idStats k,[])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y,y',hne⟩:= hnc
    apply hne
    rw [← hval y,← hval y',hst]
    rfl
  | wire j =>
    refine ⟨_,j,hc3,hlen,?_⟩
    intro y
    have h:= hval y
    rw [hst] at h
    exact h
theorem k28 (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool,vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool,vl gs y o ≠ vl gs y' o) :
    ∃ gs' o',CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? = some g:= ⟨gs[p],Y3 hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hg
  apply k30 k pre g post hcl o ((elim k pre (idStats k,[])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre,Ok g' :=
    fun g' h=> (k23 _ _ hcl g' (Yg _ h)).1
  have inv1:= inv_elim k (Yo y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1,?_⟩
  rw [(inv1.2 j).2,heq y]
  show (k108 pre (Yo y)).getD j false
    = (k108 (pre ++ g :: post) (Yo y)).getD j false
  rw [k109,k61 (g :: post) (k108 pre (Yo y)) j
    (by rw [k68]; simp; omega)]
theorem k29 (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool,vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool,vl gs y o ≠ vl gs y' o) :
    ∃ gs' o',CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? = some g:= ⟨gs[p],Y3 hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hg
  exact k30 k pre g post hcl o (Stat.const c) (fun y=> ⟨trivial,(heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  J7 i b y
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b,[])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c,stF n gs i b a = Stat.const c
theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (Yo y) (k108 gs (Yo (ins i b y))) (elim n gs (statAt n i b,[])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg=> (k23 _ gs hcl g hg).1) (inv_at n i b y)
theorem k89 (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c:= by
  have h1:= ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b,[])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem k90 (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q:= by
  have h1:= ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b,[])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm
theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t,stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2:= by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hp
  have hL : (statAt n i b,([] : List Gate)).1.length = n + 1:= k95 n i b
  refine ⟨(elim n pre (statAt n i b,[])).2.length,?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    k40 n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b,[])).2.length)
          (g.inputs.map fun a=> (elim n pre (statAt n i b,[])).1.getD a (Stat.const false))).2 :=
    k59 _ _ _ _ (by rw [k37,hL])
  have e3 : (g.inputs.map fun a=> (elim n pre (statAt n i b,[])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    Yd (fun a ha =>
      (k41 n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1,e2,e3]
theorem k83 (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = Jm ∨ op = Jp ∨ op = Jo) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins,∃ c,s = Stat.const c) : ∃ c,(simplify op t ins).2 = Stat.const c:= by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      obtain ⟨c',rfl⟩:= h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      obtain ⟨c',rfl⟩:= h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
theorem k88 (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs,IsC n gs i b a) : IsC n gs i b (n + 1 + p):= by
  obtain ⟨t,ht⟩:= st_gate n gs hcl i b p g hp
  have hn:= (hcl p g hp).nok
  obtain ⟨c,hc⟩:= k83 g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩:= List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht]; exact hc⟩
theorem k25 (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p):= by
  have hL : (statAt n i b,([] : List Gate)).1.length = n + 1:= k95 n i b
  have h:= k24 n gs (statAt n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
section
variable {n : ℕ} {gs : List Gate} {o : ℕ}
end
end Maj.Helpers
namespace Maj.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool,f (Ji x p (!x p)) ≠ f x
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Ji (Ji x p a) q b
def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool,∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ,s' + k ≤ s ∧ H m (fun x=> f (Ji x y b)) s'
def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool,vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ),CleanL m gs' → (∀ x : Fin m → Bool,vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop:= ∃ g,gs[p]? = some g ∧ w ∈ g.inputs
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t,ht,hc⟩:= h
  exact ⟨t,by omega,hc⟩
theorem k62 (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    H k (fun y=> vl gs y o) gs.length:= by
  refine ⟨⟨gs,o⟩,?_,le_refl _,fun y=> rfl⟩
  intro g hg
  exact (k23 k gs hcl g hg).1
theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q:= by
  obtain ⟨g,hg,hw⟩:= h
  exact (hcl q g hg).lt w hw
theorem k81 {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length:= by
  obtain ⟨g,hg,_⟩:= h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem k106 {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false:= by
  unfold vl
  exact Jy _ _ (by rw [k68]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = Jo) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j:= by
  rw [vl_gate gs hcl u q g hq,hop,hin]
  rfl
theorem k45 (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) (h : H m f s) :
    ∃ (gs : List Gate) (o : ℕ),Least m f gs o ∧ gs.length ≤ s:= by
  classical
  have hc:= clean_of m f s hnc h
  have hex : ∃ t,HasClean m f t:= ⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩:= Nat.find_spec hex
  have hfs : Nat.find hex ≤ s:= V8 hex hc
  refine ⟨gs,o,⟨hcl,hev,?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:= V8 hex ⟨gs',o',hc',le_refl _,he'⟩
  omega
theorem k31 (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q,¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool,vl gs y o ≠ vl gs y' o) :
    ∃ gs' o',CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? = some g:= ⟨gs[p],Y3 hp⟩
  have hpos : 0 < k + p:= by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩ <;> omega
  let g0 : Gate:= ⟨Jm,[0,0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length:= by simp [gs']
  have hget_p : gs'[p]? = some g0:= by simp [gs',hp]
  have hget_ne : ∀ r,r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs',Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Vy ⟨Vx rfl,0,0,hpos,hpos,rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool,∀ w,w ≠ k + p → vl gs' y w = vl gs y w:= by
    intro y w
    induction w using Vk with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk,vl_input gs y w hwk]
      · obtain ⟨r,rfl⟩ : ∃ r,w = k + r:= ⟨w - k,by omega⟩
        have hrp : r ≠ p:= fun e=> hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r:= List.getElem?_eq_none_iff.1 hr
          rw [k106 gs' y _ (by omega),k106 gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr',vl_gate gs hcl y r g' hr]
          congr 1
          apply Yd
          intro a ha
          have hlt:= (hcl r g' hr).lt a ha
          exact ih a hlt (fun e=> hno r ⟨g',hr,e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool,vl gs' y (k + p) = vl gs' y 0:= by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0,Jn]
  have hnc' : ∃ y y' : Fin k → Bool,vl gs' y o ≠ vl gs' y' o:= by
    obtain ⟨y,y',h⟩:= hnc
    exact ⟨y,y',by rw [hagree y o ho,hagree y' o ho]; exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩ :=
    k28 k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'',o'',hc'',by omega,fun y=> by rw [he'' y,hagree y o ho]⟩
section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) :
    ∃ y y' : Fin m → Bool,vl gs y o ≠ vl gs y' o:= by
  obtain ⟨x,y,h⟩:= hnc
  exact ⟨x,y,by rw [L.hev,L.hev]; exact h⟩
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool,vl gs u (m + p) = c:= by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩:= k29 m gs L.hcl o p c hp hall (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool,vl gs u (m + p) = vl gs u j:= by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩:= k28 m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q,p < q ∧ Reads gs q (m + p):= by
  by_contra hno
  have hno' : ∀ q,¬ Reads gs q (m + p):= by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q,hpq,hq⟩
    · have:= reads_lt L.hcl hq
      omega
  obtain ⟨gs',o',hc',hl',he'⟩:= k31 m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega
end
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Ji x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem k82 {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool,vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Ji x i b) = c:= by
  rw [upd_ins,← hev]
  exact k89 n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool,vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S,RC n gs i b p) : Drop f i b S.card gs.length:= by
  have hL : (statAt n i b,([] : List Gate)).1.length = n + 1:= k95 n i b
  have hcount:= k36 n (statAt n i b,[]) gs (k23 _ gs hcl) S (by
    intro p hp
    obtain ⟨g,hg,a,ha,c,hc⟩:= hS p hp
    refine ⟨g,hg,a,ha,?_,c,hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [Ya,zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x,y,hxy⟩:= hnc
    exact hxy ((k82 hcl hev i b c hst x).trans (k82 hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      k22 n (Yo fun _ : Fin n=> false) (by simp) gs _ _
        (fun g hg=> (k23 _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2:= Residual.yn (Fin.succAbove i) _ _ (k62 n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool=> f (Ji x i b))
        = fun x=> vl (passG n gs i b) (x ∘ Fin.succAbove i) j:= by
      funext x
      rw [upd_ins,← hev,k90 n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length,hcount,?_⟩
    rw [e]
    exact h2
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S,RC n gs i b p) : Drop f i b S.card gs.length :=
  Maj.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length:= by
  have:= L.save i b hnc {p1,p2} (by
    intro p hp
    simp only [Jd,Je] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length:= by
  have:= L.save i b hnc {p1,p2,p3} (by
    intro p hp
    simp only [Jd,Je] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length:= by
  have:= L.save i b hnc {p1,p2,p3,p4} (by
    intro p hp
    simp only [Jd,Je] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1,p2,p3,p4} : Finset ℕ).card = 4:= by
    rw [Jb (by simp [h12,h13,h14]),
      Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
  rwa [hcard] at this
theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q:= by
  obtain ⟨g,hg,hin⟩:= h
  exact ⟨g,hg,i,hin,b,stF_self n gs i b⟩
theorem k75 {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q:= by
  obtain ⟨g,hg,hin⟩:= h
  obtain ⟨c,hc⟩:= hc
  exact ⟨g,hg,w,hin,c,hc⟩
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q,p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q:= by
  have hfnc : ∃ x y : Fin (n + 1) → Bool,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  have ho : o ≠ n + 1 + p:= by
    intro e
    obtain ⟨c,hc'⟩:= hc
    obtain ⟨x,y,hxy⟩:= hnc
    rw [← e] at hc'
    exact hxy ((k82 L.hcl L.hev i b c hc' x).trans (k82 L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q,hpq,hr⟩:= L.live hfnc p hp ho
  exact ⟨q,hpq,hr,k75 hr hc⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem k56 {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = Jo ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool,vl gs u (k + q) = !vl gs u a) ∨
    ∃ w,(g.inputs = [a,w] ∨ g.inputs = [w,a]) ∧
      ((g.op = Jm ∧ ∀ u : Fin k → Bool,vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = Jp ∧ ∀ u : Fin k → Bool,vl gs u (k + q) = (vl gs u a || vl gs u w))):= by
  rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
  · left
    have e : a = j:= by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop,hin,fun u=> vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j',Vx hin,?_⟩
      rcases hop with hop | hop
      · exact Vx ⟨hop,fun u=> by rw [vl_gate gs hcl u q g hq,hop,hin]; simp [Jn]⟩
      · exact Vy ⟨hop,fun u=> by rw [vl_gate gs hcl u q g hq,hop,hin]; simp [Jn]⟩
    · subst e
      refine ⟨j,Vy hin,?_⟩
      rcases hop with hop | hop
      · refine Vx ⟨hop,fun u=> ?_⟩
        rw [vl_gate gs hcl u q g hq,hop,hin]
        simp only [Jn,Ye,Yf,List.all_cons,List.all_nil,id,
          Bool.and_true]
        exact J0 _ _
      · refine Vy ⟨hop,fun u=> ?_⟩
        rw [vl_gate gs hcl u q g hq,hop,hin]
        simp only [Jn,Ye,Yf,Jq,Jr,id,
          J5]
        exact J3 _ _
section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool,f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False:= by
  obtain ⟨gp,hgp,hap⟩:= hpa
  obtain ⟨gq,hgq,haq⟩:= hqa
  obtain ⟨gq',hgq',hpq⟩:= hqp
  have e : gq' = gq:= by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p:= (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q:= (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length:= (List.getElem?_eq_some_iff.1 hgq).1
  rcases k56 gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p:= by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases k56 gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
      · exact L.no_const hnc q hqlen false (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩ <;> rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
end
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem k65 (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = Jo ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p):= by
  rcases h with h | rfl
  · apply k88 n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha,← hip]
      exact ⟨b,stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact k25 n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length:= by
  have hfnc : ∃ x y : Fin (n + 1) → Bool,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  obtain ⟨J,hJp,hJr,hJrc⟩:= L.next i b hnc p (k81 hp) hc
  have hJq : J ≠ q:= by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool,f (Ji x i b) ≠ f (Ji y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length:= by
  have hfnc : ∃ x y : Fin (n + 1) → Bool,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  obtain ⟨J1,h1p,h1r,h1rc⟩:= L.next i b hnc p (k81 hp) hcp
  obtain ⟨J2,h2q,h2r,h2rc⟩:= L.next i b hnc q (k81 hq) hcq
  have h1q : J1 ≠ q:= by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p:= by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q):= by rw [h12]; exact h2r
    have h2q' : q < J1:= by rw [h12]; exact h2q
    obtain ⟨gJ,hgJ,hinp⟩:= h1r
    obtain ⟨gJ',hgJ',hinq⟩:= h2r'
    have e : gJ' = gJ:= gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1):= k88 n gs L.hcl i b J1 gJ' hgJ (fun a ha=> by
      rcases k103 (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K,hKJ,_,hKrc⟩:= L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc
theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool,∃ x y : Fin (n + 1) → Bool,
      f (Ji x i b) ≠ f (Ji y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length:= by
  obtain ⟨gp,hgp,hip⟩:= hp
  obtain ⟨gq,hgq,hiq⟩:= hq
  have hp : Reads gs p i:= ⟨gp,hgp,hip⟩
  have hq : Reads gs q i:= ⟨gq,hgq,hiq⟩
  have cp:= k65 L.hcl i p gp hgp hip
  have cq:= k65 L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = Jo
  · exact Vx ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Vx hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Vx hnp))⟩
  by_cases hnq : gq.op = Jo
  · exact Vx ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Vx hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Vx hnq))⟩
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Vy (Vx ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Vy hc.symm)) (cq false (Vy (by rw [← hfb,hc]))),
        L.save2 i true (hnc true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Vy (Vy ⟨L.save2 i false (hnc false) p q hpq (rc_input false hp)
        (rc_input false hq),L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Vy hc.symm)) (cq true (Vy (by rw [← hfb,hc])))⟩)
  · have key : ∀ b,Drop f i b 3 gs.length:= by
      intro b
      by_cases hb : b = fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Vy hb))
      · have hb' : b = fixBit gq:= by
          revert hb hfb
          cases b <;> cases fixBit gp <;> cases fixBit gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Vy hb'))
    exact Vx ⟨key false,key true⟩
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool,∃ x y : Fin (n + 1) → Bool,
      f (Ji x i b) ≠ f (Ji y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = Jo)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length:= by
  have key : ∀ b,Drop f i b 3 gs.length:= by
    intro b
    have hc:= k65 L.hcl i r g hr hin b (Vx hop)
    have hpr:= reads_lt L.hcl hp
    have hqr:= reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g,hr,hin⟩)
      (k75 hp hc) (k75 hq hc)
  exact ⟨key false,key true⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a:= by
  simp [set2,Jl h]
theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b:= by
  simp [set2]
theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i:= by
  simp [set2,Jl hp,Jl hq]
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
end Maj.Helpers.Readers
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
def rd (N p a w : ℕ) : ℕ:= if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map fun g=> ⟨g.op,g.inputs.map (rd N p a)⟩
def TailOK (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g,gs[j]? = some g ∧ (g.op = Jo ∨
    (g.op = Jp ∧ ∀ x : Fin N → Bool,vl gs x (N + j) = true → F x = true))
def TailGE (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (t : ℕ) : Prop :=
  t ≤ gs.length ∧ ∀ j,gs.length ≤ j + t → j < gs.length → TailOK N F gs j
def StmtLift : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool,F x ≠ F y) →
    gs[p]? = some g → g.op = Jp → (g.inputs = [l,h] ∨ g.inputs = [h,l]) →
    (∀ x : Fin N → Bool,vl gs x h = true → F x = true) →
    Least N F (rdel N p l gs ++ [⟨Jp,[rd N p l o,h]⟩]) (N + (gs.length - 1)) ∧
    (¬ TailOK N F gs p → ∀ t,TailGE N F gs t →
      TailGE N F (rdel N p l gs ++ [⟨Jp,[rd N p l o,h]⟩]) (t + 1))
def k13 : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool,F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op = Jm → (g.inputs = [l,h] ∨ g.inputs = [h,l]) →
    gs[p']? = some g' → g'.op = Jm → (g'.inputs = [q,h] ∨ g'.inputs = [h,q]) →
    (∀ x : Fin N → Bool,vl gs x h = false → F x = true) →
    ∃ (gs' : List Gate) (o' : ℕ),Least N F gs' o' ∧
      ∀ t,TailGE N F gs t → TailGE N F gs' (t + 2)
def StmtExch : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
    CleanL N gs → (∀ x : Fin N → Bool,vl gs x o = F x) → (∃ x y : Fin N → Bool,F x ≠ F y) →
    (∀ x : Fin N → Bool,vl gs x h = false → F x = true) →
    (∀ t ∈ T,Reads gs t h ∨ ∃ (r : ℕ) (g : Gate),gs[r]? = some g ∧
      (g.op = Jp ∨ g.op = Jo) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs' : List Gate) (o' : ℕ),CleanL N gs' ∧ (∀ x : Fin N → Bool,vl gs' x o' = F x) ∧
      gs'.length + T.card ≤ gs.length + 2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun i=> if i ∈ D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N → Bool) → Bool) (D : Finset (Fin N)) : Prop where
  nc : ∀ y ∈ D,∀ b : Bool,∃ x x' : Fin N → Bool,
    F (Ji x y b) ≠ F (Ji x' y b)
  nf : ∀ y ∈ D,∀ y' ∈ D,y ≠ y' → ¬ PairFunnel F y y'
  win : ∀ y ∈ D,∀ x : Fin N → Bool,F (zeroOn D x) = false →
    ∃ x' : Fin N → Bool,(∀ i,i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
      F (Ji x' y true) = true
  mono : ∀ x : Fin N → Bool,F (zeroOn D x) = true → F x = true
  zero : F (fun _=> false) = false
def IsLit (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop :=
  l = (y : ℕ) ∨ ∃ pn,l = N + pn ∧ gs[pn]? = some ⟨Jo,[(y : ℕ)]⟩
def DFree {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop :=
  ∀ y ∈ D,y ∉ (k99 gs (k63 N)).getD h ∅
def k11 {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop :=
  (∀ y ∈ D,∀ p q : ℕ,Reads gs p (y : ℕ) → Reads gs q (y : ℕ) → p = q) ∧
  (∀ y ∈ D,∀ pn : ℕ,gs[pn]? = some ⟨Jo,[(y : ℕ)]⟩ →
    ∀ p q : ℕ,Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
    (l h : ℕ) : Prop :=
  gs[p]? = some g ∧ (g.op = Jm ∨ g.op = Jp) ∧
    (g.inputs = [l,h] ∨ g.inputs = [h,l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def k12 : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o : ℕ),DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → k11 D gs →
    ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),Front D gs p g y l h ∧ o ≠ n + 1 + p
def StmtWin : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → k11 D gs → Front D gs p g y l h →
    (g.op = Jp → ∀ x : Fin (n + 1) → Bool,vl gs x h = true → F x = true) ∧
    (g.op = Jm →
      (∀ x : Fin (n + 1) → Bool,vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def StmtTwo : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → k11 D gs → Front D gs p g y l h →
    g.op = Jm → (∃ r,r ≠ p ∧ Reads gs r h) →
    ∃ (r : ℕ) (g' : Gate) (q : ℕ),r ≠ p ∧ gs[r]? = some g' ∧ g'.op = Jm ∧
      (g'.inputs = [q,h] ∨ g'.inputs = [h,q]) ∧
      ∀ t,Reads gs t h → t = p ∨ t = r
def StmtAnd : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
    (y : Fin (n + 1)),
    Least (n + 1) F gs o →
    (∀ b : Bool,∃ x x' : Fin (n + 1) → Bool,
      F (Ji x y b) ≠ F (Ji x' y b)) →
    Dep F y → gs[p]? = some g → g.op = Jm →
    (g.inputs = [l,n + 1 + ph] ∨ g.inputs = [n + 1 + ph,l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t,Reads gs t (n + 1 + ph) → t = p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l = (y : ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y : ℕ) → Drop F y true 4 gs.length)
def StmtExt : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → H (n + 1) F s →
    ∃ (gs : List Gate) (o : ℕ),Least (n + 1) F gs o ∧ gs.length ≤ s ∧
      (¬ k11 D gs ∨
        ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),Front D gs p g y l h ∧
          g.op = Jm ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t,Reads gs t h → t = p)
def StmtML : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → H (n + 1) F s →
    ∃ y ∈ D,
      (∃ s' : ℕ,s' + 3 ≤ s ∧
        H (n + 1) (fun x=> F (Ji x y false)) s') ∨
      (∃ s' : ℕ,s' + 4 ≤ s ∧
        H (n + 1) (fun x=> F (Ji x y true)) s')
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k79 (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) :
    (rdel N p a gs).length + 1 = gs.length:= by
  simp [rdel]; omega
theorem k78 (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : j < p) :
    (rdel N p a gs)[j]? = gs[j]? := by
  unfold rdel
  rw [Y0 (by simp; omega),List.getElem?_take_of_lt hj]
theorem k77 (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : p ≤ j) :
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g=> (⟨g.op,g.inputs.map (rd N p a)⟩ : Gate):= by
  unfold rdel
  rw [Y1 (by simp; omega)]
  simp only [Yc,List.getElem?_map,Y2]
  congr 2
  omega
theorem k105 {N : ℕ} (gs gs' : List Gate) (x : Fin N → Bool) (w : ℕ)
    (hw : w < N + gs.length) : vl (gs ++ gs') x w = vl gs x w:= by
  unfold vl
  rw [k109,k61 _ _ w (by rw [k68]; simp; omega)]
theorem rd_lt (N p a w : ℕ) (hw : w < N + p) : rd N p a w = w:= by
  simp [rd,hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N + p) = a:= by
  simp [rd]
theorem rd_gt (N p a w : ℕ) (hw : N + p < w) : rd N p a w = w - 1:= by
  unfold rd
  split_ifs <;> omega
theorem k76 (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) : CleanL N (rdel N p a gs):= by
  intro j g hj
  by_cases hjp : j < p
  · rw [k78 N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [k77 N p a gs hp j (by omega)] at hj
    obtain ⟨g0,hg0,rfl⟩:= Option.map_eq_some_iff.1 hj
    have hc:= hcl (j + 1) g0 hg0
    have hmap : ∀ i,i < N + (j + 1) → rd N p a i < N + j:= by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
    · exact Vx ⟨h1,rd N p a i,hmap i hi,by simp [h2]⟩
    · exact Vy ⟨h1,rd N p a i,rd N p a k,hmap i hi,hmap k hk,by simp [h2]⟩
theorem k80 (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) :
    ∀ w : ℕ,w < N + p → vl (rdel N p a gs) x w = vl gs x w:= by
  have hcl' := k76 N p a gs hcl hp ha
  intro w
  induction w using Vk with
  | _ w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [vl_input _ x w hwN,vl_input _ x w hwN]
    · obtain ⟨j,rfl⟩ : ∃ j,w = N + j:= ⟨w - N,by omega⟩
      have hj : j < p:= by omega
      obtain ⟨g,hg⟩ : ∃ g,gs[j]? = some g:= ⟨gs[j],Y3 (by omega)⟩
      have hg' : (rdel N p a gs)[j]? = some g:= by rw [k78 N p a gs hp j hj,hg]
      rw [vl_gate _ hcl' x j g hg',vl_gate _ hcl x j g hg]
      congr 1
      apply Yd
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have:= (hcl j g hg).lt i hi; omega)
theorem rdel_all (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) (hx : vl gs x (N + p) = vl gs x a) :
    ∀ w : ℕ,vl (rdel N p a gs) x (rd N p a w) = vl gs x w:= by
  have hcl' := k76 N p a gs hcl hp ha
  have hlen:= k79 N p a gs hp
  intro w
  induction w using Vk with
  | _ w ih =>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact k80 N p a gs hcl hp ha x w hw
    · rw [rd_eq,hx]
      exact k80 N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j,rfl⟩ : ∃ j,w = N + (j + 1):= ⟨w - N - 1,by omega⟩
      have e : N + (j + 1) - 1 = N + j:= by omega
      rw [e]
      by_cases hjl : j + 1 < gs.length
      · obtain ⟨g,hg⟩ : ∃ g,gs[j + 1]? = some g:= ⟨gs[j + 1],Y3 hjl⟩
        have hg' : (rdel N p a gs)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:= by
          rw [k77 N p a gs hp j (by omega),hg]; rfl
        rw [vl_gate _ hcl' x j _ hg',vl_gate _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply Yd
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [k106 _ x _ (by omega),k106 _ x _ (by omega)]
theorem TailGE.zero (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) : TailGE N F gs 0 :=
  ⟨Nat.zero_le _,fun j h1 h2=> absurd h2 (by omega)⟩
theorem TailGE.mono {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t t' : ℕ}
    (h : TailGE N F gs t) (ht : t' ≤ t) : TailGE N F gs t' :=
  ⟨le_trans ht h.1,fun j h1 h2=> h.2 j (by omega) h2⟩
theorem TailGE.le {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t : ℕ}
    (h : TailGE N F gs t) : t ≤ gs.length:= h.1
theorem TailGE.lt_of_not {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t p : ℕ}
    (h : TailGE N F gs t) (hp : p < gs.length) (hn : ¬ TailOK N F gs p) : p + t < gs.length:= by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem k101 (N : ℕ) (F : (Fin N → Bool) → Bool) (gs new : List Gate) (p a t : ℕ)
    (S : (Fin N → Bool) → Prop) (hcl : CleanL N gs) (hp : p < gs.length) (ha : a < N + p)
    (ht : TailGE N F gs t) (hpt : p + t < gs.length)
    (hS : ∀ x,S x → vl gs x (N + p) = vl gs x a) (hF : ∀ x,¬ S x → F x = true)
    (hnew : ∀ i,i < new.length → TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)) :
    TailGE N F (rdel N p a gs ++ new) (t + new.length):= by
  have hlen:= k79 N p a gs hp
  have hl' : (rdel N p a gs ++ new).length = gs.length - 1 + new.length:= by
    simp; omega
  refine ⟨by rw [hl']; omega,?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj : gs.length - 1 ≤ j
  · have:= hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
  · have hok:= ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g,hg,hop⟩:= hok
    have hj' : (rdel N p a gs ++ new)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:= by
      rw [Y0 (by omega),k77 N p a gs hp j (by omega),hg]; rfl
    refine ⟨_,hj',?_⟩
    rcases hop with hop | ⟨hop,hbel⟩
    · exact Vx hop
    · refine Vy ⟨hop,fun x hx=> ?_⟩
      by_cases hSx : S x
      · apply hbel x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega),show N + (j + 1) - 1 = N + j by omega,
          ← k105 (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs0 : List Gate} {o o0 : ℕ}
    (h0 : Least N F gs0 o0) (hcl : CleanL N gs) (hev : ∀ x,vl gs x o = F x)
    (hle : gs.length ≤ gs0.length) : Least N F gs o :=
  ⟨hcl,hev,fun gs' o' hc he=> le_trans hle (h0.hmin gs' o' hc he)⟩
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k27 {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) (hne : D.Nonempty) : ∃ x y : Fin N → Bool,F x ≠ F y:= by
  obtain ⟨y,hy⟩:= hne
  obtain ⟨x,x',h⟩:= hD.nc y hy false
  exact ⟨_,_,h⟩
theorem k26 {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) {y : Fin N} (hy : y ∈ D) : Dep F y:= by
  have h0 : F (zeroOn D (fun _=> false)) = false:= by
    have : zeroOn D (fun _ : Fin N=> false) = fun _=> false:= by
      funext i; simp [zeroOn]
    rw [this]; exact hD.zero
  obtain ⟨x',-,hx'y,hF,hF'⟩:= hD.win y hy _ h0
  refine ⟨x',?_⟩
  rw [hx'y,hF,show (!false) = true from rfl,hF']
  simp
theorem k66 {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs' : List Gate} {o o' : ℕ}
    (L : Least N F gs o) (L' : Least N F gs' o') : gs.length = gs'.length :=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem vl_bin {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hin : g.inputs = [l,h] ∨ g.inputs = [h,l]) :
    (g.op = Jp → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
    (g.op = Jm → vl gs x (N + p) = (vl gs x l && vl gs x h)):= by
  rw [vl_gate gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [Jn,J3,J0]
theorem k72 {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))}
    {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n + 1)} {l h : ℕ}
    (hD : DeepHyp F D) (L : Least (n + 1) F gs o) (hf : Front D gs p g y l h)
    (hop : g.op = Jp) : ¬ TailOK (n + 1) F gs p:= by
  obtain ⟨hg,-,hin,hy,hlit,-⟩:= hf
  rintro ⟨g',hg',hop' | ⟨-,hbel⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'
    have key : ∀ b : Bool,(∀ x : Fin (n + 1) → Bool,x y = b → vl gs x l = true) → False:= by
      intro b hb
      obtain ⟨x,x',hne⟩:= hD.nc y hy b
      have : ∀ z : Fin (n + 1) → Bool,F (Ji z y b) = true:= by
        intro z
        apply hbel
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop,hb _ (by simp)]
        rfl
      exact hne (by rw [this,this])
    rcases hlit with rfl | ⟨pn,rfl,hpn⟩
    · apply key true
      intro x hx
      rw [vl_input gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl,vl_input gs x y y.isLt]
      simpa using hx
theorem stmtExt (hLift : StmtLift) (hX : k13) (hFront : k12) (hWin : StmtWin)
    (hTwo : StmtTwo) : StmtExt:= by
  classical
  intro n F D s hD hne hs
  have hnc:= k27 hD hne
  obtain ⟨gs0,o0,L0,hl0⟩:= k45 (n + 1) F s hnc hs
  let P : ℕ → Prop:= fun t=> ∃ (gs : List Gate) (o : ℕ),Least (n + 1) F gs o ∧
    TailGE (n + 1) F gs t
  have hP0 : P 0:= ⟨gs0,o0,L0,TailGE.zero _ _ _⟩
  have hbound : ∀ t,P t → t ≤ gs0.length:= by
    rintro t ⟨gs,o,L,ht⟩
    exact (k66 L L0) ▸ ht.le
  set M:= Nat.findGreatest P gs0.length with hM
  obtain ⟨gs,o,L,ht⟩ : P M:= Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ t,P t → t ≤ M:= fun t h=> Nat.le_findGreatest (hbound t h) h
  refine ⟨gs,o,L,by rw [k66 L L0]; exact hl0,?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone,hnoand⟩:= hstop
  obtain ⟨p,g,y,l,h,hf,hop⟩:= hFront n F D gs o hD hne L hone
  have hw:= hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg,hor,hin,-,-,-⟩:= id hf
  rcases hor with hand | hor
  ·
    obtain ⟨hbel,hhN⟩:= hw.2 hand
    obtain ⟨t,htr,htp⟩:= hnoand p g y l h hf hand hhN hop
    obtain ⟨r,g',q,hrp,hg',hand',hin',-⟩ :=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t,htp,htr⟩
    obtain ⟨gs',o',L',ht'⟩ : P (M + 2):= by
      rcases lt_or_gt_of_ne hrp with hlt | hlt
      · obtain ⟨gs',o',L',ht'⟩ :=
          hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
        exact ⟨gs',o',L',ht' M ht⟩
      · obtain ⟨gs',o',L',ht'⟩ :=
          hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
        exact ⟨gs',o',L',ht' M ht⟩
    have:= hmax _ ⟨gs',o',L',ht'⟩
    omega
  ·
    have hbel:= hw.1 hor
    obtain ⟨L',ht'⟩:= hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
    have:= hmax _ ⟨_,_,L',ht' (k72 hD L hf hor) M ht⟩
    omega
theorem stmtML (hAnd : StmtAnd) (hExt : StmtExt) : StmtML:= by
  intro n F D s hD hne hs
  have hnc:= k27 hD hne
  obtain ⟨gs,o,L,hls,halt⟩:= hExt n F D s hD hne hs
  rcases halt with hone | ⟨p,g,y,l,h,hf,hand,hhN,hop,honly⟩
  · simp only [k11,not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y,hy,p,q,hp,hq,hpq⟩ | ⟨y,hy,pn,hpn,p,q,hp,hq,hpq⟩
    · refine ⟨y,hy,?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3,-⟩ | ⟨h4,-⟩ | ⟨-,h4⟩
      · exact Vx (h3.mono le_rfl hls)
      · exact Vx (h4.mono (by omega) hls)
      · exact Vy (h4.mono le_rfl hls)
    · refine ⟨y,hy,Vx ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg,-,hin,hy,hlit,hfree⟩:= hf
    refine ⟨y,hy,?_⟩
    have hrd : Reads gs p h:= ⟨g,hg,by rcases hin with e | e <;> rw [e] <;> simp⟩
    have hhlt:= reads_lt L.hcl hrd
    have hplt:= k81 hrd
    have hdep:= k26 hD hy
    have hoh : o ≠ h:= by
      rintro rfl
      obtain ⟨x,hx⟩:= hdep
      apply hx
      rw [← L.hev,← L.hev]
      exact (k15 (Ji x y (!x y)) x gs _ _ _
        (k14 _ _)).2.2 o (by
          intro k hk
          have : k ≠ y:= fun e=> hfree y hy (e ▸ hk)
          simp [Jl this])
    obtain ⟨ph,rfl⟩ : ∃ ph,h = n + 1 + ph:= ⟨h - (n + 1),by omega⟩
    have hA:= hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
      honly hop hoh
    by_cases hl : l = (y : ℕ)
    · exact Vx ((hA.1 hl).mono le_rfl hls)
    · exact Vy ((hA.2 hl).mono le_rfl hls)
end Maj.EdgeFn
namespace Maj.Exchange
end Maj.Exchange
namespace Maj.Exchange
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
theorem k39 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    ∃ t : List Gate,(elim n gs acc).2 = acc.2 ++ t:= by
  induction gs with
  | nil=> intro acc; exact ⟨[],by simp [elim]⟩
  | cons g gs ih =>
    intro acc
    obtain ⟨t,ht⟩:= ih (elimStep n acc g)
    refine ⟨(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1.toList ++ t,?_⟩
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g):= rfl
    rw [h3,ht]
    simp [elimStep]
theorem k36 (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs,NOk g) → k < acc.1.length →
    (∃ c,acc.1.getD k (Stat.const false) = Stat.const c) →
    (elim n gs acc).2.length + gs.countP (fun g=> g.inputs.contains k)
      ≤ acc.2.length + gs.length:= by
  induction gs with
  | nil=> intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g):= rfl
    rw [h3,Y9,List.countP_cons]
    have h1:= ih (elimStep n acc g) (fun g' hg' => hok g' (Yi _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c,hc⟩:= hc
        refine ⟨c,?_⟩
        simp only [elimStep]
        rw [k60 _ _ _ _ (by omega)]; exact hc)
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c,hc⟩:= hc
      have hnok:= hok g Yj
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1 = none:= by
        apply k86
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length:= by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have hct : g.inputs.contains k = true:= by simpa using hkg
      simp only [hct,↓reduceIte]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1:= by
        simp only [elimStep,Y8]
        have:= k102 (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Stat.const false))).1
        omega
      have hct : g.inputs.contains k = false:= by simpa using hkg
      simp only [hct,Bool.false_eq_true,↓reduceIte]
      omega
def k91 (m h : ℕ) : List Stat :=
  (Yr m).map fun i=> if i = h then Stat.const true else Stat.wire i
theorem k92 (m h i : ℕ) :
    (k91 m h).getD i (Stat.const false) =
      if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false:= by
  unfold k91
  by_cases hi : i < m
  · simp [hi]
  · rw [Jy _ _ (by simp; omega)]; simp [hi]
theorem k64 (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length = n)
    (hh : (k108 pre y).getD h false = true) :
    Inv n y (k108 pre y) (k91 (n + pre.length) h,pre):= by
  have lw : (k108 pre y).length = n + pre.length:= by rw [k68,hy]
  refine ⟨by simp [k91,lw],?_⟩
  intro i
  rw [k92]
  by_cases hi : i < n + pre.length
  · by_cases hih : i = h
    · subst hih; simp only [hi,ite_true]; exact ⟨trivial,hh.symm⟩
    · simp only [hi,hih,ite_true,ite_false]; exact ⟨hi,rfl⟩
  · simp only [hi,ite_false]
    exact ⟨trivial,by rw [Jy _ _ (by omega)]; rfl⟩
end Maj.Exchange
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k44 (m h : ℕ) : (Exchange.k91 m h).length = m:= by
  simp [Exchange.k91]
theorem k42 (N k : ℕ) (gs : List Gate) (hcl : CleanL N gs) :
    CleanL N (gs.take k):= by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk : p < k
  · rw [if_pos hpk] at hp; exact hcl p g hp
  · rw [if_neg hpk] at hp; cases hp
theorem k43 (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
    (hok : ∀ g ∈ post,NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? = some g)
    (hop : g.op = Jp ∨ g.op = Jo) (hh : h ∈ g.inputs) (hlt : h < acc.1.length)
    (hst : acc.1.getD h (Stat.const false) = Stat.const true) :
    ∃ c,(elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c:= by
  obtain ⟨pre,post',rfl,rfl⟩:= split_at post q g hq
  rw [k40 N pre g post' acc _ _ (le_refl _)]
  have hgok : NOk g:= hok g (by simp)
  have hl : (elim N pre acc).1.length = acc.1.length + pre.length:= k37 N pre acc
  simp only [elimStep]
  rw [k59 _ _ _ _ hl]
  apply k85 _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h' => by simpa using hgok.2 h') true
  · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _; rfl
  · refine List.mem_map.2 ⟨h,hh,?_⟩
    rw [k38 N h _ pre acc hlt]; exact hst
theorem stmtExch : StmtExch:= by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl : ∀ x : Fin N → Bool,(Yo x).length = N:= by simp
  have hnotT : ¬ ∀ x : Fin N → Bool,F x = true:= by
    intro hT'
    obtain ⟨x,y,hxy⟩:= hnc
    exact hxy (by rw [hT' x,hT' y])
  have hex : ∃ x0 : Fin N → Bool,vl gs x0 h = true:= by
    by_contra hne
    push Not at hne
    exact hnotT fun x=> hcov x (by simpa using hne x)
  obtain ⟨x0,hx0⟩:= hex
  have hhs : h < N + gs.length:= by
    by_contra hlt
    rw [k106 gs x0 h (by omega)] at hx0
    cases hx0
  set k:= h + 1 - N with hk
  have hks : k ≤ gs.length:= by omega
  have hhk : h < N + k:= by omega
  set pre:= gs.take k with hpre
  set post:= gs.drop k with hpost
  have hlpre : pre.length = k:= by simp [hpre]; omega
  have hlpost : post.length = gs.length - k:= by simp [hpost]
  have hnok : ∀ g ∈ gs,NOk g:= k23 N gs hcl
  have hnokpost : ∀ g ∈ post,NOk g:= fun g hg=> hnok g (List.mem_of_mem_drop hg)
  have hclpre : CleanL N pre:= k42 N k gs hcl
  have hwg : ∀ y : List Bool,k108 gs y = k108 post (k108 pre y):= by
    intro y
    rw [← k109,hpre,hpost,Yt]
  have hwh : ∀ x : Fin N → Bool,vl gs x h = (k108 pre (Yo x)).getD h false:= by
    intro x
    show (k108 gs (Yo x)).getD h false = _
    rw [hwg,k61 _ _ _ (by rw [k68,hyl,hlpre]; exact hhk)]
  set acc0 : List Stat × List Gate:= (Exchange.k91 (N + pre.length) h,pre) with hacc0
  have hl0 : acc0.1.length = N + k:= by
    rw [hacc0,k44,hlpre]
  set acc:= elim N post acc0 with hacc
  have hinv : ∀ x : Fin N → Bool,vl gs x h = true →
      Inv N (Yo x) (k108 gs (Yo x)) acc:= by
    intro x hx
    rw [hwg,hacc]
    exact inv_elim N _ (hyl x) post _ _ (fun g hg=> (hnokpost g hg).1)
      (Exchange.k64 N h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨tl,htl⟩:= Exchange.k39 N post acc0
  rw [← hacc] at htl
  have hLk : acc.2.length = k + tl.length:= by rw [htl]; simp [hacc0,hlpre]
  have hclacc : CleanL N acc.2 :=
    k22 N (Yo x0) (hyl x0) post _ _ (fun g hg=> (hnokpost g hg).1)
      (Exchange.k64 N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre
  have hsth0 : acc0.1.getD h (Stat.const false) = Stat.const true:= by
    rw [hacc0,Exchange.k92]; simp [hlpre,hhk]
  have hsth : acc.1.getD h (Stat.const false) = Stat.const true:= by
    rw [hacc,k38 N h _ post acc0 (by omega)]; exact hsth0
  have hTk : ∀ t ∈ T,k ≤ t:= by
    intro t ht
    rcases hT t ht with hr | ⟨r,g,_,_,hrh,htr⟩
    · have:= reads_lt hcl hr; omega
    · have:= reads_lt hcl hrh; have:= reads_lt hcl htr; omega
  have hcount:= Helpers.k36 N acc0 post hnokpost (T.image fun t=> t - k) (by
    intro p hp
    obtain ⟨t,ht,rfl⟩:= Finset.mem_image.1 hp
    have htk:= hTk t ht
    have hpt : post[t - k]? = gs[t]? := by
      rw [hpost,Y2]; congr 1; omega
    rcases hT t ht with ⟨g,hg,hhg⟩ | ⟨r,g',hg',hop,hrh,⟨g,hg,hrg⟩⟩
    · refine ⟨g,by rw [hpt]; exact hg,h,hhg,?_,true,?_⟩
      · have:= (hcl t g hg).lt h hhg; omega
      · rw [← hacc]; exact hsth
    · refine ⟨g,by rw [hpt]; exact hg,N + r,hrg,?_,?_⟩
      · have:= (hcl t g hg).lt _ hrg; omega
      · have hrk : k ≤ r:= by have:= reads_lt hcl hrh; omega
        obtain ⟨g'',hg'',hhg''⟩:= hrh
        rw [hg'] at hg''
        cases hg''
        have hpr : post[r - k]? = some g' := by
          rw [hpost,Y2]
          have e : k + (r - k) = r:= by omega
          rw [e]; exact hg'
        obtain ⟨c,hc⟩:= k43 N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c,?_⟩
        have e : acc0.1.length + (r - k) = N + r:= by omega
        rw [e] at hc; exact hc)
  have hcard : (T.image fun t=> t - k).card = T.card:= by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have:= hTk a ha; have:= hTk b hb
    simp only at hab; omega
  rw [hcard,← hacc] at hcount
  have hsize : acc.2.length + T.card ≤ gs.length:= by
    have : acc0.2.length = k:= by simp [hacc0,hlpre]
    omega
  have hwhA : ∀ x : Fin N → Bool,(k108 acc.2 (Yo x)).getD h false = vl gs x h:= by
    intro x
    rw [htl,k109,hwh,k61 _ _ _ (by
      rw [k68,hyl]; simp [hacc0,hlpre]; exact hhk)]
  have hval : ∀ x : Fin N → Bool,vl gs x h = true →
      (acc.1.getD o (Stat.const false)).val (k108 acc.2 (Yo x)) = F x:= by
    intro x hx
    rw [((hinv x hx).2 o).2,← hev x]; rfl
  have hvalid : (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length) :=
    ((hinv x0 hx0).2 o).1
  cases hst : acc.1.getD o (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      exfalso
      apply hnotT
      intro x
      by_cases hx : vl gs x h = true
      · rw [← hval x hx,hst]; rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨pre ++ [⟨Jo,[h]⟩],N + k,?_,?_,?_⟩
      · intro p g hp
        by_cases hlt : p < pre.length
        · rw [Y0 hlt] at hp; exact hclpre p g hp
        · rw [Y1 (by omega)] at hp
          have hp0 : p - pre.length = 0:= by
            by_contra hne
            rw [List.getElem?_singleton,if_neg hne] at hp; cases hp
          rw [hp0,List.getElem?_singleton,if_pos rfl] at hp
          cases hp
          have hpl : p = k:= by omega
          rw [hpl]
          exact Vx ⟨rfl,h,by omega,rfl⟩
      · intro x
        show (k108 (pre ++ [⟨Jo,[h]⟩]) (Yo x)).getD (N + k) false = _
        rw [k109]
        have hl : (k108 pre (Yo x)).length = N + k:= by
          rw [k68,hyl,hlpre]
        show ((k108 pre (Yo x)) ++ [GateOp.not.eval
          ([h].map fun i=> (k108 pre (Yo x)).getD i false)]).getD (N + k) false = _
        rw [k59 _ _ _ _ hl]
        simp only [Ye,Yf,Jn,List.headD_cons]
        rw [← hwh]
        by_cases hx : vl gs x h = true
        · rw [hx,← hval x hx,hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [Y8,Y9,Ya,hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj : j < N + acc.2.length:= hvalid
    set L:= acc.2.length with hL
    refine ⟨acc.2 ++ [⟨Jo,[h]⟩,⟨Jp,[j,N + L]⟩],N + L + 1,?_,?_,?_⟩
    · intro p g hp
      by_cases hlt : p < L
      · rw [Y0 hlt] at hp; exact hclacc p g hp
      · rw [Y1 (by omega)] at hp
        by_cases h0 : p - L = 0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hp
          subst hp
          have hpl : p = L:= by omega
          rw [hpl]
          exact Vx ⟨rfl,h,by omega,rfl⟩
        · by_cases h1 : p - L = 1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl : p = L + 1:= by omega
            rw [hpl]
            exact Vy ⟨Vy rfl,j,N + L,by omega,by omega,rfl⟩
          · obtain ⟨d,hd⟩ : ∃ d,p - L = d + 2:= ⟨p - L - 2,by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (k108 (acc.2 ++ [⟨Jo,[h]⟩,⟨Jp,[j,N + L]⟩])
        (Yo x)).getD (N + L + 1) false = _
      rw [k109]
      set W:= k108 acc.2 (Yo x) with hW
      have hl : W.length = N + L:= by rw [hW,k68,hyl]
      set W' := W ++ [GateOp.not.eval ([h].map fun i=> W.getD i false)] with hW'
      have hl' : W'.length = N + L + 1:= by simp [hW',hl]
      show (W' ++ [GateOp.or.eval ([j,N + L].map fun i=> W'.getD i false)]).getD
        (N + L + 1) false = _
      rw [k59 _ _ _ _ hl']
      have e1 : W'.getD j false = W.getD j false:= Jx _ _ _ _ (by omega)
      have e2 : W'.getD (N + L) false = !(W.getD h false):= by
        rw [hW',k59 _ _ _ _ hl]; simp [Jn]
      simp only [Ye,Yf,Jn,Jq,Jr,
        id,J5,e1,e2]
      rw [hW,hwhA]
      by_cases hx : vl gs x h = true
      · rw [hx,← hval x hx,hst]; simp [Stat.val]
      · have hx' : vl gs x h = false:= by simpa using hx
        rw [hcov x hx',hx']; simp
    · simp only [Y8,Y9,Ya]
      omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k73 {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hev : ∀ x,vl gs x o = F x) (hnc : ∃ x y : Fin N → Bool,F x ≠ F y) :
    o < N + gs.length:= by
  by_contra hc
  obtain ⟨x,y,hxy⟩:= hnc
  apply hxy
  rw [← hev x,← hev y,k106 _ x o (by omega),k106 _ y o (by omega)]
theorem stmtLift : StmtLift:= by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl:= hle.hcl
  have hp : p < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
  have hlen:= k79 N p l gs hp
  have ho:= k73 hle.hev hnc
  have hlh : l < N + p ∧ h < N + p:= by
    rcases hcl p g hg with ⟨h1,_⟩ | ⟨_,j,k,hj,hk,h2⟩
    · rw [hop] at h1; cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl,hh⟩:= hlh
  have hS : ∀ x : Fin N → Bool,vl gs x h = false → vl gs x (N + p) = vl gs x l:= by
    intro x hx
    rw [vl_gate _ hcl x p g hg,hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx,Jn]
  have hro : rd N p l o < N + (gs.length - 1):= by
    unfold rd; split_ifs <;> omega
  set gs2:= rdel N p l gs ++ [⟨Jp,[rd N p l o,h]⟩] with hgs2
  have hcl' := k76 N p l gs hcl hp hl
  have hcl2 : CleanL N gs2:= by
    intro j g' hj
    by_cases hj' : j < (rdel N p l gs).length
    · rw [hgs2,Y0 hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2,Y1 (by omega)] at hj
      obtain ⟨e1,e2⟩:= List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej : j = (rdel N p l gs).length:= by omega
      subst ej
      simp at e2
      subst e2
      exact Vy ⟨Vy rfl,rd N p l o,h,by omega,by omega,rfl⟩
  have hlast : (gs2)[gs.length - 1]? = some ⟨Jp,[rd N p l o,h]⟩:= by
    rw [hgs2,Y1 (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega]; rfl
  have hval : ∀ x : Fin N → Bool,vl gs2 x (N + (gs.length - 1)) = F x:= by
    intro x
    rw [vl_gate _ hcl2 x _ _ hlast]
    have e1 : vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o) :=
      k105 _ _ x _ (by omega)
    have e2 : vl gs2 x h = vl gs x h:= by
      rw [k105 _ _ x _ (by omega),k80 N p l gs hcl hp hl x h hh]
    simp only [List.map,Jn,e1,e2]
    cases hx : vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o,hle.hev x]; simp
    · rw [hbel x hx]; simp
  refine ⟨least_of hle hcl2 hval (by simp [hgs2]; omega),?_⟩
  intro hnt t ht
  have hpt:= ht.lt_of_not hp hnt
  have:= k101 N F gs [⟨Jp,[rd N p l o,h]⟩] p l t
    (fun x : Fin N → Bool=> vl gs x h = false) hcl hp hl ht hpt hS
    (fun x hx=> hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_,by simpa using hlast,Vy ⟨rfl,fun x hx=> ?_⟩⟩
    rw [← hval x]; simpa using hx
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k71 {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {j : ℕ} {g : Gate}
    (hg : gs[j]? = some g) (hop : g.op = Jm) : ¬ TailOK N F gs j:= by
  rintro ⟨g0,hg0,h | ⟨h,_⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem k104 {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = Jm)
    (hin : g.inputs = [l,h] ∨ g.inputs = [h,l]) (hx : vl gs x h = true) :
    vl gs x (N + p) = vl gs x l:= by
  rw [vl_gate gs hcl x p g hg,hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [Jn,hx]
theorem k98 : k13:= by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl:= hL.hcl
  have hp's : p' < gs.length:= (List.getElem?_eq_some_iff.1 hg').1
  have hl : l < N + p:= (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh : h < N + p:= (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq : q < N + p' := (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho : o < N + gs.length:= by
    by_contra hc
    obtain ⟨x,y,hxy⟩:= hnc
    apply hxy
    rw [← hL.hev x,← hL.hev y,k106 _ x o (by omega),k106 _ y o (by omega)]
  have hcl1:= k76 N p' q gs hcl hp's hq
  have hlen1:= k79 N p' q gs hp's
  have hp1 : p < (rdel N p' q gs).length:= by omega
  have hg1 : (rdel N p' q gs)[p]? = some g:= by rw [k78 N p' q gs hp's p hpp,hg]
  have hcl2:= k76 N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2:= k79 N p l (rdel N p' q gs) hp1
  have ho2 : rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length:= by
    unfold rd
    split_ifs <;> omega
  have hh2 : h < N + (rdel N p l (rdel N p' q gs)).length:= by omega
  have hgood : ∀ x : Fin N → Bool,vl gs x h = true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h = true:= by
    intro x hx
    have hx1:= k104 gs hcl x p' q h g' hg' hop' hin' hx
    have hx2 : vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l:= by
      rw [k80 N p' q gs hcl hp's hq x (N + p) (by omega),
        k80 N p' q gs hcl hp's hq x l (by omega)]
      exact k104 gs hcl x p l h g hg hop hin hx
    refine ⟨?_,?_⟩
    · rw [rdel_all N p l _ hcl1 hp1 hl x hx2,rdel_all N p' q gs hcl hp's hq x hx1,hL.hev x]
    · rw [k80 N p l _ hcl1 hp1 hl x h hh,
        k80 N p' q gs hcl hp's hq x h (by omega),hx]
  set gs2:= rdel N p l (rdel N p' q gs) with hgs2
  set o2:= rd N p l (rd N p' q o) with ho2def
  set new : List Gate:= [⟨Jo,[h]⟩,⟨Jp,[o2,N + gs2.length]⟩] with hnew
  have hget0 : (gs2 ++ new)[gs2.length]? = some ⟨Jo,[h]⟩:= by simp [hnew]
  have hget1 : (gs2 ++ new)[gs2.length + 1]? = some ⟨Jp,[o2,N + gs2.length]⟩:= by
    simp [hnew]
  have hclA : CleanL N (gs2 ++ new):= by
    intro j g0 hj
    by_cases hj2 : j < gs2.length
    · rw [Y0 hj2] at hj
      exact hcl2 j g0 hj
    · rw [Y1 (by omega)] at hj
      have hjl : j - gs2.length < 2:= by
        have:= (List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega : j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Vx ⟨rfl,h,by omega,rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Vy ⟨Vy rfl,o2,N + gs2.length,by omega,by omega,rfl⟩
  have hvtop : ∀ x : Fin N → Bool,vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x:= by
    intro x
    have h0 : vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h:= by
      rw [vl_gate _ hclA x _ _ hget0]
      simp [Jn,k105 gs2 new x h hh2]
    rw [vl_gate _ hclA x _ _ hget1]
    simp only [Jn,Ye,Yf,Jq,Jr,id,
      J5]
    rw [h0,k105 gs2 new x o2 ho2]
    by_cases hx : vl gs x h = true
    · obtain ⟨e1,e2⟩:= hgood x hx
      rw [e1,e2]
      simp
    · have hF:= hbel x (by simpa using hx)
      have e2 : vl gs2 x h = vl gs x h:= by
        rw [hgs2,k80 N p l _ hcl1 hp1 hl x h hh,
          k80 N p' q gs hcl hp's hq x h (by omega)]
      rw [hF,e2]
      simp [hx]
  have hlenA : (gs2 ++ new).length = gs.length:= by simp [hnew]; omega
  refine ⟨gs2 ++ new,N + (gs2.length + 1),
    least_of hL hclA hvtop (le_of_eq hlenA),?_⟩
  intro t ht
  have hpt' : p' + t < gs.length:= ht.lt_of_not hp's (k71 hg' hop')
  have hF : ∀ x : Fin N → Bool,¬ (vl gs x h = true) → F x = true :=
    fun x hx=> hbel x (by simpa using hx)
  have ht1 : TailGE N F (rdel N p' q gs) t:= by
    have:= k101 N F gs [] p' q t (fun x=> vl gs x h = true) hcl hp's hq ht hpt'
      (fun x hx=> k104 gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi=> absurd hi (by simp))
    simpa using this
  have hS2 : ∀ x : Fin N → Bool,vl gs x h = true →
      vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l:= by
    intro x hx
    rw [k80 N p' q gs hcl hp's hq x (N + p) (by omega),
      k80 N p' q gs hcl hp's hq x l (by omega)]
    exact k104 gs hcl x p l h g hg hop hin hx
  have hlen2' : gs2.length = (rdel N p' q gs).length - 1:= by omega
  have:= k101 N F (rdel N p' q gs) new p l t (fun x=> vl gs x h = true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2 : i < 2:= by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_,by simpa using hget0,Vx rfl⟩
      · refine ⟨_,hget1,Vy ⟨rfl,fun x hx=> ?_⟩⟩
        rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl,hvtop x] at hx
        exact hx)
  simpa [hnew] using this
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
def andSwap (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate :=
  gs.set ph ⟨Jo,[(y : ℕ)]⟩
theorem k20 (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
    (andSwap gs ph y).length = gs.length:= by
  simp [andSwap]
theorem k19 (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r ≠ ph) :
    (andSwap gs ph y)[r]? = gs[r]? := by
  simp [andSwap,Ne.symm hr]
theorem k18 (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph < gs.length) :
    (andSwap gs ph y)[ph]? = some ⟨Jo,[(y : ℕ)]⟩:= by
  simp [andSwap,hph]
theorem k17 {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : CleanL N gs)
    (hph : ph < gs.length) : CleanL N (andSwap gs ph y):= by
  intro r g' hr'
  by_cases hrp : r = ph
  · subst hrp
    rw [k18 gs r y hph] at hr'
    cases hr'
    exact Vx ⟨rfl,y,by omega,rfl⟩
  · rw [k19 gs ph y r hrp] at hr'
    exact hcl r g' hr'
theorem k16 {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (p ph l : ℕ) (g : Gate)
    (y : Fin N) (hph : ph < gs.length) (hgp : gs[p]? = some g) (hop : g.op = Jm)
    (hin : g.inputs = [l,N + ph] ∨ g.inputs = [N + ph,l]) (hlne : l ≠ N + ph)
    (hone : ∀ t,Reads gs t (N + ph) → t = p) (x : Fin N → Bool) (hlx : vl gs x l = false) :
    ∀ w,w ≠ N + ph → vl (andSwap gs ph y) x w = vl gs x w:= by
  have hcl' := k17 gs ph y hcl hph
  have hlen:= k20 gs ph y
  intro w
  induction w using Vk with
  | _ w ih =>
    intro hw
    by_cases hwk : w < N
    · rw [vl_input _ x w hwk,vl_input gs x w hwk]
    · obtain ⟨r,rfl⟩ : ∃ r,w = N + r:= ⟨w - N,by omega⟩
      have hrp : r ≠ ph:= fun e=> hw (by rw [e])
      cases hr : gs[r]? with
      | none =>
        have hl : gs.length ≤ r:= List.getElem?_eq_none_iff.1 hr
        rw [k106 _ x _ (by omega),k106 gs x _ (by omega)]
      | some g' =>
        have hr' : (andSwap gs ph y)[r]? = some g' := by
          rw [k19 gs ph y r hrp]; exact hr
        rw [vl_gate _ hcl' x r g' hr',vl_gate gs hcl x r g' hr]
        by_cases hrp' : r = p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt : l < N + r:= (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl' : vl (andSwap gs ph y) x l = false:= by rw [ih l hllt hlne]; exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [Jn,hl',hlx]
        · congr 1
          apply Yd
          intro a ha
          have hlt:= (hcl r g' hr).lt a ha
          exact ih a hlt (fun e=> hrp' (hone r ⟨g',hr,e ▸ ha⟩))
theorem k21 {N : ℕ} (x : Fin N → Bool) (y : Fin N) (b : Bool) :
    Ji x y b y = b:= Function.update_self y b x
theorem and_core (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ)
    (g : Gate) (y : Fin (n + 1)) (L : Least (n + 1) F gs o) (b : Bool)
    (hnc : ∃ x x' : Fin (n + 1) → Bool,
      F (Ji x y b) ≠ F (Ji x' y b))
    (hgp : gs[p]? = some g) (hop : g.op = Jm)
    (hin : g.inputs = [l,n + 1 + ph] ∨ g.inputs = [n + 1 + ph,l]) (hlne : l ≠ n + 1 + ph)
    (hph : ph < gs.length) (hone : ∀ t,Reads gs t (n + 1 + ph) → t = p)
    (ho2 : o ≠ n + 1 + ph)
    (hlx : ∀ x : Fin (n + 1) → Bool,x y = b → vl gs x l = false)
    (S : Finset ℕ) (hS : ∀ q ∈ S,RC n (andSwap gs ph y) y b q) :
    Drop F y b S.card gs.length:= by
  have hcl' := k17 gs ph y L.hcl hph
  have hag : ∀ x : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Ji x y b) o = F (Ji x y b):= by
    intro x
    rw [k16 gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (k21 x y b)) o ho2,L.hev]
  have hnc' : ∃ x x' : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Ji x y b) o
        ≠ vl (andSwap gs ph y) (Ji x' y b) o:= by
    obtain ⟨x,x',h⟩:= hnc
    exact ⟨x,x',by rw [hag,hag]; exact h⟩
  obtain ⟨s',hs',hc⟩:= save n (fun x=> vl (andSwap gs ph y) x o) (andSwap gs ph y) o hcl'
    (fun _=> rfl) y b hnc' S hS
  refine ⟨s',by rw [k20] at hs'; exact hs',?_⟩
  have e : (fun x : Fin (n + 1) → Bool=> F (Ji x y b))
      = fun x=> (fun x=> vl (andSwap gs ph y) x o) (Ji x y b):= by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc
theorem stmtAnd : StmtAnd:= by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc : ∃ x x' : Fin (n + 1) → Bool,F x ≠ F x' := by
    obtain ⟨x,x',h⟩:= hnc false
    exact ⟨_,_,h⟩
  have hlmem : l ∈ g.inputs:= by rcases hin with h | h <;> simp [h]
  have hhmem : n + 1 + ph ∈ g.inputs:= by rcases hin with h | h <;> simp [h]
  have hp : p < gs.length:= (List.getElem?_eq_some_iff.1 hgp).1
  have hphp : n + 1 + ph < n + 1 + p:= (L.hcl p g hgp).lt _ hhmem
  have hllt : l < n + 1 + p:= (L.hcl p g hgp).lt _ hlmem
  have hlne : l ≠ n + 1 + ph:= by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [vl_gate gs L.hcl u p g hgp,hop]
    rcases hin with h | h <;> rw [h,← e] <;> simp [Jn]
  have hcl' := k17 gs ph y L.hcl hph
  have hgp' : (andSwap gs ph y)[p]? = some g:= by
    rw [k19 gs ph y p (by omega)]; exact hgp
  obtain ⟨S,hpS,hSr⟩:= L.live hfnc p hp ho1
  have hSr' : Reads (andSwap gs ph y) S (n + 1 + p):= by
    obtain ⟨g',hg',hm⟩:= hSr
    exact ⟨g',by rw [k19 gs ph y S (by omega)]; exact hg',hm⟩
  have hphR : Reads (andSwap gs ph y) ph y:= ⟨_,k18 gs ph y hph,by simp⟩
  have hpR : Reads (andSwap gs ph y) p l:= ⟨g,hgp',hlmem⟩
  refine ⟨fun hly=> ?_,fun hly=> ?_⟩
  ·
    subst hly
    have hlx : ∀ x : Fin (n + 1) → Bool,x y = false → vl gs x y = false:= by
      intro x hx
      rw [vl_input gs x y y.isLt]
      exact hx
    have hcp : IsC n (andSwap gs ph y) y false (n + 1 + p) :=
      k65 hcl' y p g hgp' hlmem false (Vy (by simp [fixBit,hop]))
    have h3:= and_core n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph,p,S} (by
        intro q hq
        simp only [Jd,Je] at hq
        rcases hq with rfl | rfl | rfl
        · exact rc_input false hphR
        · exact rc_input false hpR
        · exact k75 hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph,p,S,by omega,by omega,by omega,rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn,rfl,hpn⟩
    · exact absurd e hly
    have hpnp : pn < p:= by omega
    have hpnph : pn ≠ ph:= fun e=> hlne (by rw [e])
    have hpn' : (andSwap gs ph y)[pn]? = some ⟨Jo,[(y : ℕ)]⟩:= by
      rw [k19 gs ph y pn hpnph]; exact hpn
    have hlx : ∀ x : Fin (n + 1) → Bool,x y = true → vl gs x (n + 1 + pn) = false:= by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y : ℕ) rfl rfl,vl_input gs x y y.isLt]
      simp [hx]
    have hpnR : Reads (andSwap gs ph y) pn y:= ⟨_,hpn',by simp⟩
    obtain ⟨c,hc⟩:= k65 hcl' y pn _ hpn' (by simp) true (Vx rfl)
    have hc0 : c = false:= by
      have h1:= k89 n _ hcl' y true _ c hc (fun _=> false)
      rw [vl_not _ hcl' _ pn _ hpn' (y : ℕ) rfl rfl,vl_input _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp : IsC n (andSwap gs ph y) y true (n + 1 + p) :=
      k25 n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc,fixBit,hop])
    have h4:= and_core n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph,pn,p,S} (by
        intro q hq
        simp only [Jd,Je] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact rc_input true hphR
        · exact rc_input true hpnR
        · exact k75 hpR ⟨false,hc⟩
        · exact k75 hSr' hcp)
    have hcard : ({ph,pn,p,S} : Finset ℕ).card = 4:= by
      rw [Jb (by simp; omega),
        Finset.card_eq_three.2 ⟨pn,p,S,by omega,by omega,by omega,rfl⟩]
    rwa [hcard] at h4
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem vl_dfree {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : DFree D gs h)
    (u u' : Fin N → Bool) (hu : ∀ i,i ∉ D → u i = u' i) : vl gs u h = vl gs u' h:= by
  unfold vl
  exact (k15 u u' gs _ _ _ (k14 _ _)).2.2 h (fun i hi =>
    hu i (fun hiD=> hD i hiD hi))
theorem k74 {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL N gs) (hev : ∀ x : Fin N → Bool,vl gs x o = F x) (y : Fin N)
    (hnc : ∀ b : Bool,∃ x x' : Fin N → Bool,
      F (Ji x y b) ≠ F (Ji x' y b))
    (l : ℕ) (hl : IsLit N gs y l) : o ≠ l:= by
  intro e
  subst e
  obtain ⟨x,x',hne⟩:= hnc false
  apply hne
  rw [← hev,← hev]
  rcases hl with e | ⟨pn,e,hpn⟩
  · rw [e,vl_input _ _ _ y.isLt,vl_input _ _ _ y.isLt]
    simp
  · rw [e,vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl,vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
      vl_input _ _ _ y.isLt,vl_input _ _ _ y.isLt]
    simp
theorem win_core {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)} {gs : List Gate}
    {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : CleanL N gs)
    (hev : ∀ x : Fin N → Bool,vl gs x o = F x) (hO : k11 D gs)
    (hF : Front D gs p g y l h) : ∀ x : Fin N → Bool,vl gs x h = fixBit g → F x = true:= by
  obtain ⟨hp,hop,hin,hy,hl,hD⟩:= hF
  intro x hx
  cases hFx : F x with
  | true=> rfl
  | false =>
  exfalso
  have hz : F (zeroOn D x) = false:= by
    cases e : F (zeroOn D x) with
    | false=> rfl
    | true=> rw [H.mono x e] at hFx; cases hFx
  obtain ⟨x',hx'D,_,hF0,hF1⟩:= H.win y hy x hz
  have hagr : ∀ i,i ∉ D → x i = Ji x' y true i:= by
    intro i hi
    have hiy : i ≠ y:= fun e=> hi (e ▸ hy)
    rw [Jl hiy,hx'D i hi]
  have hagr' : ∀ i,i ∉ D → x i = x' i:= fun i hi=> (hx'D i hi).symm
  have hlmem : l ∈ g.inputs:= by rcases hin with e | e <;> simp [e]
  have hhmem : h ∈ g.inputs:= by rcases hin with e | e <;> simp [e]
  have hc1 : vl gs x' (N + p) = fixBit g :=
    vl_abs gs hcl x' p g hp hop h hhmem (by rw [← vl_dfree hD x x' hagr']; exact hx)
  have hc2 : vl gs (Ji x' y true) (N + p) = fixBit g :=
    vl_abs gs hcl _ p g hp hop h hhmem (by rw [← vl_dfree hD x _ hagr]; exact hx)
  have hol : o ≠ l:= k74 hcl hev y (H.nc y hy) l hl
  have hoy : o ≠ (y : ℕ):= k74 hcl hev y (H.nc y hy) y (Vx rfl)
  have key:= agree_B gs hcl x' (Ji x' y true) (fun j=> j = (y : ℕ) ∨ j = l)
    (o + 1)
    (by
      intro j hj hB
      rw [vl_input _ _ _ hj,vl_input _ _ _ hj]
      have hne : (⟨j,hj⟩ : Fin N) ≠ y:= fun e=> hB (Vx (by rw [← e]))
      rw [Jl hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a,ha,hBa⟩:= hBa
      have hreads : Reads gs q a:= ⟨g',hq,ha⟩
      have hqp : q = p:= by
        rcases hl with el | ⟨pn,el,hpn⟩
        · have hay : a = (y : ℕ):= by
            rcases hBa with e | e
            · exact e
            · rw [e,el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g,hp,el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq' := hO.1 y hy q pn (e ▸ hreads) ⟨_,hpn,by simp⟩
            apply hBq
            right
            rw [el,hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el,← e]; exact hreads)
              ⟨g,hp,el ▸ hlmem⟩
      rw [hqp,hc1,hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev,hev,hF0,hF1] at key
  cases key
theorem stmtWin : StmtWin:= by
  intro n F D gs o p g y l h H L hO hF
  have core:= win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx=> core x (by simp [fixBit,e,hx]),
    fun e=> ⟨fun x hx=> core x (by simp [fixBit,e,hx]),?_⟩⟩
  by_contra hge
  have hlt : h < n + 1:= by omega
  have h0:= core (fun _=> false) (by rw [vl_input _ _ _ hlt]; simp [fixBit,e])
  rw [H.zero] at h0
  cases h0
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k107 {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
    (hy : y ∉ (k99 gs (k63 N)).getD h ∅) (x : Fin N → Bool) (b : Bool) :
    vl gs (Ji x y b) h = vl gs x h:= by
  have A:= k15 (Ji x y b) x gs _ _ _
    (k14 (Ji x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy : i ≠ y:= fun e=> hy (e ▸ hi)
  exact Jl hiy b x
theorem stmtTwo : StmtExch → StmtWin → StmtTwo:= by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp,_,hin,hyD,hlit,hfree⟩:= hF
  have hcl:= L.hcl
  have hnc : ∃ x x' : Fin (n + 1) → Bool,F x ≠ F x' := by
    obtain ⟨x,x',hx⟩:= hD.nc y hyD false
    exact ⟨_,_,hx⟩
  obtain ⟨-,hW⟩:= hWin n F D gs o p g y l h hD L hOne ⟨hgp,Vx hand,hin,hyD,hlit,hfree⟩
  obtain ⟨hcov,hhN⟩:= hW hand
  have hT : ∀ T : Finset ℕ,(∀ t ∈ T,Reads gs t h ∨ ∃ (r : ℕ) (g : Gate),gs[r]? = some g ∧
      (g.op = Jp ∨ g.op = Jo) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2:= by
    intro T hTm
    obtain ⟨gs',o',hc',he',hlen⟩:= hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have:= L.hmin gs' o' hc' he'
    omega
  have hpread : Reads gs p h:= ⟨g,hgp,by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r,hrp,hrr⟩:= hsec
  have hall : ∀ t,Reads gs t h → t = p ∨ t = r:= by
    intro t ht
    by_contra hne
    push_neg at hne
    have:= hT {p,r,t} (by
      intro u hu
      simp only [Jd,Je] at hu
      rcases hu with rfl | rfl | rfl
      · exact Vx hpread
      · exact Vx hrr
      · exact Vx ht)
    rw [Jb (by simp [hrp.symm,hne.1.symm]),
      Jb (by simp [hne.2.symm]),Jc] at this
    omega
  obtain ⟨gr,hgr,hhr⟩:= hrr
  have hrlen : r < gs.length:= (List.getElem?_eq_some_iff.1 hgr).1
  have hhlt : h < n + 1 + r:= reads_lt hcl ⟨gr,hgr,hhr⟩
  rcases hcl r gr hgr with ⟨hnot,j,_,hjin⟩ | ⟨hop,j,k,_,_,hjk⟩
  ·
    exfalso
    have hj : j = h:= by rw [hjin] at hhr; simp at hhr; exact hhr.symm
    rw [hj] at hjin
    by_cases ho : o = n + 1 + r
    ·
      have h0 : F (zeroOn D (fun _=> false)) = false:= by
        have : zeroOn D (fun _ : Fin (n + 1)=> false) = fun _=> false:= by
          funext i; simp [zeroOn]
        rw [this]; exact hD.zero
      obtain ⟨x',_,hx'y,hFx',hFx''⟩:= hD.win y hyD _ h0
      have e1:= L.hev x'
      have e2:= L.hev (Ji x' y true)
      rw [ho,vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [k107 gs h y (hfree y hyD) x' true] at e2
      have : F x' = F (Ji x' y true):= by rw [← e1,← e2]
      rw [this,hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t,hrt,htr⟩:= L.live hnc r hrlen ho
      have htp : t ≠ p:= by
        rintro rfl
        obtain ⟨g2,hg2,hmem⟩:= htr
        have:= gate_eq hgp hg2 rfl
        subst this
        have hm : n + 1 + r = l ∨ n + 1 + r = h:= by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn,e',hpn⟩
          · have:= y.isLt; omega
          · have hrpn : r = pn:= by omega
            subst hrpn
            have:= gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have:= y.isLt; omega
        · omega
      have:= hT {p,r,t} (by
        intro u hu
        simp only [Jd,Je] at hu
        rcases hu with rfl | rfl | rfl
        · exact Vx hpread
        · exact Vx ⟨gr,hgr,hhr⟩
        · exact Vy ⟨r,gr,hgr,Vy hnot,⟨gr,hgr,hhr⟩,htr⟩)
      rw [Jb (by simp [hrp.symm,htp.symm]),
        Jb (by simp; omega),Jc] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r,gr,(if j = h then k else j),hrp,hgr,hop,?_,hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh : j = h
      · subst hjh; right; simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho : o = n + 1 + r
      ·
        apply hnc.elim
        intro x hx
        obtain ⟨x',hxx'⟩:= hx
        have key : ∀ z : Fin (n + 1) → Bool,F z = true:= by
          intro z
          cases hz : vl gs z h
          · exact hcov z hz
          · rw [← L.hev z,ho,vl_gate gs hcl z r gr hgr,hop,hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [Jn,hz]
        exact hxx' (by rw [key x,key x'])
      · obtain ⟨t,hrt,htr⟩:= L.live hnc r hrlen ho
        have htp : t ≠ p:= by
          rintro rfl
          obtain ⟨g2,hg2,hmem⟩:= htr
          have:= gate_eq hgp hg2 rfl
          subst this
          have hm : n + 1 + r = l ∨ n + 1 + r = h:= by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn,e',hpn⟩
            · have:= y.isLt; omega
            · have hrpn : r = pn:= by omega
              subst hrpn
              have:= gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have:= hT {p,r,t} (by
          intro u hu
          simp only [Jd,Je] at hu
          rcases hu with rfl | rfl | rfl
          · exact Vx hpread
          · exact Vx ⟨gr,hgr,hhr⟩
          · exact Vy ⟨r,gr,hgr,Vx hop,⟨gr,hgr,hhr⟩,htr⟩)
        rw [Jb (by simp [hrp.symm,htp.symm]),
          Jb (by simp; omega),Jc] at this
        omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Maj.Helpers
open Maj.Helpers.Readers
theorem k54 {m : ℕ} (gs : List Gate) :
    ∀ L : List (Finset (Fin m)),∃ T,k99 gs L = L ++ T:= by
  induction gs with
  | nil=> intro L; exact ⟨[],by simp [k99]⟩
  | cons g gs ih =>
    intro L
    obtain ⟨T,hT⟩:= ih (L ++ [gateSupp L g])
    exact ⟨[gateSupp L g] ++ T,by
      show k99 gs (L ++ [gateSupp L g]) = _
      rw [hT,List.append_assoc]⟩
theorem k53 {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i < m) :
    (k99 gs (k63 m)).getD i ∅ = {(⟨i,hi⟩ : Fin m)}:= by
  obtain ⟨T,hT⟩:= k54 gs (k63 m)
  rw [hT,Jx _ _ _ _ (by simp [k63]; exact hi)]
  simp [k63,hi]
theorem k51 {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m + gs.length ≤ w) :
    (k99 gs (k63 m)).getD w ∅ = ∅ :=
  Jy _ _ (by rw [k67]; simp [k63]; omega)
theorem k52 {m : ℕ} (gs : List Gate) (hcl : CleanL m gs) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (i : Fin m) :
    i ∈ (k99 gs (k63 m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs,i ∈ (k99 gs (k63 m)).getD a ∅ := by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= split_at gs p g hp
  set L0:= k99 pre (k63 m) with hL0
  have hl0 : L0.length = m + pre.length:= by rw [hL0,k67]; simp [k63]
  have e : k99 (pre ++ g :: post) (k63 m)
      = k99 post (L0 ++ [gateSupp L0 g]):= by
    rw [k100]; rfl
  obtain ⟨T,hT⟩:= k54 post (L0 ++ [gateSupp L0 g])
  have full : ∀ j,j < m + pre.length →
      (k99 (pre ++ g :: post) (k63 m)).getD j ∅ = L0.getD j ∅ := by
    intro j hj
    rw [e,hT,Jx _ _ _ _ (by simp [hl0]; omega),k60 _ _ _ _ (by omega)]
  have top : (k99 (pre ++ g :: post) (k63 m)).getD (m + pre.length) ∅
      = gateSupp L0 g:= by
    rw [e,hT,Jx _ _ _ _ (by simp [hl0]),← hl0,k58]
  rw [top,k70]
  constructor
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [full a (hlt a ha)]; exact hia⟩
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [← full a (hlt a ha)]; exact hia⟩
section
variable {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))} {gs : List Gate}
  {o : ℕ}
theorem k49 (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool) :
    ¬ ∀ u,F u = xor (u y) c:= by
  intro h
  obtain ⟨x,x',hx⟩:= DH.nc y hy false
  apply hx
  rw [h,h]
  simp
theorem k48 (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) :
    ∃ x x' : Fin (n + 1) → Bool,F x ≠ F x' := by
  obtain ⟨x,x',hx⟩:= DH.nc y hy false
  exact ⟨_,_,hx⟩
theorem k46 (DH : DeepHyp F D) (L : Least (n + 1) F gs o) {y : Fin (n + 1)} (hy : y ∈ D) :
    y ∈ (k99 gs (k63 (n + 1))).getD o ∅ := by
  have hz : zeroOn D (fun _ : Fin (n + 1)=> false) = fun _=> false:= by
    funext i; simp [zeroOn]
  obtain ⟨x',-,-,hF0,hF1⟩:= DH.win y hy (fun _=> false) (by rw [hz]; exact DH.zero)
  by_contra hno
  have hag:= (k15 (Ji x' y true) x' gs _ _ _
    (k14 _ _)).2.2 o (by
      intro k hk
      have : k ≠ y:= fun e=> hno (e ▸ hk)
      simp [Jl this])
  have e : F (Ji x' y true) = F x' := by
    rw [← L.hev,← L.hev]
    exact hag
  rw [hF0,hF1] at e
  cases e
theorem k47 (L : Least (n + 1) F gs o) (hfnc : ∃ x x' : Fin (n + 1) → Bool,F x ≠ F x')
    (p0 : ℕ) (hmin : ∀ r < p0,∀ g,gs[r]? = some g → (g.op = Jm ∨ g.op = Jp) →
      ∀ i ∈ D,i ∉ (k99 gs (k63 (n + 1))).getD (n + 1 + r) ∅) :
    ∀ w,w < n + 1 + p0 → (∃ i ∈ D,i ∈ (k99 gs (k63 (n + 1))).getD w ∅) →
      ∃ y ∈ D,∃ c : Bool,(∀ u,vl gs u w = xor (u y) c) ∧
        (w = y ∨ ∃ pn,pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨Jo,[(y : ℕ)]⟩):= by
  intro w
  induction w using Vk with
  | _ w ih =>
    rintro hw ⟨i,hi,his⟩
    by_cases hwn : w < n + 1
    · rw [k53 gs w hwn,Je] at his
      subst his
      exact ⟨⟨w,hwn⟩,hi,false,fun u=> by rw [vl_input gs u w hwn]; simp,Vx rfl⟩
    · obtain ⟨r,rfl⟩ : ∃ r,w = n + 1 + r:= ⟨w - (n + 1),by omega⟩
      cases hg : gs[r]? with
      | none =>
        have hlen : gs.length ≤ r:= List.getElem?_eq_none_iff.1 hg
        rw [k51 gs _ (by omega)] at his
        simp at his
      | some g =>
        have hrl : r < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop,j,hj,hin⟩ | ⟨hop,_⟩
        · obtain ⟨a,ha,hia⟩:= (k52 gs L.hcl r g hg i).1 his
          rw [hin,Ym] at ha
          subst ha
          obtain ⟨y,hy,c,hv,hs⟩:= ih a (by omega) (by omega) ⟨i,hi,hia⟩
          rcases hs with e | ⟨pn,hpn,e,hgpn⟩
          · have hge : g = ⟨Jo,[(y : ℕ)]⟩:= by
              cases g
              simp only at hop hin
              rw [hop,hin,e]
            refine ⟨y,hy,!c,fun u=> ?_,Vy ⟨r,by omega,rfl,by rw [← hge]; exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin,hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl : pn < gs.length:= (List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have:= y.isLt; omega) (fun u=> ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin,e,
              vl_not gs L.hcl u pn _ hgpn (y : ℕ) rfl rfl,vl_input gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem k50 (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (p : ℕ) (g : Gate)
    (hg : gs[p]? = some g) (hop : g.op = Jm ∨ g.op = Jp) (l : ℕ)
    (hl : l ∈ g.inputs) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool)
    (hv : ∀ u,vl gs u l = xor (u y) c) : o ≠ n + 1 + p:= by
  intro e
  obtain ⟨x,x',hx⟩:= DH.nc y hy (xor (fixBit g) c)
  have hc : ∀ z : Fin (n + 1) → Bool,F (Ji z y (xor (fixBit g) c)) = fixBit g:= by
    intro z
    rw [← L.hev,e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc,hc])
theorem k55 (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (OR : k11 D gs) (p : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = Jm ∨ g.op = Jp) (j k : ℕ)
    (hin : g.inputs = [j,k]) (hj : j < n + 1 + p) (hk : k < n + 1 + p)
    (yj : Fin (n + 1)) (hyj : yj ∈ D) (cj : Bool) (hvj : ∀ u,vl gs u j = xor (u yj) cj)
    (hsj : j = yj ∨ ∃ pn,pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨Jo,[(yj : ℕ)]⟩)
    (yk : Fin (n + 1)) (hyk : yk ∈ D) (ck : Bool) (hvk : ∀ u,vl gs u k = xor (u yk) ck)
    (hsk : k = yk ∨ ∃ pn,pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨Jo,[(yk : ℕ)]⟩) :
    False:= by
  have hfnc:= k48 DH hyj
  have htl : p < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
  have hRj : Reads gs p j:= ⟨g,hg,by rw [hin]; simp⟩
  have hRk : Reads gs p k:= ⟨g,hg,by rw [hin]; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)),v ∈ D → Reads gs p w →
      (w = v ∨ ∃ pn,pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨Jo,[(v : ℕ)]⟩) →
      ∀ p' a,(a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p:= by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r,_,er,hg'⟩
    · have ha' : a = v:= by
        rcases ha with ha | ha
        · exact ha
        · rw [ha,e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v:= ⟨_,hg',by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have:= OR.1 v hv p' r hr hrv
        exact (hne (by rw [this,er])).elim
      · rw [ha,er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw
  have hvjk : yj ≠ yk:= by
    intro e
    have hjk : j ≠ k:= by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u=> by
        rw [vl_gate gs L.hcl u p g hg,hin]
        rcases hop with h | h <;> rw [h] <;> simp [Jn])
    rcases hsj with ej | ⟨r1,hr1,ej,hg1⟩ <;> rcases hsk with ek | ⟨r2,hr2,ek,hg2⟩
    · exact hjk (by rw [ej,ek,e])
    · have:= OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_,hg2,by rw [← e]; simp⟩
      omega
    · have:= OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_,hg1,by rw [e]; simp⟩
      omega
    · have:= OR.1 yj hyj r1 r2 ⟨_,hg1,by simp⟩ ⟨_,hg2,by rw [← e]; simp⟩
      exact hjk (by rw [ej,ek,this])
  have KC : ∀ u u' : Fin (n + 1) → Bool,(∀ i,i ≠ yj → i ≠ yk → u i = u' i) →
      vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u' := by
    intro u u' hagr hgv
    rw [← L.hev,← L.hev]
    refine agree_B gs L.hcl u u' (fun a=> a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k):= hBa
      rw [vl_input gs u a ha,vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Vx (congrArg Fin.val e))
      · intro e
        exact hBa' (Vy (Vx (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (yj : ℕ) ∨ n + 1 + p' = (yk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k):= hB'
      obtain ⟨a,ha,hBa⟩:= hr
      have hBa' : a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k:= hBa
      have hR : Reads gs p' a:= ⟨g',hp',ha⟩
      have hpt : p' = p:= by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Vx e) hR
            (fun e' => hB'' (Vy (Vy (Vx e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Vx e) hR
            (fun e' => hB'' (Vy (Vy (Vy e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Vy e) hR
            (fun e' => hB'' (Vy (Vy (Vx e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Vy e) hR
            (fun e' => hB'' (Vy (Vy (Vy e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (yj : ℕ) ∨ o = (yk : ℕ) ∨ o = j ∨ o = k:= hB
      rcases hB' with e | e | e | e
      · exact k49 DH hyj false (fun x=> by
          rw [← L.hev,e,vl_input gs x yj yj.isLt]; simp)
      · exact k49 DH hyk false (fun x=> by
          rw [← L.hev,e,vl_input gs x yk yk.isLt]; simp)
      · exact k49 DH hyj cj (fun x=> by rw [← L.hev,e,hvj])
      · exact k49 DH hyk ck (fun x=> by rw [← L.hev,e,hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool),∀ i,i ≠ yj → i ≠ yk →
      set2 x yj a yk b i = set2 x yj a' yk b' i:= by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2,set2_o x yj yk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj,xor b ck]:= by
    intro x a b
    rw [vl_gate gs L.hcl _ p g hg,hin]
    simp only [Ye,Yf]
    rw [hvj,hvk,set2_p x hvjk,set2_q x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj,!ck,fun x=> ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj,ck,fun x=> ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl
end
theorem k96 : k12:= by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0,hy0⟩:= hD
  have hfnc:= k48 DH hy0
  by_cases hex : ∃ p g,gs[p]? = some g ∧ (g.op = Jm ∨ g.op = Jp) ∧
      ∃ i ∈ D,i ∈ (k99 gs (k63 (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g,hg,hop,i,hi,his⟩:= Nat.find_spec hex
    set p:= Nat.find hex with hpdef
    have hmin : ∀ r < p,∀ g',gs[r]? = some g' → (g'.op = Jm ∨ g'.op = Jp) →
        ∀ i ∈ D,i ∉ (k99 gs (k63 (n + 1))).getD (n + 1 + r) ∅ :=
      fun r hr g' hg' hop' i hi his=> Nat.find_min hex hr ⟨g',hg',hop',i,hi,his⟩
    rcases L.hcl p g hg with ⟨hop2,_⟩ | ⟨_,j,k,hj,hk,hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a,ha,hia⟩:= (k52 gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof : ∀ (w : ℕ) (y : Fin (n + 1)),
        (w = y ∨ ∃ pn,pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨Jo,[(y : ℕ)]⟩) →
        IsLit (n + 1) gs y w:= by
      rintro w y (e | ⟨pn,_,e,hpn⟩)
      · exact Vx e
      · exact Vy ⟨pn,e,hpn⟩
    by_cases mj : ∃ i ∈ D,i ∈ (k99 gs (k63 (n + 1))).getD j ∅ <;>
      by_cases mk : ∃ i ∈ D,i ∈ (k99 gs (k63 (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj,hyj,cj,hvj,hsj⟩:= k47 L hfnc p hmin j hj mj
      obtain ⟨yk,hyk,ck,hvk,hsk⟩:= k47 L hfnc p hmin k hk mk
      exact k55 DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y,hy,c,hv,hs⟩:= k47 L hfnc p hmin j hj mj
      refine ⟨p,g,y,j,k,⟨hg,hop,Vx hin,hy,hlitof j y hs,
        fun y' hy' hm=> mk ⟨y',hy',hm⟩⟩,
        k50 DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
    · obtain ⟨y,hy,c,hv,hs⟩:= k47 L hfnc p hmin k hk mk
      refine ⟨p,g,y,k,j,⟨hg,hop,Vy hin,hy,hlitof k y hs,
        fun y' hy' hm=> mj ⟨y',hy',hm⟩⟩,
        k50 DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons,Yn,or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i,hi,hia⟩
      · exact mk ⟨i,hi,hia⟩
  · exfalso
    have hmin : ∀ r < gs.length,∀ g',gs[r]? = some g' →
        (g'.op = Jm ∨ g'.op = Jp) →
        ∀ i ∈ D,i ∉ (k99 gs (k63 (n + 1))).getD (n + 1 + r) ∅ :=
      fun r _ g' hg' hop' i hi his=> hex ⟨r,g',hg',hop',i,hi,his⟩
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨y,hy,c,hv,_⟩:= k47 L hfnc gs.length hmin o hol
        ⟨y0,hy0,k46 DH L hy0⟩
      exact k49 DH hy c (fun u=> by rw [← L.hev,hv])
    · obtain ⟨x,x',hxx⟩:= hfnc
      apply hxx
      rw [← L.hev,← L.hev,k106 gs x o (by omega),k106 gs x' o (by omega)]
end Maj.EdgeFn
namespace Maj
open Maj.Helpers
open Maj.Helpers.Readers
open Maj.EdgeFn
theorem k97 : StmtML :=
  stmtML stmtAnd (stmtExt stmtLift k98 k96 stmtWin (stmtTwo stmtExch stmtWin))
end Maj
open Maj.Helpers.Readers Maj.EdgeFn
abbrev BFn (n : ℕ):= (Fin n → Bool) → Bool
def baseF : BFn 7:= fun x =>
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 3) || (x 1 && x 5) ||
  (x 2 && x 4) || (x 2 && x 6) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)
def baseLift : BFn 10:= fun x =>
  (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 8) ||
  (x 4 && x 7) || (x 4 && x 9) || (x 5 && x 8) || (x 6 && x 9) ||
  (x 7 && x 9) || (x 8 && x 9)
def graphF (x : Fin 10 → Bool) : Bool :=
  baseLift x || (x 6 && (x 0 || x 1)) || (x 0 && x 1)
def specialInputs : Finset (Fin 10):= {0,1}
lemma baseLift_zero (x : Fin 10 → Bool) : baseLift (zeroOn specialInputs x) = baseLift x:= by
  simp [baseLift,zeroOn,specialInputs]
lemma baseLift_update0 (x : Fin 10 → Bool) (b : Bool) : baseLift (Ji x 0 b) = baseLift x:= by
  simp [baseLift,Jj]
lemma baseLift_update1 (x : Fin 10 → Bool) (b : Bool) : baseLift (Ji x 1 b) = baseLift x:= by
  simp [baseLift,Jj]
lemma deep_graph : DeepHyp graphF specialInputs:= by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy b
    simp [specialInputs] at hy
    rcases hy with rfl | rfl <;> cases b
    all_goals refine ⟨fun _=> false,fun i=> decide (i = 2 ∨ i = 5),?_⟩
    all_goals simp [graphF,baseLift,Jj]
  · intro y hy z hz hne
    simp [specialInputs] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rintro ⟨a,b,h⟩
      have h0:= h (fun _=> false)
      have h1:= h (fun i=> decide (i = 6))
      cases a <;> cases b <;> simp [graphF,baseLift,set2,Jj] at h0 h1
    · rintro ⟨a,b,h⟩
      have h0:= h (fun _=> false)
      have h1:= h (fun i=> decide (i = 6))
      cases a <;> cases b <;> simp [graphF,baseLift,set2,Jj] at h0 h1
    · exact (hne rfl).elim
  · intro y hy x hx
    have hg : baseLift x = false:= by
      have hz : baseLift (zeroOn specialInputs x) = false:= by
        simpa [graphF,zeroOn,specialInputs] using hx
      exact (baseLift_zero x).symm.trans hz
    simp [specialInputs] at hy
    rcases hy with rfl | rfl
    · let x' := Ji (Ji x 0 false) 1 (!x 6)
      refine ⟨x',?_,?_,?_,?_⟩
      · intro i hi
        simp [specialInputs] at hi
        simp [x',Jl hi.1,Jl hi.2]
      · simp [x']
      · simp [graphF,baseLift_update0,baseLift_update1,x',hg]
      · cases h6 : x 6 <;> simp [graphF,baseLift_update0,baseLift_update1,x',hg,h6]
    · let x' := Ji (Ji x 1 false) 0 (!x 6)
      refine ⟨x',?_,?_,?_,?_⟩
      · intro i hi
        simp [specialInputs] at hi
        simp [x',Jl hi.1,Jl hi.2]
      · simp [x']
      · simp [graphF,baseLift_update0,baseLift_update1,x',hg]
      · cases h6 : x 6 <;> simp [graphF,baseLift_update0,baseLift_update1,x',hg,h6]
  · intro x hx
    have hg : baseLift x = true:= by
      have hz : baseLift (zeroOn specialInputs x) = true:= by
        simpa [graphF,zeroOn,specialInputs] using hx
      exact (baseLift_zero x).symm.trans hz
    simp [graphF,hg]
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem false_branch (y : Fin 10) (hy : y = 0 ∨ y = 1) (s : ℕ)
    (h : H 10 (fun x=> graphF (Ji x y false)) s) :
    ∃ s',s' + 3 ≤ s ∧ H 7 baseF s' := by
  let z : Fin 10:= if y = 0 then 1 else 0
  let f : BFn 10:= fun x=> graphF (Ji x y false)
  have hd : ∃ x : Fin 10 → Bool,f (Ji x z (!x z)) ≠ f x:= by
    rcases hy with rfl | rfl <;> exact ⟨fun i=> decide (i = 6),by decide⟩
  have hn : ∀ b : Bool,∃ x x' : Fin 10 → Bool,
      f (Ji x z b) ≠ f (Ji x' z b):= by
    intro b
    rcases hy with rfl | rfl <;> cases b <;>
      exact ⟨fun _=> false,fun i=> decide (i = 2 ∨ i = 5),by decide⟩
  obtain ⟨b,s1,hs1,hc1⟩:= Residual.q141 9 f z s hd hn h
  let f1 : BFn 10:= fun x=> f (Ji x z b)
  have hd1 : ∃ x : Fin 10 → Bool,f1 (Ji x 6 (!x 6)) ≠ f1 x:= by
    rcases hy with rfl | rfl <;> cases b <;> exact ⟨fun i=> decide (i = 9),by decide⟩
  have hn1 : ∃ x x' : Fin 10 → Bool,
      f1 (Ji x 6 false) ≠ f1 (Ji x' 6 false):= by
    rcases hy with rfl | rfl <;> cases b <;>
      exact ⟨fun _=> false,fun i=> decide (i = 2 ∨ i = 5),by decide⟩
  obtain ⟨s2,hs2,hc2⟩:= Residual.q70 9 f1 6 false s1 hd1 hn1 hc1
  let pi : Fin 10 → Fin 7:= ![0,0,0,1,2,3,0,4,5,6]
  have hrel:= Residual.yn pi (fun x=> f1 (Ji x 6 false)) s2 hc2
  have heq : (fun x : Fin 7 → Bool=> f1 (Ji (x ∘ pi) 6 false)) = baseF:= by
    rcases hy with rfl | rfl <;> cases b <;> funext x <;> revert x <;> decide +kernel
  rw [heq] at hrel
  exact ⟨s2,by omega,hrel⟩
def trueF (z : Fin 10) (x : Fin 10 → Bool) : Bool:= baseLift x || x 6 || x z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem true_branch_aux (z : Fin 10) (hz : z = 0 ∨ z = 1) (s : ℕ)
    (h : H 10 (trueF z) s) : ∃ s',s' + 2 ≤ s ∧ H 7 baseF s' := by
  have hd1 : ∃ x : Fin 10 → Bool,trueF z (Ji x 6 (!x 6)) ≠ trueF z x:= by
    rcases hz with rfl | rfl <;> exact ⟨fun _=> false,by decide⟩
  have hn1 : ∃ x x' : Fin 10 → Bool,
      trueF z (Ji x 6 false) ≠ trueF z (Ji x' 6 false):= by
    rcases hz with rfl | rfl
    · exact ⟨fun _=> false,fun i=> decide (i = 0),by decide⟩
    · exact ⟨fun _=> false,fun i=> decide (i = 1),by decide⟩
  obtain ⟨s1,hs1,hc1⟩:= Residual.q70 9 (trueF z) 6 false s hd1 hn1 h
  let f1 : BFn 10:= fun x=> trueF z (Ji x 6 false)
  have hd2 : ∃ x : Fin 10 → Bool,f1 (Ji x z (!x z)) ≠ f1 x:= by
    rcases hz with rfl | rfl <;> exact ⟨fun _=> false,by decide⟩
  have hn2 : ∃ x x' : Fin 10 → Bool,
      f1 (Ji x z false) ≠ f1 (Ji x' z false):= by
    rcases hz with rfl | rfl <;>
      exact ⟨fun _=> false,fun i=> decide (i = 2 ∨ i = 5),by decide⟩
  obtain ⟨s2,hs2,hc2⟩:= Residual.q70 9 f1 z false s1 hd2 hn2 hc1
  let pi : Fin 10 → Fin 7:= ![0,0,0,1,2,3,0,4,5,6]
  have hrel:= Residual.yn pi (fun x=> f1 (Ji x z false)) s2 hc2
  have heq : (fun x : Fin 7 → Bool=> f1 (Ji (x ∘ pi) z false)) = baseF:= by
    rcases hz with rfl | rfl <;> funext x <;> revert x <;> decide +kernel
  rw [heq] at hrel
  exact ⟨s2,by omega,hrel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem true_branch (y : Fin 10) (hy : y = 0 ∨ y = 1) (s : ℕ)
    (h : H 10 (fun x=> graphF (Ji x y true)) s) :
    ∃ s',s' + 2 ≤ s ∧ H 7 baseF s' := by
  rcases hy with rfl | rfl
  · have heq : (fun x : Fin 10 → Bool=> graphF (Ji x 0 true)) = trueF 1:= by
      funext x
      revert x
      decide +kernel
    rw [heq] at h
    exact true_branch_aux 1 (Vy rfl) s h
  · have heq : (fun x : Fin 10 → Bool=> graphF (Ji x 1 true)) = trueF 0:= by
      funext x
      revert x
      decide +kernel
    rw [heq] at h
    exact true_branch_aux 0 (Vx rfl) s h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem baseLower (s : ℕ) (h : H 7 baseF s) : 12 ≤ s:= by
  let pi : Fin 7 → Fin 7:= ![4,2,6,1,5,0,3]
  have hrel:= Residual.yn pi baseF s h
  have heq : (fun x : Fin 7 → Bool=> baseF (x ∘ pi)) =
      (fun x : Fin 7 → Bool=> (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) ||
        (x 1 && x 2) || (x 1 && x 4) || (x 3 && x 5) || (x 3 && x 6) ||
        (x 4 && x 5) || (x 5 && x 6)):= by
    funext x
    revert x
    decide +kernel
  rw [heq] at hrel
  exact Residual.lower s hrel
theorem graphLower (t : ℕ) (h : H 10 graphF t) : 18 ≤ t:= by
  obtain ⟨y,hy,hycase⟩:= Maj.k97 9 graphF specialInputs t deep_graph (by simp [specialInputs]) h
  have hy' : y = 0 ∨ y = 1:= by simpa [specialInputs] using hy
  rcases hycase with ⟨s,hs,hfalse⟩ | ⟨s,hs,htrue⟩
  · obtain ⟨r,hr,hb⟩:= false_branch y hy' s hfalse
    have:= baseLower r hb
    omega
  · obtain ⟨r,hr,hb⟩:= true_branch y hy' s htrue
    have:= baseLower r hb
    omega
end PEqualNP.Outside.L_meta_136618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_136618 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 8) || (x 4 && x 7) || (x 4 && x 9) || (x 5 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 18 ≤ t := by
  intro t h
  have heq : (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 8) || (x 4 && x 7) || (x 4 && x 9) || (x 5 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) = PEqualNP.Outside.L_meta_136618.graphF := by
    funext x
    revert x
    decide +kernel
  rw [heq] at h
  exact PEqualNP.Outside.L_meta_136618.graphLower t h
