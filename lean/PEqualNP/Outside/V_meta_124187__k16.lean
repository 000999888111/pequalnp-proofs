import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124187__k16_aux
open Nat (beq land lor xor ble shiftLeft shiftRight add mul two_pow_pos mod_lt mul_add_div zero_lt_succ)
open Finset (min'_le card_insert_of_notMem insert_eq_of_mem card_insert_le mem_coe insert_comm coe_insert)
open List (Perm filter_sublist mem_flatMap mem_iff_getElem mem_filter mem_append range getElem_of_mem nodup_cons)
open Bool (rec)
open Prod (fst)
abbrev O:=Bool
abbrev J:=List
abbrev I:=Finset
abbrev lI{a b:Prop}:=@Or.inl a b
abbrev lR{a b:Prop}:=@Or.inr a b
abbrev bN{P:Prop}{a b:Bool}(h:a=b):=@Bool.noConfusion P a b h
lemma mM{α β:Type}{f:α->β}{a:α}{l:List α}(h:a∈l):f a∈l.map f:=List.mem_map_of_mem h
lemma mC{α:Type}{a:α}(b:α){l:List α}(h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma mL{α:Type}{a:α}{l₁:List α}(l₂:List α)(h:a∈l₁):a∈l₁++l₂:=List.mem_append_left l₂ h
lemma mR{α:Type}{a:α}(l₁:List α){l₂:List α}(h:a∈l₂):a∈l₁++l₂:=List.mem_append_right l₁ h
lemma gM{α:Type}{l:List α}{i:Nat}(h:i<l.length):l[i]∈l:=List.getElem_mem h
lemma tE{x y:Nat}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma qE{x y:Nat}(h:Nat.beq x y=true):x=y:=Nat.eq_of_beq_eq_true h
lemma bT{x y:Nat}(h:x≤y):Nat.ble x y=true:=Nat.ble_eq_true_of_le h
lemma bL{x y:Nat}(h:Nat.ble x y=true):x≤y:=Nat.le_of_ble_eq_true h
lemma dT{p:Prop}[Decidable p](h:p):decide p=true:=decide_eq_true h
lemma mC1{α:Type}{a b:α}{l:List α}(h:a∈b::l):a=b\/a∈l:=List.mem_cons.1 h
lemma mA1{α:Type}{a:α}{l₁ l₂:List α}(h:a∈l₁++l₂):a∈l₁\/a∈l₂:=List.mem_append.1 h
lemma mP1{α β:Type}{f:α->β}{b:β}{l:List α}(h:b∈l.map f):∃a∈l,f a=b:=List.mem_map.1 h
lemma fI1{α:Type}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈insert b s):a=b\/a∈s:=Finset.mem_insert.1 h
lemma lTL{a b c:Nat}(h1:a<b)(h2:b≤c):a<c:=lt_of_lt_of_le h1 h2
lemma lLT{a b c:Nat}(h1:a≤b)(h2:b<c):a<c:=lt_of_le_of_lt h1 h2
lemma lTr{a b c:Nat}(h1:a≤b)(h2:b≤c):a≤c:=le_trans h1 h2
lemma pAC{α:Type}{l₁ l₂:List α}:(l₁++l₂).Perm (l₂++l₁):=List.perm_append_comm
lemma nNG{a b:Nat}(h:¬a>b):a≤b:=Nat.le_of_not_gt h
lemma nPL{n i j:Nat}(h:0<n)(hij:i≤j):n^i≤n^j:=Nat.pow_le_pow_right h hij
lemma iL{p:Prop}[Decidable p]{α:Type}{a b:α}(h:p):(if p then a else b)=a:=if_pos h
lemma iR{p:Prop}[Decidable p]{α:Type}{a b:α}(h:¬p):(if p then a else b)=b:=if_neg h
lemma fIo{α:Type}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma nLT{x i:Nat}(h:x<2^i):x.testBit i=false:=Nat.testBit_lt_two_pow h
lemma nML{a b:Nat}(h:a<b):a %b=a:=Nat.mod_eq_of_lt h
lemma nDL{a b:Nat}(h:a<b):a/b=0:=Nat.div_eq_of_lt h
lemma nDM(m k:Nat):k*(m/k)+m %k=m:=Nat.div_add_mod m k
lemma pMd{α:Type}{a:α}{l₁ l₂:List α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
abbrev AA:=@Nat.testBit_and
abbrev AB:=@Nat.testBit_or
abbrev AC:=@Nat.testBit_xor
abbrev AD:=@Nat.zero_testBit
abbrev AE:=@Bool.and_eq_true
abbrev AF:=@Bool.or_eq_true
abbrev AG:=@Bool.cond_false
abbrev AH:=@Bool.cond_true
abbrev AJ:=@Bool.false_eq_true
abbrev AK:=@Bool.false_or
abbrev AL:=@Bool.or_true
abbrev AM:=@Bool.and_false
abbrev AN:=@Bool.true_and
abbrev AP:=@Bool.false_and
abbrev AQ:=@Nat.and_assoc
abbrev AR:=@Nat.and_self
abbrev AS:=@Nat.beq_refl
abbrev AT:=@Nat.beq_eq
abbrev AU:=@Nat.sub_zero
abbrev AV:=@Nat.testBit_shiftRight
abbrev AW:=@Nat.or_assoc
abbrev AX:=@Nat.testBit_eq_decide_div_mod_eq
abbrev AY:=@Nat.shiftRight_eq_div_pow
abbrev AZ:=@Nat.and_one_is_mod
abbrev BA:=@Nat.add_zero
abbrev BB:=@Nat.zero_add
abbrev BC:=@Nat.mul_one
abbrev BD:=@Nat.one_mul
abbrev BE:=@Nat.pow_succ
abbrev BF:=@Nat.add_comm
abbrev BG:=@Nat.mul_add_mod
abbrev BH:=@Nat.div_add_mod
abbrev BJ:=@List.mem_append
abbrev BK:=@List.mem_cons
abbrev BL:=@List.mem_map
abbrev BM:=@List.map_cons
abbrev BN:=@List.map_nil
abbrev BP:=@List.map_reverse
abbrev BQ:=@List.mem_reverse
abbrev BR:=@List.append_nil
abbrev BS:=@List.append_assoc
abbrev BT:=@List.nodup_append
abbrev BU:=@List.nodup_cons
abbrev BV:=@List.nodup_reverse
abbrev BW:=@List.mem_singleton
abbrev BX:=@List.singleton_append
abbrev BY:=@List.length_map
abbrev BZ:=@List.map_map
abbrev CA:=@List.nil_append
abbrev CB:=@List.cons_append
abbrev CC:=@List.length_cons
abbrev CD:=@List.mem_filter
abbrev CE:=@List.filter_cons
abbrev CF:=@List.map_append
abbrev CG:=@List.getD_eq_getElem?_getD
abbrev CH:=@List.getElem?_map
abbrev CJ:=@Finset.mem_insert
abbrev CK:=@Finset.mem_erase
abbrev CL:=@decide_eq_true_eq
abbrev CM:=@false_or
abbrev CN:=@Nat.shiftLeft_eq
abbrev CP:=@Bool.and_true
abbrev CQ:=@Bool.or_eq_false_iff
abbrev CR:=@Bool.and_eq_false_iff
abbrev CS:=@Bool.not_true
abbrev CT:=@Bool.not_false
abbrev CU:=@List.flatMap_nil
abbrev CV:=@List.flatMap_cons
abbrev CW:=@List.mem_toFinset
abbrev CX:=@List.getElem_cons_zero
abbrev CY:=@Finset.filter_insert
abbrev CZ:=@Set.mem_insert_iff
def NR:ℕ:=6
def NC:ℕ:=6
def NCELLS:ℕ:=36
def FULL:ℕ:=0xfffffffff
def T:ℕ:=4441784148
def rawInputs:J (ℕ×ℕ):=
 [(1,0x3f),(2,0xfc0),(3,0x3f000),(4,0xfc0000),(5,0x3f000000),(6,0xfc0000000),(7,0x41041041),(8,0x82082082),(9,0x104104104),(10,0x208208208),(11,0x410410410),(12,0x820820820)]
def rawP:J ℕ:=rawInputs.map Prod.snd
def rankP:J ℕ:=[0x3f,0xfc0,0x3f000,0xfc0000,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
def MAXR:ℕ:=12
def FF:ℕ:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
section CoreTheory
variable {R:ℕ->ℕ}
def op(d:O)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma r9(d:O)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,Nat.and_comm,Nat.or_comm]
lemma W1(d:O)(a b i:ℕ):(op d a b).testBit i =
  bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp[op]
lemma ej(d:O)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al(R:ℕ->ℕ)(_:O)(a b:ℕ):Prop:=R a=0\/R b=0
lemma Al.symm{d:O}{a b:ℕ}(h:Al R d a b):Al R d b a:=Or.symm h
def Z0:ℕ->ℕ:=λ_=>0
lemma U5(d:O)(a b:ℕ):Al Z0 d a b:=lI rfl
def j8(ra rb:ℕ)(d:O):ℕ:=
 bif ble ra rb then ra*32+rb*2+(bif d then 1 else 0)
 else rb*32+ra*2+(bif d then 1 else 0)
lemma L5(ra rb:ℕ)(d:O):j8 ra rb d=j8 rb ra d:=by
 unfold j8;cases h1:ble ra rb<;>cases h2:ble rb ra
 · have:rb<ra:=by by_contra hc;rw[bT (by omega)] at h1;simp at h1
   have:ra<rb:=(by by_contra hc;rw[bT (by omega)] at h2;simp at h2)
   omega
 {simp};{simp}
 · have:ra=rb:=le_antisymm (bL h1) (bL h2)
   subst this;simp
lemma bj{ra rb ra' rb':ℕ}{d d':O}(q:ra≤15)(hb:rb≤15)(m:ra'≤15)(j:rb'≤15)(h:j8 ra rb d=j8 ra' rb' d') :
    d=d'/\((ra=ra'/\rb=rb')\/(ra=rb'/\rb=ra')):=by
  unfold j8 at h
  cases d<;>cases d'<;>cases h1:ble ra rb<;>cases h2:ble ra' rb' <;>
    simp only[h1,h2,AH,AG] at h
  all_goals first
    | (have e:=bL h1;have c:=bL h2;refine ⟨rfl,lI ⟨by omega,by omega⟩⟩)
    | (have e:rb<ra:=by by_contra hc;rw[bT (by omega)] at h1;simp at h1
       have c:=bL h2;refine ⟨rfl,lR ⟨by omega,by omega⟩⟩)
    | (have e:=bL h1
       have c:rb'<ra':=(by by_contra hc;rw[bT (by omega)] at h2;simp at h2)
       refine ⟨rfl,lR ⟨by omega,by omega⟩⟩)
    | (have e:rb<ra:=by by_contra hc;rw[bT (by omega)] at h1;simp at h1
       have c:rb'<ra':=(by by_contra hc;rw[bT (by omega)] at h2;simp at h2)
       refine ⟨rfl,lI ⟨by omega,by omega⟩⟩)
    | omega
inductive x9 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:tg∈S->x9 R m tg q S
 | bi {q:ℕ} {S:Set ℕ} {d:O} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
  x9 R m tg q (insert (op d a b) S)->x9 R m tg (q+1) S
lemma x9.mono{m tg q:ℕ}{S:Set ℕ}(h:x9 R m tg q S) :
  ∀{q':ℕ} {e:Set ℕ},q≤q'->S ⊆ e->x9 R m tg q' e:=by
 induction h with
 | done h=>intro q' e _ c;exact .done (c h)
 | bi h1 h2 ha _ ih=>intro q' e j c;obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩;exact .bi (c h1) (c h2) ha (ih (by omega) (Set.insert_subset_insert c))
lemma x9.rel {R':ℕ->ℕ} {m tg q:ℕ} {S:Set ℕ} (h:x9 R m tg q S)
  (e:∀d a b,Al R d a b->Al R' d a b):x9 R' m tg q S:=by
 induction h with
 | done h=>exact .done h
 | bi h1 h2 c _ ih=>exact .bi h1 h2 (e _ _ _ c) ih
inductive k6 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->I ℕ->Prop
 | stop:k6 R m tg 0 {tg}
 | bi {k:ℕ} {d:O} {a b:ℕ} {U:I ℕ}:a≠b->Al R d a b ->
  k6 R m tg k (insert (op d a b) U)->k6 R m tg (k+1) (insert a (insert b U))
inductive B7 (R : ℕ->ℕ) (lb m tg : ℕ) : ℕ->I ℕ->Prop
 | stop:B7 R lb m tg 0 {tg}
 | bi {k:ℕ} {d:O} {a b:ℕ} {U:I ℕ}:a≠b ->
  (R a=0\/R b=0\/lb≤j8 (R a) (R b) d) ->
  B7 R lb m tg k (insert (op d a b) U)->B7 R lb m tg (k+1) (insert a (insert b U))
lemma B7.rel {R:ℕ->ℕ} {lb lb' m tg k:ℕ} {S:I ℕ}
  (h:B7 R lb m tg k S) (c:lb'≤lb):B7 R lb' m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hal.imp id (Or.imp id λe=>lTr c e)) ih
lemma B7.toZ0 {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:B7 R lb m tg k S):k6 Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ _ ih=>exact .bi hab (U5 _ _ _) ih
lemma B7.ofR {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:k6 R m tg k S):B7 R lb m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hal.imp id lI) ih
lemma k6.toZ0 {R:ℕ->ℕ} {m tg k:ℕ} {S:I ℕ}
  (h:k6 R m tg k S):k6 Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ _ ih=>exact .bi hab (U5 _ _ _) ih
lemma k6.sol{m tg k:ℕ}{S:I ℕ}(h:k6 R m tg k S):x9 Z0 m tg k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @bi k d a b U _ _ _ ih=>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (U5 _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx ⊢;tauto
lemma x9.live{m tg q:ℕ}{S:Set ℕ}(h:x9 R m tg q S) :
  ∃k≤q,∃S0:I ℕ,(S0:Set ℕ) ⊆ S/\k6 R m tg k S0:=by
 induction h with
 | @done q S h=>exact ⟨0,by omega,{tg},by simpa using h,.stop⟩
 | @bi q S d a b z hb hal _ ih=>obtain ⟨k,hk,t,r,v⟩:=ih;by_cases w:op d a b∈t;{by_cases j:a=b;{subst j;rw[ej] at r;exact ⟨k,by omega,t,λx c=>(r c).elim (λe=>e▸z) id,v⟩};refine ⟨k+1,by omega,insert a (insert b (t.erase (op d a b))),?_,.bi j hal (by rwa[Finset.insert_erase w])⟩;intro x c;simp at c;rcases c with rfl|rfl|⟨h1,h2⟩;{exact z};{exact hb};{exact (r h1).resolve_left h2}};{exact ⟨k,by omega,t,λx c=>(r c).resolve_left (λe=>w (e▸c)),v⟩}
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma R7{m:ℕ}{S c:Set ℕ}(h:S ⊆ c):C m S ⊆ C m c:=Set.union_subset_union_left _ h
lemma u6(m:ℕ)(S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Bi(R:ℕ->ℕ)(d:O)(a b:ℕ)(S c:I ℕ):Prop:=a≠b/\∃U,S=insert a (insert b U)/\c=insert (op d a b) U/\Al R d a b
lemma Bi.live{m tg a b k:ℕ}{d:O}{S j:I ℕ}(h:Bi R d a b S j)(q:k6 R m tg k j) :
 k6 R m tg (k+1) S:=(by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact .bi e c q)
lemma Bi.symm{a b:ℕ}{d:O}{S j:I ℕ}(h:Bi R d a b S j):Bi R d b a S j:=by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact ⟨e.symm,U,insert_comm _ _ _,by rw[r9],c.symm⟩
lemma Bi.sub{a b:ℕ}{d:O}{S c:I ℕ}(h:Bi R d a b S c) :
  a∈S/\b∈S/\c ⊆ insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h;refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def H7(R:ℕ->ℕ)(m tg k:ℕ)(S:I ℕ):Prop:=k6 R m tg k S/\∀q<k,¬x9 Z0 m tg q (C m S)
lemma Bi.sol {m tg a b q:ℕ} {d:O} {S e:I ℕ} (h:Bi R d a b S e)
   (j:x9 Z0 m tg q (C m e)):x9 Z0 m tg (q+1) (C m S):=by
 obtain ⟨r,hb,c⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (u6 _ _ (by simpa using r)) (u6 _ _ (by simpa using hb)) (U5 _ _ _) (j.mono le_rfl ?_);intro x hx;rcases hx with hx|hx
 · have:=c hx;simp at this
   rcases this with rfl|h';{exact lI rfl};{exact lR (lI h')}
 {exact lR (lR hx)}
lemma Bi.min{m tg a b k:ℕ}{d:O}{S c:I ℕ}(h:Bi R d a b S c)(r:k6 R m tg k c)(j:∀q<k+1,¬x9 Z0 m tg q (C m S)):H7 R m tg k c:=⟨r,λq t e=>j (q+1) (by omega) (h.sol e)⟩
lemma Bi.fresh {m tg a b k:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c)
  (r:k6 R m tg k c) (j:∀q<k+1,¬x9 Z0 m tg q (C m S)):op d a b∉C m S:=by
 intro t;apply j k (by omega);refine r.sol.mono le_rfl λx e=>?_
 have:=h.sub.2.2 e;simp at this
 rcases this with rfl|h';{exact t};{exact lI h'}
lemma H7.size{m tg:ℕ}:∀{k:ℕ} {S:I ℕ},H7 R m tg k S->S.card≤k+1:=by
 intro k S ⟨c,t⟩
 induction c with
 | stop=>simp
 | @bi k d a b U q j c e=>have r:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨q,U,rfl,rfl,j⟩;have e:=e (r.min c t).2;have v:op d a b∉U:=λh=>r.fresh c t (u6 _ _ (by simp[h]));have h1:=card_insert_le a (insert b U);have h2:=card_insert_le b U;rw[card_insert_of_notMem v] at e;omega
inductive X7 (m tg : ℕ) (R : ℕ->ℕ) : ℕ->ℕ->I ℕ->Prop
 | stop {ls k:ℕ} {S:I ℕ}:S.card≤1->k6 Z0 m tg k S->X7 m tg R ls k S
 | bi {ls k:ℕ} {d:O} {a b:ℕ} {S S1:I ℕ} :
  Bi R d a b S S1->(ls=0\/a=ls\/b=ls\/ls<op d a b) ->
  X7 m tg R (op d a b) k S1->X7 m tg R ls (k+1) S
lemma X7.live {m tg:ℕ} {R:ℕ->ℕ} {ls k:ℕ} {S:I ℕ}
  (e:X7 m tg R ls k S):k6 Z0 m tg k S:=by
 induction e with
 | stop _ hl=>exact hl
 | bi hb _ _ ih=>obtain ⟨c,U,rfl,rfl,_⟩:=hb;exact .bi c (U5 _ _ _) ih
lemma dd{R:ℕ->ℕ}{m tg k:ℕ}{j d2:O}{a b c e:ℕ}{S S1 S2:I ℕ}(bs:Bi R j a b S S1)(bh:Bi R d2 c e S1 S2)(hl:k6 R m tg k S2)(hm:∀q<k+2,¬x9 Z0 m tg q (C m S))(hc:c≠op j a b)(he:e≠op j a b) :
  ∃S1',Bi R d2 c e S S1'/\Bi R j a b S1' S2:=by
 obtain ⟨b0,U1,rfl,rfl,w⟩:=bs;obtain ⟨ax,U2,e1,rfl,v⟩:=bh
 have a2:op j a b∉insert a (insert b U1):=λh=>
  (Bi.fresh (⟨b0,U1,rfl,rfl,w⟩:Bi R j a b _ _) (Bi.live ⟨ax,U2,e1,rfl,v⟩ hl) hm) (u6 _ _ (by simpa using h))
 have a0:op j a b∉U1:=λh=>a2 (by simp[h]);have r:op j a b∈insert c (insert e U2):=(by rw[<- e1];simp);have z:op j a b∈U2:=(by simp only[CJ] at r;rcases r with h|h|h;{exact absurd h.symm hc};{exact absurd h.symm he};{exact h});set U:=U2.erase (op j a b) with hU;have b1:U2=insert (op j a b) U:=(Finset.insert_erase z).symm;have a1:op j a b∉U:=Finset.notMem_erase _ _
 have t:U1=insert c (insert e U):=by
  have h1:(insert (op j a b) U1).erase (op j a b)=(insert c (insert e U2)).erase (op j a b):=congrArg (·.erase (op j a b)) e1
  rw[Finset.erase_insert a0,b1] at h1;rw[h1];ext x;simp only[CK,CJ];constructor;{rintro ⟨b2,rfl|rfl|rfl|hx⟩;{exact lI rfl};{exact lR (lI rfl)};{exact absurd rfl b2};{exact lR (lR hx)}};{rintro (rfl|rfl|hx);{exact ⟨hc,lI rfl⟩};{exact ⟨he,lR (lI rfl)⟩};{exact ⟨λh=>a1 (h▸hx),lR (lR (lR hx))⟩}}
 refine ⟨insert (op d2 c e) (insert a (insert b U)),⟨ax,insert a (insert b U),?_,rfl,v⟩,⟨b0,insert (op d2 c e) U,?_,?_,w⟩⟩;{rw[t];ext x;simp only[CJ];tauto};{ext x;simp only[CJ];tauto};{rw[b1];ext x;simp only[CJ];tauto}
def ed(R:ℕ->ℕ)(m tg ls k:ℕ)(S:I ℕ):Prop:=∀k0 d a b S1,k=k0+1->Bi R d a b S S1->k6 R m tg k0 S1->(ls=0\/a=ls\/b=ls\/ls<op d a b)
lemma gm(R:ℕ->ℕ)(m tg k:ℕ)(S:I ℕ):ed R m tg 0 k S:=λ_ _ _ _ _ _ _ _=>lI rfl
lemma Z7{m tg:ℕ} : ∀(k:ℕ) (R:ℕ->ℕ) (ls:ℕ) (S:I ℕ),
  H7 R m tg k S->ed R m tg ls k S->X7 m tg R ls k S:=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  intro R ls S hm ax;by_cases r:2≤S.card
  · classical
    have a2:∃o,∃q d a b v,k=q+1/\Bi R d a b S v/\k6 R m tg q v/\op d a b=o:=by
     cases c2:hm.1 with
     | stop=>simp at r
     | @bi q d a b U bs bh j=>exact ⟨op d a b,q,d,a,b,insert (op d a b) U,rfl,⟨bs,U,rfl,rfl,bh⟩,j,rfl⟩
    obtain ⟨q,d,a,b,v,rfl,hb,j,b0⟩:=Nat.find_spec a2;have w:=ax q d a b v rfl hb j;have x:ed R m tg (op d a b) q v:=(by intro k1 d2 c e S2 b1 t h;by_cases hc:c=op d a b;{exact lR (lI hc)};{by_cases he:e=op d a b;{exact lR (lR (lI he))};{subst b1;obtain ⟨S1',a0,a1⟩:=dd hb t h hm.2 hc he;have c1:op d a b≤op d2 c e:=(by rw[b0];exact Nat.find_min' a2 ⟨k1+1,d2,c,e,S1',rfl,a0,a1.live h,rfl⟩);have c0:op d2 c e≠op d a b:=(by intro b2;have z:op d a b∈v:=(by obtain ⟨_,U,_,rfl,_⟩:=hb;simp);exact t.fresh h (hb.min (t.live h) hm.2).2 (b2▸u6 _ _ z));exact lR (lR (lR (by omega)))}});exact .bi hb w (ih q (by omega) R (op d a b) v (hb.min j hm.2) x)
  {exact .stop (by omega) hm.1.toZ0}
lemma dg{R:ℕ->ℕ}(fx:∀x,R x≤15)(j:∀x y,R x≠0->R x=R y->x=y){m tg lb k:ℕ}{S:I ℕ}(hl:B7 R lb m tg k S)(hm:∀q<k,¬x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) : k6 R m tg k S\/∃k0 d a b S1,k=k0+1/\R a≠0/\R b≠0/\lb≤j8 (R a) (R b) d/\Bi Z0 d a b S S1 /\
    B7 R (j8 (R a) (R b) d+1) m tg k0 S1:=by
 induction hl with
 | stop=>exact lI .stop
 | @bi k d0 a b U a0 a2 hl ih=>
  set Q:Set ℕ:={x|R x≠0} with hQ;have bh:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl λx hx=>?_;simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;{exact hg};{exact lI (lR (by simp[hx]))});have c2:op d0 a b∉U:=λh=>bh (lI (lR (by simp[h])));have bs:R (op d0 a b)=0:=(by by_contra h;exact bh (lI (lI h)));have ax:∀q<k,¬x9 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (U5 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;{exact lI rfl};{exact lR (lI (lR (by simp[hx])))}};{exact lR (lR hx)});rcases ih ax with h|⟨k0,d,x,y,S1,rfl,hx,hy,w,⟨b2,V,e1,rfl,_⟩,v⟩
  · by_cases r:R a≠0/\R b≠0
    · have t:lb≤j8 (R a) (R b) d0:=by
        rcases a2 with h'|h'|h';{exact absurd h' r.1};{exact absurd h' r.2};{exact h'}
      refine lR ⟨k,d0,a,b,_,rfl,r.1,r.2,t,⟨a0,U,rfl,rfl,U5 _ _ _⟩,B7.ofR h⟩
    · have b0:Al R d0 a b:=by
        by_contra hc;simp only[Al,not_or] at hc;exact r hc
      exact lI (.bi a0 b0 h)
  · have swap_xy:∀ (c:R a=0\/R b=0\/j8 (R x) (R y) d+1≤j8 (R a) (R b) d0),
        ∃ k1 d1 a1 b1 S1',k0+1+1=k1+1/\R a1≠0/\R b1≠0/\lb≤j8 (R a1) (R b1) d1/\Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' /\
          B7 R (j8 (R a1) (R b1) d1+1) m tg k1 S1':=by
      intro c;set o:=op d0 a b with ho;have nx:x≠o:=λe=>hx (e▸bs);have ny:y≠o:=λe=>hy (e▸bs)
      have c0:o∈V:=by
        have:o∈insert x (insert y V):=(by rw[<- e1];simp)
        simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
      have eU:U=insert x (insert y (V.erase o)):=by
        ext z;by_cases hz:z=o;{subst hz;simp[c2,Ne.symm nx,Ne.symm ny]}
        · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
          simp only[CJ,hz,CM,CK,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
      refine ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,w,⟨b2,insert a (insert b (V.erase o)),?_,?_,U5 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
      {ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
      · refine .bi a0 c ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,<- ho,Finset.insert_erase c0])
        rw[this];exact v
    by_cases r:R a≠0/\R b≠0
    · have t:lb≤j8 (R a) (R b) d0:=by
        rcases a2 with h'|h'|h';{exact absurd h' r.1};{exact absurd h' r.2};{exact h'}
      rcases Nat.lt_trichotomy (j8 (R a) (R b) d0) (j8 (R x) (R y) d) with c1|heq|hgt;{refine lR ⟨k0+1,d0,a,b,_,rfl,r.1,r.2,t,⟨a0,U,rfl,rfl,U5 _ _ _⟩,?_⟩;rw[e1];exact .bi b2 (lR (lR (Nat.succ_le_of_lt c1))) (v.rel (by omega))}
      · exfalso;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=bj (fx a) (fx b) (fx x) (fx y) heq
        · have e1a:a=x:=j a x r.1 e1';have e2b:b=y:=j b y r.2 e2';subst e1a e2b;refine ax k0 (by omega) (v.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[<- e1] at this;exact lI (lR this)
        · have e1a:a=y:=j a y r.1 e1';have e2b:b=x:=j b x r.2 e2';subst e1a e2b;rw[r9 d0 b a] at v;refine ax k0 (by omega) (v.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[<- e1] at this;exact lI (lR this)
      {exact lR (swap_xy (lR (lR (Nat.succ_le_of_lt hgt))))}
    · have b0:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact r hc
      exact lR (swap_xy (b0.imp id lI))
lemma G8(d:O)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by apply tE;intro i;cases d<;>simp[W1]<;>grind
abbrev Z1(n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im(n:ℕ)(S:I ℕ):Set ℕ:=(λx=>x&&&n) '' (S:Set ℕ)
lemma x8{n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=lI ⟨x,by simpa using h,rfl⟩
lemma cf{n a b:ℕ}(d:O)(c:Z1 n a) :
  op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw[G8];rcases c with h|h<;>rw[h]<;>cases d
 {left;simp[op]};{right;right;simp[op]};{right;right;apply tE;intro i;simp[op]};{right;left;apply tE;intro i;simp[op]}
lemma ek{n a b:ℕ}(d:O)(c:Z1 n a)(hb:Z1 n b):Z1 n (op d a b):=by rcases cf (b:=b) d c with h|h|h;{exact lI h};{exact lR h};{unfold Z1 at hb ⊢;rw[h];exact hb}
lemma ce{n a b:ℕ}{S:I ℕ}(d:O)(h:Z1 n a\/Z1 n b)(c:a∈S)(hb:b∈S) :
   op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases cf (b:=b) d h with e|e|e<;>rw[e]
   {simp[C]};{simp[C]};{exact x8 hb}
 · rw[r9];rcases cf (b:=a) d h with e|e|e<;>rw[e]
   {simp[C]};{simp[C]};{exact x8 c}
lemma bt {n g:ℕ} {S e:I ℕ} {Q:Set ℕ} (h:e ⊆ insert g S) (m:g&&&n∈Q)
   (c:C n (Im n S) ⊆ Q):C n (Im n e) ⊆ Q:=by
 rintro x (⟨y,j,rfl⟩|hx)
 · have:=h j;simp at this
   rcases this with rfl|h';{exact m};{exact c (x8 h')}
 {exact c (lR hx)}
lemma Bi.im{tg n a b q:ℕ}{d:O}{S e:I ℕ}(h:Bi R d a b S e)(j:x9 Z0 n (tg&&&n) q (C n (Im n e))) :
  x9 Z0 n (tg&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨m,hb,c⟩:=h.sub;refine .bi (d:=d) (x8 m) (x8 hb) (U5 _ _ _) (j.mono le_rfl (bt c ?_ (Set.subset_insert _ _)));rw[G8];exact lI rfl
lemma Bi.kill{tg n a b q:ℕ}{d:O}{S c:I ℕ}(h:Bi R d a b S c)(j:Z1 n a\/Z1 n b)(e:x9 Z0 n (tg&&&n) q (C n (Im n c))) : x9 Z0 n (tg&&&n) q (C n (Im n S)):=e.mono le_rfl (bt h.sub.2.2 (ce d j h.sub.1 h.sub.2.1) subset_rfl)
lemma H7.const{m tg n:ℕ}(fz:tg&&&n≠0)(z:tg&&&n≠n){k:ℕ}{S:I ℕ}(h:H7 R m tg k S) :
  ∃q,q+(S.filter (Z1 n)).card≤k/\x9 Z0 n (tg&&&n) q (C n (Im n S)):=by
 obtain ⟨r,hm⟩:=h
 induction r with
 | stop=>
  refine ⟨0,?_,.done (x8 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [fz h,z h]
 | @bi k d a b U w v r ih=>
  have j:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨w,U,rfl,rfl,v⟩;obtain ⟨q,hq,t⟩:=ih (j.min r hm).2;have hf:op d a b∉U:=λh=>j.fresh r hm (u6 _ _ (by simp[h]));have h1:(U.filter (Z1 n)).card≤((insert (op d a b) U).filter (Z1 n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (Z1 n));have cb:=card_insert_le b (U.filter (Z1 n));by_cases e:Z1 n a
  · refine ⟨q,?_,j.kill (lI e) t⟩;rw[CY,iL e,CY];by_cases c:Z1 n b
    · rw[iL c];rw[CY,iL (ek d e c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (Z1 n)));omega
    {rw[iR c];omega}
  {rw[CY,iR e,CY];by_cases c:Z1 n b;{refine ⟨q,?_,j.kill (lR c) t⟩;rw[iL c];omega};{refine ⟨q+1,?_,j.im t⟩;rw[iR c];omega}}
lemma H7.proper {m tg k:ℕ} (e:tg&&&m=tg) (fz:tg≠0) (z:tg≠m)
  {S:I ℕ} (t:∀x∈S,x&&&m=x) (h:H7 R m tg k S):0∉S/\m∉S:=by
 obtain ⟨q,hq,r⟩:=h.const (n:=m) (by rwa[e]) (by rwa[e]);have v:Im m S=(S:Set ℕ):=(by ext x;constructor;{rintro ⟨y,j,rfl⟩;simp only;rw[t y j];exact j};{intro c;exact ⟨x,c,t x c⟩});rw[v,e] at r
 have key:∀x∈S,¬Z1 m x:=by
  intro x c w
  have:0<(S.filter (Z1 m)).card:=Finset.card_pos.2 ⟨x,by simp[c,w]⟩
  exact h.2 q (by omega) r
 exact ⟨λh0=>key 0 h0 (lI (by simp)),λh1=>key m h1 (lR (by simp))⟩
def x6(w t f:ℕ):Prop:=w.testBit t=true/\w.testBit f=false
lemma gj{d:O}{a b t f:ℕ}(h:x6 (op d a b) t f):x6 a t f\/x6 b t f:=by unfold x6 at h ⊢;rw[W1,W1] at h;cases d<;>cases j:a.testBit t<;>cases hb:b.testBit t<;>cases e:a.testBit f<;>cases c:b.testBit f<;>simp_all
lemma k6.cov{m tg k:ℕ}{S:I ℕ}(j:k6 R m tg k S){t f:ℕ}(e:tg.testBit t=true)(q:tg.testBit f=false) :
  ∃w∈S,x6 w t f:=by
 induction j with
 | stop=>exact ⟨tg,by simp,e,q⟩
 | @bi k d a b U _ _ _ ih=>obtain ⟨w,hw,c⟩:=ih;simp only[CJ] at hw;rcases hw with rfl|hw;{rcases gj c with h|h;{exact ⟨a,by simp,h⟩};{exact ⟨b,by simp,h⟩}};{exact ⟨w,by simp[hw],c⟩}
def Uq(S:I ℕ)(w t f:ℕ):Prop:=x6 w t f/\∀x∈S,x≠w->¬x6 x t f
def TF(tm fm t f:ℕ):Prop:=tm.testBit t=true/\fm.testBit f=true
def Ht(tm fm:ℕ)(S:I ℕ)(a b:ℕ):Prop:=
 (∃t h e,TF tm fm t h/\TF tm fm t e/\Uq S a t h/\Uq S b t e) /\
 (∃f c t2,TF tm fm c f/\TF tm fm t2 f/\Uq S a c f/\Uq S b t2 f)
lemma Ht.symm{tm fm:ℕ}{S:I ℕ}{a b:ℕ}(h:Ht tm fm S a b):Ht tm fm S b a:=by obtain ⟨⟨t,q,m,tf1,tf2,e,c⟩,⟨f,j,t2,tf3,tf4,u3,u4⟩⟩:=h;exact ⟨⟨t,m,q,tf2,tf1,c,e⟩,⟨f,t2,j,tf4,tf3,u4,u3⟩⟩
def V0(tm fm u o:ℕ):Prop:=
 (∀t,tm.testBit t=true->o.testBit t=true->u.testBit t=true) /\
 (∀f,fm.testBit f=true->o.testBit f=false->u.testBit f=false)
lemma V0.refl(tm fm x:ℕ):V0 tm fm x x:=⟨λ_ _ h=>h,λ_ _ h=>h⟩
lemma V0.op{tm fm a a' b b':ℕ}(d:O)(j:V0 tm fm a' a)(hb:V0 tm fm b' b) :
  V0 tm fm (op d a' b') (op d a b):=by
 constructor;{intro t c h;rw[W1] at h ⊢;cases d;{simp only[AG,AE] at h ⊢;exact ⟨j.1 t c h.1,hb.1 t c h.2⟩};{simp only[AH,AF] at h ⊢;exact h.imp (j.1 t c) (hb.1 t c)}};{intro f e h;rw[W1] at h ⊢;cases d;{simp only[AG,CR] at h ⊢;exact h.imp (j.2 f e) (hb.2 f e)};{simp only[AH,CQ] at h ⊢;exact ⟨j.2 f e h.1,hb.2 f e h.2⟩}}
lemma dh {mz tm fm y:ℕ} (r:tm=T&&&mz) (t:fm=mz^^^tm)
  (w:y&&&mz=y) (v:V0 tm fm y tm):y=tm:=by
 apply tE;intro i;have c:y.testBit i=true->mz.testBit i=true:=λh=>(by rw[<- w,AA,AE] at h;exact h.2);have j:tm.testBit i=true->mz.testBit i=true:=λh=>(by rw[r,AA,AE] at h;exact h.2)
 cases m:tm.testBit i with
 | true=>exact v.1 i m m
 | false=>
  cases e:mz.testBit i with
  | false=>
   cases q:y.testBit i with
   | false=>rfl
   | true=>exact absurd (c q) (by simp[e])
  | true=>have x:fm.testBit i=true:=(by rw[t,AC,e,m];rfl);exact v.2 i x m
lemma x9.dom_replace{mz tm fm q:ℕ}{V:Set ℕ}(w:tm=T&&&mz)(z:fm=mz^^^tm)(h:x9 Z0 mz tm q V) :
  ∀{W:Set ℕ},(∀x∈V,∃y∈W,V0 tm fm y x)->(∀y∈W,y&&&mz=y)->x9 Z0 mz tm q W:=by
 induction h with
 | done ht=>intro W e c;obtain ⟨y,hyW,r⟩:=e tm ht;rw[dh w z (c y hyW) r] at hyW;exact .done hyW
 | @bi q V d a b ha hb _ _ ih=>intro W e c;obtain ⟨a',m,v⟩:=e a ha;obtain ⟨b',j,t⟩:=e b hb;refine .bi (d:=d) m j (U5 _ _ _) (ih ?_ ?_);{intro x hx;rcases Set.mem_insert_iff.1 hx with rfl|hxV;{exact ⟨op d a' b',Set.mem_insert _ _,V0.op d v t⟩};{obtain ⟨y,hyW,r⟩:=e x hxV;exact ⟨y,Set.mem_insert_of_mem _ hyW,r⟩}};{intro y hy;rcases Set.mem_insert_iff.1 hy with rfl|hyW;{rw[G8,c a' m,c b' j]};{exact c y hyW}}
lemma Bi.no_dom {mz tm fm a b k:ℕ} {d:O} {S v:I ℕ} (r:tm=T&&&mz) (t:fm=mz^^^tm) (e:∀x∈S,x&&&mz=x) (h:Bi R d a b S v) (hl:k6 R mz tm k v) (hm:∀q<k+1,¬x9 Z0 mz tm q (C mz S))
  {u:ℕ} (hu:u∈C mz S) (j:V0 tm fm u (op d a b)):False:=by
 refine hm k (by omega) (hl.sol.dom_replace r t (W:=C mz S) ?_ ?_);{intro x z;have c:=h.sub.2.2 z;rw[CJ] at c;rcases c with rfl|hxS;{exact ⟨u,hu,j⟩};{exact ⟨x,u6 _ _ (by simpa using hxS),V0.refl tm fm x⟩}};{intro y w;rcases w with m|(rfl|rfl);{exact e y (by simpa using m)};{simp};{rw[AR]}}
abbrev m7(tm fm n x:ℕ):Prop:=x&&&(tm&&&n)=0\/x&&&(fm&&&n)=fm&&&n
lemma eg{mz tm n:ℕ}(c:tm=T&&&mz)(e:n&&&mz=n):tm&&&n=T&&&n:=by rw[c,AQ,Nat.and_comm mz n,e]
lemma ac{mz tm fm n:ℕ}(_htm:tm=T&&&mz)(j:fm=mz^^^tm)(m:n&&&mz=n) :
  fm&&&n=n^^^(tm&&&n):=by
 apply tE;intro i;have c:n.testBit i=true->mz.testBit i=true:=λh=>(by rw[<- m,AA,AE] at h;exact h.2);rw[j,AA,AC,AC,AA];cases e:n.testBit i;{simp};{rw[c e];simp}
lemma z7{mz tm fm n x:ℕ}{S:I ℕ}(m:tm=T&&&mz)(q:fm=mz^^^tm)(w:n&&&mz=n)(hd:m7 tm fm n x) :
  ∃u∈C n (Im n S),V0 (tm&&&n) (fm&&&n) u (x&&&n):=by
 have z:=ac m q w;rcases hd with h0|h1;{refine ⟨0,lR (lI rfl),λt j h=>?_,λ_ _ _=>by simp⟩;have e:=congrArg (λv=>v.testBit t) h0;rw[AA,AD,j,CP] at e;rw[AA,e,AP] at h;exact bN h};{refine ⟨n,lR (lR rfl),λt j _=>?_,λf r h=>?_⟩;{rw[AA,AE] at j;exact j.2};{have c:=congrArg (λv=>v.testBit f) h1;rw[AA,r,CP] at c;rw[AA,AE] at r;rw[AA,c,r.2] at h;exact bN h}}
lemma m7.op2{tm fm n a b:ℕ}(d:O)(ha:m7 tm fm n a)(hb:m7 tm fm n b) :
   m7 tm fm n (op d a b):=by
 cases d
 · rcases ha with ha|ha;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;rw[op,AG,AA,AA,AD];rw[AA,AD] at h1;revert h1;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   · rcases hb with hb|hb;{left;apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h1:=congrArg (λv=>v.testBit i) ha;have h2:=congrArg (λv=>v.testBit i) hb;rw[op,AG,AA,AA];rw[AA] at h1 h2;revert h1 h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
 · rcases ha with ha|ha
   · rcases hb with hb|hb;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AH,AA,AB,AD];rw[AA,AD] at h1 h2;revert h1 h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h2:=congrArg (λv=>v.testBit i) hb;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {right;apply tE;intro i;have h1:=congrArg (λv=>v.testBit i) ha;rw[op,AH,AA,AB];rw[AA] at h1;revert h1;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
lemma k5{mz tm fm n a b:ℕ}{S:I ℕ}(d:O)(e:tm=T&&&mz)(h:fm=mz^^^tm)(r:n&&&mz=n)(ha:m7 tm fm n a)(hb:b∈S) :
   ∃u∈C n (Im n S),V0 (tm&&&n) (fm&&&n) u (op d a b&&&n):=by
 rcases ha with w|h1
 · cases d;{refine z7 e h r (lI ?_);apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) w;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {refine ⟨b&&&n,x8 hb,λt x c=>?_,λf _ c=>?_⟩;{have m:=congrArg (λv=>v.testBit t) w;rw[AA,AD,x,CP] at m;simp only[op,AH,AA,AB,m,AK] at c ⊢;exact c};{simp only[op,AH,AA,AB,CR,CQ] at c ⊢;rcases c with ⟨_,q⟩|hnf;{exact lI q};{exact lR hnf}}}
 {cases d;{refine ⟨b&&&n,x8 hb,λt _ c=>?_,λf z c=>?_⟩;{simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.2,c.2⟩};{have j:=congrArg (λv=>v.testBit f) h1;rw[AA,z,CP] at j;simp only[op,AG,AA,j,AN] at c ⊢;exact c}};{refine z7 e h r (lR ?_);apply tE;intro i;have h2:=congrArg (λv=>v.testBit i) h1;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}}
lemma F1{tm fm n a b:ℕ}(h:∀t,(tm&&&n).testBit t=true->b.testBit t=true->a.testBit t=true) :
  V0 (tm&&&n) (fm&&&n) (a&&&n) (op true a b&&&n):=by
 constructor;{intro t j c;simp only[op,AH,AA,AB,AE,AF] at c ⊢;exact ⟨c.1.elim id (h t j),c.2⟩};{intro f _ c;simp only[op,AH,AA,AB,CR,CQ] at c ⊢;rcases c with ⟨e,_⟩|hnf;{exact lI e};{exact lR hnf}}
lemma E3{tm fm n a b:ℕ}(h:∀f,(fm&&&n).testBit f=true->b.testBit f=false->a.testBit f=false) :
  V0 (tm&&&n) (fm&&&n) (a&&&n) (op false a b&&&n):=by
 constructor;{intro t _ c;simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.1,c.2⟩};{intro f e c;simp only[op,AG,AA,CR] at c ⊢;rcases c with (haf|hbf)|hnf;{exact lI haf};{exact lI (h f e hbf)};{exact lR hnf}}
lemma Bi.kill_dom{mz tm fm n a b q:ℕ}{d:O}{S w:I ℕ}(e:tm=T&&&mz)(t:fm=mz^^^tm)(v:n&&&mz=n)(h:Bi R d a b S w){u:ℕ}(hu:u∈C n (Im n S))(j:V0 (tm&&&n) (fm&&&n) u (op d a b&&&n))(hs:x9 Z0 n (tm&&&n) q (C n (Im n w))) :
  x9 Z0 n (tm&&&n) q (C n (Im n S)):=by
 have m:=eg e v;have r:=ac e t v;refine hs.dom_replace m r (W:=C n (Im n S)) ?_ ?_;{rintro x (⟨y,hy,rfl⟩|hx);{have c:=h.sub.2.2 hy;rw[CJ] at c;rcases c with rfl|hyS;{exact ⟨u,hu,j⟩};{exact ⟨y&&&n,x8 hyS,V0.refl _ _ _⟩}};{exact ⟨x,lR hx,V0.refl _ _ _⟩}};{rintro y (⟨z,_,rfl⟩|(rfl|rfl));{rw[AQ,AR]};{simp};{rw[AR]}}
lemma H7.const_dom{mz tm fm n:ℕ}(j:tm=T&&&mz)(m:fm=mz^^^tm)(z:n&&&mz=n)(fz:tm&&&n≠0)(b1:tm&&&n≠n){k:ℕ}{S:I ℕ}(h:H7 R mz tm k S) :
  ∃q,q+(S.filter (m7 tm fm n)).card≤k/\x9 Z0 n (tm&&&n) q (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop=>
  refine ⟨0,?_,.done (x8 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;rw[hx];rintro (h0|h1);{exact fz (by rwa[<- AQ,AR] at h0)};{apply b1;have a2:=ac j m z;apply tE;intro i;have a1:=congrArg (λv=>v.testBit i) h1;have a0:=congrArg (λv=>v.testBit i) a2;rw[AA] at a1 ⊢;rw[AA,AC,AA] at a0;cases bh:n.testBit i<;>cases b2:tm.testBit i<;>cases bs:fm.testBit i<;>simp_all}
 | @bi k d a b U b0 ax hl ih=>
  have w:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨b0,U,rfl,rfl,ax⟩;obtain ⟨q,hq,hs⟩:=ih (w.min hl hm).2;have hf:op d a b∉U:=λh=>w.fresh hl hm (u6 _ _ (by simp[h]));have h1:(U.filter (m7 tm fm n)).card≤((insert (op d a b) U).filter (m7 tm fm n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (m7 tm fm n));have cb:=card_insert_le b (U.filter (m7 tm fm n));by_cases r:m7 tm fm n a
  · obtain ⟨u,t,e⟩:=k5 (S:=insert a (insert b U)) d j m z r (fIo (Finset.mem_insert_self b U));refine ⟨q,?_,w.kill_dom j m z t e hs⟩;rw[CY,iL r,CY];by_cases c:m7 tm fm n b
    · rw[iL c];rw[CY,iL (m7.op2 d r c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (m7 tm fm n)));omega
    {rw[iR c];omega}
  {rw[CY,iR r,CY];by_cases c:m7 tm fm n b;{obtain ⟨u,t,e⟩:=k5 (S:=insert a (insert b U)) d j m z c (Finset.mem_insert_self a (insert b U));rw[r9] at e;refine ⟨q,?_,w.kill_dom j m z t e hs⟩;rw[iL c];omega};{refine ⟨q+1,?_,w.im hs⟩;rw[iR c];omega}}
def Q4(P:ℕ->ℕ->Prop):Prop:=∀t f t' f':ℕ,P t f->P t' f'->P t f'
lemma V5(x:ℕ):Q4 (x6 x):=λ_ _ _ _ h1 h2=>⟨h1.1,h2.2⟩
def KS (tm fm:ℕ) (D:I ℕ) (j:ℕ) (f:ℕ->ℕ->ℕ) (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ)
  (Pi:ℕ->ℕ->ℕ->Prop):Prop:=
 (∀t i,TF tm fm t i->f t i∈D/\e (f t i) t i) /\
 (∀x∈D,Q4 (e x)) /\
 (∀x∈D,∀t i,e x t i->x6 x t i) /\
 (∀x∈D,∀y∈D,x≠y->c x=c y->∀t i,e x t i->e y t i->False) /\
 (∀x∈D,1≤c x->∀t i,e x t i->Pi (c x) t i) /\
 (∀n,Q4 (Pi n)) /\
 (∀n t i,1≤n->Pi n t i->∃y∈D,1≤c y/\c y≤n/\e y t i) /\
 (∀x∈D,c x≤j)
lemma KS.own{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi) : ∀t i,TF tm fm t i->f t i∈D/\e (f t i) t i:=h.1
lemma KS.fk{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi):∀x∈D,Q4 (e x):=h.2.1
lemma KS.fp{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi):∀x∈D,∀t i,e x t i->x6 x t i:=h.2.2.1
lemma KS.s1{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi) : ∀x∈D,∀y∈D,x≠y->c x=c y->∀t i,e x t i->e y t i->False:=h.2.2.2.1
lemma KS.s2{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi) : ∀x∈D,1≤c x->∀t i,e x t i->Pi (c x) t i:=h.2.2.2.2.1
lemma KS.fq{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi):∀n,Q4 (Pi n):=h.2.2.2.2.2.1
lemma KS.s3{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi) : ∀n t i,1≤n->Pi n t i->∃y∈D,1≤c y/\c y≤n/\e y t i:=h.2.2.2.2.2.2.1
lemma KS.lab{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f e c Pi):∀x∈D,c x≤j:=h.2.2.2.2.2.2.2
lemma KS.uq_env {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {r:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f r c Pi) {x t i:ℕ}
  (v:TF tm fm t i) (z:Uq D x t i):r x t i:=by
 obtain ⟨q,m⟩:=h.own t i v;have e:=h.fp _ q t i m;have w:f t i=x:=(by by_contra hne;exact z.2 _ q hne e);rwa[w] at m
lemma en{tg tm fm:ℕ}(e:∀t,tm.testBit t=true->tg.testBit t=true)(j:∀i,fm.testBit i=true->tg.testBit i=false) :
  KS tm fm {tg} 0 (λ_ _=>tg) (λ_ t i=>x6 tg t i) (λ_=>0) (λ_ _ _=>False):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i htf;exact ⟨by simp,e t htf.1,j i htf.2⟩};{intro x _;exact V5 tg};{intro x c t i h;rw[Finset.mem_singleton.1 c];exact h};{intro x c y m hxy;exact absurd ((Finset.mem_singleton.1 c).trans (Finset.mem_singleton.1 m).symm) hxy};{intro x _ h;simp at h};{intro n t i t' i' h;exact h.elim};{intro n t i _ h;exact h.elim};{intro x _;exact le_rfl}
def s6(c:ℕ->ℕ)(x y:ℕ):ℕ:=if y=x then 1 else if c y=0 then 0 else c y+1
lemma k4(c:ℕ->ℕ)(x:ℕ):s6 c x x=1:=by unfold s6;exact iL rfl
lemma g9(c:ℕ->ℕ)(x y:ℕ)(h:y≠x) :
  (c y=0/\s6 c x y=0)\/(1≤c y/\s6 c x y=c y+1):=by
 unfold s6;rw[iR h];by_cases e:c y=0;{rw[iL e];exact lI ⟨e,rfl⟩};{rw[iR e];exact lR ⟨by omega,rfl⟩}
lemma KS.promote{tm fm:ℕ}{D:I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{a0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D j f a0 c Pi)(x:ℕ)(a1:x∈D) : KS tm fm D (j+1) f (λy t i=>(y=x/\x6 x t i)\/(y≠x/\a0 y t i)) (s6 c x)
     (λn t i=>(n=1/\x6 x t i)\/(2≤n/\Pi (n-1) t i)):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i a2;obtain ⟨h1,h2⟩:=h.own t i a2;refine ⟨h1,?_⟩;by_cases m:f t i=x;{exact lI ⟨m,m▸h.fp _ h1 t i h2⟩};{exact lR ⟨m,h2⟩}}
 · intro y q t i t' i' h1 h2;rcases h1 with ⟨m,h1⟩|⟨m,h1⟩<;>rcases h2 with ⟨v,h2⟩|⟨v,h2⟩
   {exact lI ⟨m,V5 x t i t' i' h1 h2⟩};{exact absurd m v};{exact absurd v m};{exact lR ⟨m,h.fk y q t i t' i' h1 h2⟩}
 {intro y q t i h1;rcases h1 with ⟨m,h1⟩|⟨_,h1⟩;{rw[m];exact h1};{exact h.fp y q t i h1}}
 · intro y q z hz w hc t i h1 h2;by_cases e:y=x;{have r:z≠x:=fun hh=>w (e.trans hh.symm);rw[e,k4] at hc;rcases g9 c x z r with ⟨_,h3⟩|⟨_,h3⟩<;>omega}
   · by_cases r:z=x;{rw[r,k4] at hc;rcases g9 c x y e with ⟨_,h3⟩|⟨_,h3⟩<;>omega}
     · have b0:c y=c z:=by
        rcases g9 c x y e with ⟨_,h3⟩|⟨_,h3⟩ <;>
         rcases g9 c x z r with ⟨_,h4⟩|⟨_,h4⟩<;>omega
       rcases h1 with ⟨m,_⟩|⟨_,h1⟩;{exact e m};{rcases h2 with ⟨m,_⟩|⟨_,h2⟩;{exact r m};{exact h.s1 y q z hz w b0 t i h1 h2}}
 {intro y q hc t i h1;rcases h1 with ⟨m,h1⟩|⟨m,h1⟩;{rw[m,k4];exact lI ⟨rfl,h1⟩};{rcases g9 c x y m with ⟨_,h3⟩|⟨h4,h3⟩;{omega};{rw[h3];refine lR ⟨by omega,?_⟩;rw[Nat.add_sub_cancel];exact h.s2 y q h4 t i h1}}}
 · intro n t i t' i' h1 h2;rcases h1 with ⟨hn,h1⟩|⟨hn,h1⟩<;>rcases h2 with ⟨ax,h2⟩|⟨ax,h2⟩
   {exact lI ⟨hn,V5 x t i t' i' h1 h2⟩};{omega};{omega};{exact lR ⟨hn,h.fq _ t i t' i' h1 h2⟩}
 {intro n t i hn h1;rcases h1 with ⟨b2,h1⟩|⟨b1,h1⟩;{exact ⟨x,a1,by rw[k4],by rw[k4];omega,lI ⟨rfl,h1⟩⟩};{obtain ⟨y,q,h3,h4,h5⟩:=h.s3 (n-1) t i (by omega) h1;by_cases e:y=x;{exact ⟨y,q,by rw[e,k4],by rw[e,k4];omega,lI ⟨e,e▸h.fp y q t i h5⟩⟩};{rcases g9 c x y e with ⟨_,h6⟩|⟨_,h6⟩;{omega};{exact ⟨y,q,by omega,by omega,lR ⟨e,h5⟩⟩}}}}
 · intro y q
   have:=h.lab y q
   by_cases e:y=x;{rw[e,k4];omega};{rcases g9 c x y e with ⟨_,h6⟩|⟨_,h6⟩<;>omega}
def R5(e:ℕ->ℕ->ℕ->Prop)(c:ℕ->ℕ)(w x:ℕ):Prop:=(∀t i,x6 x t i->e x t i)/\1≤c x/\(1≤c w->c x≤c w)
lemma u8(e:ℕ->ℕ->ℕ->Prop)(c:ℕ->ℕ)(w x:ℕ) : R5 (λy t i=>(y=x/\x6 x t i)\/(y≠x/\e y t i)) (s6 c x) w x:=⟨λ_ _ h=>lI ⟨rfl,h⟩,by rw[k4],λh=>by rw[k4];exact h⟩
lemma V7(j:ℕ->ℕ->ℕ->Prop)(c:ℕ->ℕ)(w x y:ℕ)(e:y≠x)(m:w≠x)(h:R5 j c w y) :
   R5 (λy t i=>(y=x/\x6 x t i)\/(y≠x/\j y t i)) (s6 c x) w y:=by
 obtain ⟨h1,h2,h3⟩:=h;refine ⟨λt i r=>lR ⟨e,h1 t i r⟩,?_,?_⟩;{rcases g9 c x y e with ⟨_,q⟩|⟨_,q⟩<;>omega}
 · intro z
   rcases g9 c x y e with ⟨_,q⟩|⟨_,q⟩ <;>
    rcases g9 c x w m with ⟨_,v⟩|⟨_,v⟩<;>omega
lemma ep{tm fm:ℕ}{D':I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(r:KS tm fm D' j f e c Pi)(u v w:ℕ)(_huw:u≠w)(t:v≠w)(x:u≠v)(ka kb:O)(q:u∈D'↔ka=true)(m:v∈D'↔kb=true) : ∃(j2:ℕ) (env2:ℕ->ℕ->ℕ->Prop) (z:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop),KS tm fm D' j2 f env2 z Pi2/\j2=j+((bif ka then 1 else 0)+(bif kb then 1 else 0)) /\
  (u∈D'->R5 env2 z w u)/\(v∈D'->R5 env2 z w v):=by
 cases ka<;>cases kb
 {exact ⟨j,e,c,Pi,r,rfl,λh=>bN (q.1 h),λh=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,r.promote v (m.2 rfl),rfl,λh=>bN (q.1 h),λ_=>u8 e c w v⟩};{exact ⟨_,_,_,_,r.promote u (q.2 rfl),rfl,λ_=>u8 e c w u,λh=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,(r.promote u (q.2 rfl)).promote v (m.2 rfl),rfl,λ_=>V7 _ _ w v u x (Ne.symm t) (u8 e c w u),λ_=>u8 _ _ w v⟩}
lemma KS.step_c{tm fm:ℕ}{D D':I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{c0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D' j f c0 c Pi)(u v w:ℕ)(hu:u∈D)(hv:v∈D)(cx:u≠v)(cs:w∉D)(hw:w∈D')(d1:∀x∈D',x≠w->x∈D)(cc:ℕ->ℕ->O)(cb:∀t i,x6 w t i->cc t i=true->x6 u t i)(ca:∀t i,x6 w t i->cc t i=false->x6 v t i)(d0:∀(b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b)(c3:u∈D'->R5 c0 c w u)(c2:v∈D'->R5 c0 c w v) : ∃(f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop),
     KS tm fm D j f2 env2 (λx=>if x∈D' then c x else c w) Pi:=by
 classical
 have m:∀x,x∈D'->(if x∈D' then c x else c w)=c x:=λx hx=>iL hx;have z:∀x,x∉D'->(if x∈D' then c x else c w)=c w:=λx hx=>iR hx;refine ⟨λt i=>if f t i=w then (bif cc t i then u else v) else f t i,λx t i=>(x∈D'/\c0 x t i)\/(x∉D'/\c0 w t i/\((x=u/\cc t i=true)\/(x=v/\cc t i=false))),?_⟩;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i e1;obtain ⟨h1,h2⟩:=h.own t i e1;dsimp only;by_cases c4:f t i=w;{rw[iL c4];rw[c4] at h2;have ax:=h.fp w hw t i h2;cases bh:cc t i;{simp only[AG];refine ⟨hv,?_⟩;by_cases q:v∈D';{exact lI ⟨q,(c2 q).1 t i (ca t i ax bh)⟩};{exact lR ⟨q,h2,lR ⟨trivial,trivial⟩⟩}};{simp only[AH];refine ⟨hu,?_⟩;by_cases r:u∈D';{exact lI ⟨r,(c3 r).1 t i (cb t i ax bh)⟩};{exact lR ⟨r,h2,lI ⟨trivial,trivial⟩⟩}}};{rw[iR c4];exact ⟨d1 _ h1 c4,lI ⟨h1,h2⟩⟩}}
 · intro x _ t i t' i' h1 h2;rcases h1 with ⟨hx,h1⟩|⟨hx,h1,bs⟩<;>rcases h2 with ⟨e,h2⟩|⟨e,h2,cd⟩
   {exact lI ⟨hx,h.fk x hx t i t' i' h1 h2⟩};{exact absurd hx e};{exact absurd e hx}
   · refine lR ⟨hx,h.fk w hw t i t' i' h1 h2,?_⟩;rcases bs with ⟨b2,a0⟩|⟨b1,a0⟩<;>rcases cd with ⟨cm,a2⟩|⟨ch,a2⟩
     {exact lI ⟨b2,d0 true t i t' i' a0 a2⟩};{exact absurd (b2.symm.trans ch) cx};{exact absurd (cm.symm.trans b1) cx};{exact lR ⟨b1,d0 false t i t' i' a0 a2⟩}
 {intro x _ t i h1;rcases h1 with ⟨hx,h1⟩|⟨_,h1,bs⟩;{exact h.fp x hx t i h1};{have ax:=h.fp w hw t i h1;rcases bs with ⟨b2,a0⟩|⟨b1,a0⟩;{rw[b2];exact cb t i ax a0};{rw[b1];exact ca t i ax a0}}}
 · intro x hx y hy c5 hc t i h1 h2;have e0:x≠w:=fun hh=>cs (hh▸hx);have c1:y≠w:=fun hh=>cs (hh▸hy);have a1:(if x∈D' then c x else c w)=(if y∈D' then c y else c w):=hc;rcases h1 with ⟨e,h1⟩|⟨e,h1,bs⟩<;>rcases h2 with ⟨b0,h2⟩|⟨b0,h2,cd⟩
   {rw[m x e,m y b0] at a1;exact h.s1 x e y b0 c5 a1 t i h1 h2};{rw[m x e,z y b0] at a1;exact h.s1 x e w hw e0 a1 t i h1 h2};{rw[z x e,m y b0] at a1;exact h.s1 w hw y b0 (Ne.symm c1) a1 t i h1 h2}
   · rcases bs with ⟨b2,a0⟩|⟨b1,a0⟩<;>rcases cd with ⟨dm,a2⟩|⟨d2,a2⟩
     {exact c5 (b2.trans dm.symm)};{rw[a0] at a2;exact bN a2};{rw[a0] at a2;exact bN a2};{exact c5 (b1.trans d2.symm)}
 {intro x _ hc t i h1;have a1:1≤(if x∈D' then c x else c w):=hc;dsimp only;rcases h1 with ⟨e,h1⟩|⟨e,h1,_⟩;{rw[m x e] at a1 ⊢;exact h.s2 x e a1 t i h1};{rw[z x e] at a1 ⊢;exact h.s2 w hw a1 t i h1}};{exact h.fq};{intro n t i hn h1;obtain ⟨y,hy,h3,h4,h5⟩:=h.s3 n t i hn h1;dsimp only;by_cases c1:y=w;{rw[c1] at h3 h4 h5;have ax:=h.fp w hw t i h5;cases bh:cc t i;{refine ⟨v,hv,?_,?_,?_⟩;{by_cases q:v∈D';{rw[m v q];exact (c2 q).2.1};{rw[z v q];exact h3}};{by_cases q:v∈D';{rw[m v q];exact lTr ((c2 q).2.2 h3) h4};{rw[z v q];exact h4}};{by_cases q:v∈D';{exact lI ⟨q,(c2 q).1 t i (ca t i ax bh)⟩};{exact lR ⟨q,h5,lR ⟨rfl,rfl⟩⟩}}};{refine ⟨u,hu,?_,?_,?_⟩;{by_cases r:u∈D';{rw[m u r];exact (c3 r).2.1};{rw[z u r];exact h3}};{by_cases r:u∈D';{rw[m u r];exact lTr ((c3 r).2.2 h3) h4};{rw[z u r];exact h4}};{by_cases r:u∈D';{exact lI ⟨r,(c3 r).1 t i (cb t i ax bh)⟩};{exact lR ⟨r,h5,lI ⟨rfl,rfl⟩⟩}}}};{exact ⟨y,d1 y hy c1,by rw[m y hy];exact h3,by rw[m y hy];exact h4,lI ⟨hy,h5⟩⟩}};{intro x _;dsimp only;by_cases e:x∈D';{rw[m x e];exact h.lab x e};{rw[z x e];exact h.lab w hw}}
lemma KS.step{tm fm:ℕ}{D D':I ℕ}{j:ℕ}{f:ℕ->ℕ->ℕ}{e:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h:KS tm fm D' j f e c Pi)(u v w:ℕ)(hu:u∈D)(hv:v∈D)(q:u≠v)(m:w∉D)(hw:w∈D')(ax:∀x∈D',x≠w->x∈D)(cc:ℕ->ℕ->O)(a1:∀t i,x6 w t i->cc t i=true->x6 u t i)(a0:∀t i,x6 w t i->cc t i=false->x6 v t i)(a2:∀(b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b)(z:u∈D'->R5 e c w u)(r:v∈D'->R5 e c w v) : ∃(f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ),KS tm fm D j f2 env2 c2 Pi:=let ⟨f2,env2,hK⟩:=h.step_c u v w hu hv q m hw ax cc a1 a0 a2 z r;⟨f2,env2,_,hK⟩
lemma H7.ks{m tg tm fm k:ℕ}{S:I ℕ}(cd:∀t,tm.testBit t=true->tg.testBit t=true)(cm:∀i,fm.testBit i=true->tg.testBit i=false)(hl:k6 R m tg k S)(hm:∀q<k,¬x9 Z0 m tg q (C m (S:Set ℕ))) : ∃(j:ℕ) (f:ℕ->ℕ->ℕ) (c5:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop),
    KS tm fm S j f c5 c Pi/\j+S.card=k+1:=by
 classical
 induction hl with
 | stop=>exact ⟨0,_,_,_,_,en cd cm,by simp⟩
 | @bi k d a b U b0 cs hl ih=>
  have hb_bi:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨b0,U,rfl,rfl,cs⟩;obtain ⟨j,f,c5,c,Pi,hK,hj⟩:=ih (hb_bi.min hl hm).2;have a2:op d a b∉insert a (insert b U):=λh=>hb_bi.fresh hl hm (u6 _ _ (by simpa using h));have ca:op d a b∉U:=λh=>a2 (by simp[h]);have b2:a≠op d a b:=λe=>a2 (by rw[<- e];simp);have b1:b≠op d a b:=λe=>a2 (by rw[<- e];simp);rw[card_insert_of_notMem ca] at hj;set ka:=decide (a∈U);set kb:=decide (b∈U);have cc:a∈insert (op d a b) U↔ka=true:=(by simp only[CJ,b2,CM,ka,CL]);have cb:b∈insert (op d a b) U↔kb=true:=(by simp only[CJ,b1,CM,kb,CL]);obtain ⟨j2,env2,c2,Pi2,c1,v,bs,bh⟩:=ep hK a b (op d a b) b2 b1 b0 ka kb cc cb;have c4:∀x∈insert (op d a b) U,x≠op d a b->x∈insert a (insert b U):=λx hx ch=>(by rcases fI1 hx with h|h;{exact absurd h ch};{simp[h]})
  have c0:∃(f2:ℕ->ℕ->ℕ) (env3:ℕ->ℕ->ℕ->Prop) (c3:ℕ->ℕ),
      KS tm fm (insert a (insert b U)) j2 f2 env3 c3 Pi2:=by
    cases d
    · refine c1.step a b (op false a b) (by simp) (by simp) b0 a2 (Finset.mem_insert_self _ _) c4 (fun _ i=>!(a.testBit i)) ?_ ?_ (fun _ _ _ _ _ _ h2=>h2) bs bh;{intro t i r ax;simp only[op,x6,AG,AA,AE,CR] at r;exact ⟨r.1.1,by cases h:a.testBit i<;>simp_all⟩}
      · intro t i r ax;simp only[op,x6,AG,AA,AE,CR] at r;have cx:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
        exact ⟨r.1.2,r.2.resolve_left (by simp[cx])⟩
    {refine c1.step a b (op true a b) (by simp) (by simp) b0 a2 (Finset.mem_insert_self _ _) c4 (λt _=>a.testBit t) ?_ ?_ (λ_ _ _ _ _ h1 _=>h1) bs bh;{intro t i r ax;simp only[op,x6,AH,AB,AF,CQ] at r;exact ⟨ax,r.2.1⟩};{intro t i r ax;simp only[op,x6,AH,AB,AF,CQ] at r;exact ⟨r.1.resolve_left (by simp[ax]),r.2.2⟩}}
  obtain ⟨f2,env3,c3,d1⟩:=c0;refine ⟨j2,f2,env3,c3,Pi2,d1,?_⟩;by_cases z:a∈U<;>by_cases w:b∈U
  · have a1:ka=true:=by simp[ka,z]
    have a0:kb=true:=(by simp[kb,w]);have eS:insert a (insert b U)=U:=(by rw[insert_eq_of_mem w,insert_eq_of_mem z]);rw[eS];rw[a1,a0] at v;simp at v;omega
  · have a1:ka=true:=by simp[ka,z]
    have a0:kb=false:=(by simp[kb,w]);have eS:insert a (insert b U)=insert b U:=(by rw[insert_comm,insert_eq_of_mem z]);rw[eS,card_insert_of_notMem w];rw[a1,a0] at v;simp at v;omega
  · have a1:ka=false:=by simp[ka,z]
    have a0:kb=true:=(by simp[kb,w]);have eS:insert a (insert b U)=insert a U:=(by rw[insert_eq_of_mem w]);rw[eS,card_insert_of_notMem z];rw[a1,a0] at v;simp at v;omega
  · have a1:ka=false:=by simp[ka,z]
    have a0:kb=false:=(by simp[kb,w]);have d0:a∉insert b U:=(by simp[b0,z]);rw[card_insert_of_notMem d0,card_insert_of_notMem w];rw[a1,a0] at v;simp at v;omega
def s7 (tm fm:ℕ) (S P:I ℕ) (e:O) (h:ℕ)
  (f:ℕ->ℕ->ℕ) (j:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop):Prop:=
 KS tm fm S h f j c Pi /\
 (e=true->1≤h) /\
 (∀x∈S,x∉P->c x=0\/(e=true/\c x=h))
lemma x3{m tg tm fm k0:ℕ}{d:O}{a b:ℕ}{S v:I ℕ}(ch:∀t,tm.testBit t=true->tg.testBit t=true)(cx:∀i,fm.testBit i=true->tg.testBit i=false)(hm:H7 R m tg (k0+1) S)(hb:Bi R d a b S v)(hl:k6 R m tg k0 v) : ∃(j:ℕ) (f:ℕ->ℕ->ℕ) (z:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop) (j2:ℕ) (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop),j+v.card=k0+1/\KS tm fm v j f z c Pi/\j2=j+((bif decide (a∈v) then 1 else 0)+(bif decide (b∈v) then 1 else 0))/\KS tm fm S j2 f2 env2 c2 Pi2/\(a∈v->b∉v->∀x∈S,x≠a->c2 x=0\/2≤c2 x) /\
     (a∈v->b∈v->∀x∈S,x≠a->x≠b->c2 x=0\/3≤c2 x):=by
 classical
 obtain ⟨c3,U,e1,e2,_⟩:=id hb;obtain ⟨j,f,z,c,Pi,hK,hj⟩:=H7.ks ch cx hl (hb.min hl hm.2).2;have b2:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have c5:a≠op d a b:=λe=>b2 (by rw[<- e,e1];simp);have c4:b≠op d a b:=λe=>b2 (by rw[<- e,e1];simp);have cb:a∈S:=(by rw[e1];simp);have ca:b∈S:=(by rw[e1];simp);have c0:op d a b∈v:=(by rw[e2];simp);have cc:∀x∈v,x≠op d a b->x∈S:=λx hx cm=>(by rw[e2] at hx;rw[e1];rcases fI1 hx with h|h;exact absurd h cm;simp[h])
 have a0:∀{j2:ℕ} {env2:ℕ->ℕ->ℕ->Prop} {c2:ℕ->ℕ} {Pi2:ℕ->ℕ->ℕ->Prop},KS tm fm v j2 f env2 c2 Pi2->(a∈v->R5 env2 c2 (op d a b) a)->(b∈v->R5 env2 c2 (op d a b) b) ->
     ∃f3 env3,KS tm fm S j2 f3 env3 (λx=>if x∈v then c2 x else c2 (op d a b)) Pi2:=by
   intro j2 env2 c2 Pi2 a1 bs bh;cases d
   . exact a1.step_c a b (op false a b) cb ca c3 b2 c0 cc (λ_ i=>!(a.testBit i))
      (λt i q b1=>by
       simp only[op,x6,AG,AA,AE,CR] at q
       exact ⟨q.1.1,by cases h:a.testBit i<;>simp_all⟩)
      (λt i q b1=>by
       simp only[op,x6,AG,AA,AE,CR] at q;have d1:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
       exact ⟨q.1.2,q.2.resolve_left (by simp[d1])⟩)
      (λ_ _ _ _ _ _ h2=>h2) bs bh
   . exact a1.step_c a b (op true a b) cb ca c3 b2 c0 cc (λt _=>a.testBit t)
      (λt i q b1=>by
       simp only[op,x6,AH,AB,AF,CQ] at q
       exact ⟨b1,q.2.1⟩)
      (λt i q b1=>by
       simp only[op,x6,AH,AB,AF,CQ] at q
       exact ⟨q.1.resolve_left (by simp[b1]),q.2.2⟩)
      (λ_ _ _ _ _ h1 _=>h1) bs bh
 by_cases r:a∈v<;>by_cases w:b∈v
 · have a1:=(hK.promote a r).promote b w;let ax:ℕ->ℕ->ℕ->Prop:=fun y t i=>(y=a/\x6 a t i)\/(y≠a/\z y t i)
   have bs:a∈v->R5 (λy t i=>(y=b/\x6 b t i)\/(y≠b/\ax y t i)) (s6 (s6 c a) b) (op d a b) a:=λ_=>
     V7 ax (s6 c a) (op d a b) b a c3 (Ne.symm c4) (u8 z c (op d a b) a)
   have bh:b∈v->R5 (λy t i=>(y=b/\x6 b t i)\/(y≠b/\ax y t i)) (s6 (s6 c a) b) (op d a b) b:=λ_=>
     u8 ax (s6 c a) (op d a b) b
   obtain ⟨f3,env3,a2⟩:=a0 a1 bs bh;refine ⟨j,f,z,c,Pi,j+2,f3,env3,_,_,hj,hK,by simp[r,w],a2,λ_ cs=>absurd w cs,λ_ _ x _ c1 cd=>?_⟩;by_cases b0:x∈v;{rw[iL b0];rcases g9 (s6 c a) b x cd with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases g9 c a x c1 with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
   {rw[iR b0];rcases g9 (s6 c a) b (op d a b) (Ne.symm c4) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases g9 c a (op d a b) (Ne.symm c5) with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
 {have a1:=hK.promote a r;obtain ⟨f3,env3,a2⟩:=a0 a1 (λ_=>u8 z c (op d a b) a) (λh=>absurd h w);refine ⟨j,f,z,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,w],a2,λ_ _ x _ c1=>?_,λ_ d0=>absurd d0 w⟩;by_cases b0:x∈v;{rw[iL b0];rcases g9 c a x c1 with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}};{rw[iR b0];rcases g9 c a (op d a b) (Ne.symm c5) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}}};{have a1:=hK.promote b w;obtain ⟨f3,env3,a2⟩:=a0 a1 (λh=>absurd h r) (λ_=>u8 z c (op d a b) b);exact ⟨j,f,z,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,w],a2,λh=>absurd h r,λh=>absurd h r⟩};{obtain ⟨f3,env3,a2⟩:=a0 hK (λh=>absurd h r) (λh=>absurd h w);exact ⟨j,f,z,c,Pi,j,f3,env3,_,_,hj,hK,by simp[r,w],a2,λh=>absurd h r,λh=>absurd h r⟩}
lemma x4{m tg tm fm k0:ℕ}{d:O}{a b:ℕ}{S S':I ℕ}(b0:∀t,tm.testBit t=true->tg.testBit t=true)(bs:∀i,fm.testBit i=true->tg.testBit i=false)(hm:H7 R m tg (k0+1) S)(hb:Bi R d a b S S')(hl:k6 R m tg k0 S')(c0:S.card=k0+1)(q:a∈S')(v:b∉S') :
  ∃f c4 c Pi,s7 tm fm S {a} false 1 f c4 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have w:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have ax:op d a b∉U:=λh=>w (by rw[e1];simp[h]);have a2:a≠op d a b:=λe=>w (by rw[<- e,e1];simp);have c3:a∈U:=(by rw[e2,CJ] at q;exact q.resolve_left a2);have c1:b∉U:=λh=>v (by rw[e2];simp[h]);have z:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c3]);rw[e2,eS,card_insert_of_notMem ax,card_insert_of_notMem c1]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bh,a0,b2,_⟩:=x3 b0 bs hm hb hl;simp only[q,v,decide_true,decide_false,AH,AG] at bh;have r:j2=1:=(by omega);subst r;refine ⟨f2,env2,c2,Pi2,a0,λh=>bN h,λx hx a1=>?_⟩;have b1:x≠a:=λe=>a1 (by simp[e]);have c5:=a0.lab x hx;rcases b2 q v x hx b1 with h0|hge;{exact lI h0};{omega}
lemma L0{m tg tm fm k0:ℕ}{d:O}{a b:ℕ}{S S':I ℕ}(b1:∀t,tm.testBit t=true->tg.testBit t=true)(c0:∀i,fm.testBit i=true->tg.testBit i=false)(hm:H7 R m tg (k0+1) S)(hb:Bi R d a b S S')(hl:k6 R m tg k0 S')(c1:k0≤S.card)(v:a∈S')(z:b∉S') :
  ∃f c5 c Pi,s7 tm fm S {a} true 2 f c5 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have a0:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have b0:op d a b∉U:=λh=>a0 (by rw[e1];simp[h]);have ax:a≠op d a b:=λe=>a0 (by rw[<- e,e1];simp);have c4:a∈U:=(by rw[e2,CJ] at v;exact v.resolve_left ax);have c3:b∉U:=λh=>z (by rw[e2];simp[h]);have a1:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c4]);rw[e2,eS,card_insert_of_notMem b0,card_insert_of_notMem c3]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bs,q,bh,_⟩:=x3 b1 c0 hm hb hl;simp only[v,z,decide_true,decide_false,AH,AG] at bs;have r:j2≤2:=(by omega);have w:KS tm fm S 2 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,λx hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,w,λ_=>by omega,λx hx a2=>?_⟩;have b2:x≠a:=λe=>a2 (by simp[e]);have ca:=w.lab x hx;rcases bh v z x hx b2 with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
lemma X5{m tg tm fm k0:ℕ}{d:O}{a b:ℕ}{S S':I ℕ}(bh:∀t,tm.testBit t=true->tg.testBit t=true)(c1:∀i,fm.testBit i=true->tg.testBit i=false)(hm:H7 R m tg (k0+1) S)(hb:Bi R d a b S S')(hl:k6 R m tg k0 S')(c3:S.card=k0)(r:a∈S')(q:b∈S') :
  ∃f ca c Pi,s7 tm fm S ({a,b}:I ℕ) false 2 f ca c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have w:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have b2:op d a b∉U:=λh=>w (by rw[e1];simp[h]);have b1:a≠op d a b:=λe=>w (by rw[<- e,e1];simp);have b0:b≠op d a b:=λe=>w (by rw[<- e,e1];simp);have c5:a∈U:=(by rw[e2,CJ] at r;exact r.resolve_left b1);have c4:b∈U:=(by rw[e2,CJ] at q;exact q.resolve_left b0);have a0:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c4,insert_eq_of_mem c5]);rw[e2,eS,card_insert_of_notMem b2]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,c0,a1,_,bs⟩:=x3 bh c1 hm hb hl;simp only[r,q,decide_true,AH] at c0;have z:j2=2:=(by omega);subst z;refine ⟨f2,env2,c2,Pi2,a1,λh=>bN h,λx hx v=>?_⟩;have ax:x≠a:=λe=>v (by simp[e]);have a2:x≠b:=λe=>v (by simp[e]);have cb:=a1.lab x hx;rcases bs r q x hx ax a2 with h0|hge;{exact lI h0};{omega}
lemma X4{m tg tm fm k0:ℕ}{d:O}{a b:ℕ}{S S':I ℕ}(bs:∀t,tm.testBit t=true->tg.testBit t=true)(c3:∀i,fm.testBit i=true->tg.testBit i=false)(hm:H7 R m tg (k0+1) S)(hb:Bi R d a b S S')(hl:k6 R m tg k0 S')(c4:k0≤S.card+1)(w:a∈S')(v:b∈S') :
  ∃f cb c Pi,s7 tm fm S ({a,b}:I ℕ) true 3 f cb c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have a1:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have bh:op d a b∉U:=λh=>a1 (by rw[e1];simp[h]);have b2:a≠op d a b:=λe=>a1 (by rw[<- e,e1];simp);have b1:b≠op d a b:=λe=>a1 (by rw[<- e,e1];simp);have ca:a∈U:=(by rw[e2,CJ] at w;exact w.resolve_left b2);have c5:b∈U:=(by rw[e2,CJ] at v;exact v.resolve_left b1);have a2:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c5,insert_eq_of_mem ca]);rw[e2,eS,card_insert_of_notMem bh]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,c1,q,_,c0⟩:=x3 bs c3 hm hb hl;simp only[w,v,decide_true,AH] at c1;have r:j2≤3:=(by omega);have a0:KS tm fm S 3 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,λx hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,a0,λ_=>by omega,λx hx z=>?_⟩;have b0:x≠a:=λe=>z (by simp[e]);have ax:x≠b:=λe=>z (by simp[e]);have cc:=a0.lab x hx;rcases c0 w v x hx b0 ax with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
inductive B8 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->I ℕ->I ℕ->Prop
 | stop:B8 R m tg 0 {tg} ∅
 | bi {k:ℕ} {d:O} {a b:ℕ} {U G:I ℕ}:a≠b ->
  B8 R m tg k (insert (op d a b) U) G ->
  B8 R m tg (k+1) (insert a (insert b U))
   (if R a≠0/\R b≠0 then insert (j8 (R a) (R b) d) G else G)
lemma k6.toG{m tg k:ℕ}{S:I ℕ}(h:k6 Z0 m tg k S):∃G,B8 R m tg k S G:=by
 induction h with
 | stop=>exact ⟨∅,.stop⟩
 | bi c _ _ ih=>obtain ⟨G,e⟩:=ih;exact ⟨_,.bi c e⟩
lemma B8.toZ0{m tg k:ℕ}{S G:I ℕ}(h:B8 R m tg k S G):k6 Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ ih=>exact .bi hab (U5 _ _ _) ih
lemma B8.toR{m tg k:ℕ}{S G:I ℕ}(h:B8 R m tg k S G)(c:G=∅):k6 R m tg k S:=by
 induction h with
 | stop=>exact .stop
 | @bi k d a b U G' hab hl q=>by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;exact absurd c (Finset.insert_ne_empty _ _)};{rw[iR j] at c;have e:Al R d a b:=(by by_contra hc;simp only[Al,not_or] at hc;exact j hc);exact .bi hab e (q c)}
lemma B8.toLiveL{lb m tg k:ℕ}{S G:I ℕ}(h:B8 R m tg k S G)(c:∀g∈G,lb≤g) :
  B7 R lb m tg k S:=by
 induction h with
 | stop=>exact .stop
 | @bi k d a b U G' hab hl q=>by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;refine .bi hab (lR (lR (c _ (by simp)))) (q λg r=>c g (by simp[r]))};{rw[iR j] at c;have e:R a=0\/R b=0:=(by by_contra hc;push Not at hc;exact j hc);exact .bi hab (e.imp id lI) (q c)}
lemma T2{R:ℕ->ℕ}(fx:∀x,R x≤15)(r:∀x y,R x≠0->R x=R y->x=y){m tg k:ℕ}{S G:I ℕ}(hl:B8 R m tg k S G)(hm:∀q<k,¬x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ))))(hG:G.Nonempty) : ∃t d a b S1,k=t+1/\R a≠0/\R b≠0/\j8 (R a) (R b) d=G.min' hG /\
    Bi Z0 d a b S S1/\B8 R m tg t S1 (G.erase (G.min' hG)):=by
 classical
 induction hl with
 | stop=>simp at hG
 | @bi k d0 a b U G' b1 hl ih=>
  set Q:Set ℕ:={x|R x≠0} with hQ;have bs:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl λx hx=>?_;simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;exact hg;exact lI (lR (by simp[hx])));have c4:op d0 a b∉U:=λh=>bs (lI (lR (by simp[h])));have c0:R (op d0 a b)=0:=(by by_contra h;exact bs (lI (lI h)));have a0:∀q<k,¬x9 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (U5 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;exact lI rfl;exact lR (lI (lR (by simp[hx])))};{exact lR (lR hx)})
  have swap_xy:∀{t:ℕ} {d:O} {x y:ℕ} {V G1:I ℕ},k=t+1->R x≠0->R y≠0->x≠y->insert (op d0 a b) U=insert x (insert y V)->B8 R m tg t (insert (op d x y) V) G1->∃S1',Bi Z0 d x y (insert a (insert b U)) S1' /\
        B8 R m tg (t+1) S1' (if R a≠0/\R b≠0 then insert (j8 (R a) (R b) d0) G1 else G1):=by
    intro t d x y V G1 _ hx hy v e1 j;set o:=op d0 a b with ho;have nx:x≠o:=λe=>hx (e▸c0);have ny:y≠o:=λe=>hy (e▸c0)
    have c2:o∈V:=by
      have:o∈insert x (insert y V):=(by rw[<- e1];simp)
      simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
    have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o;{subst hz;simp[c4,Ne.symm nx,Ne.symm ny]}
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[CJ,hz,CM,CK,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
    refine ⟨insert a (insert b (insert (op d x y) (V.erase o))),⟨v,insert a (insert b (V.erase o)),?_,?_,U5 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
    {ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
    · refine .bi b1 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,<- ho,Finset.insert_erase c2])
      rw[this];exact j
  by_cases w:R a≠0/\R b≠0
  · simp only[iL w] at hG ⊢;set g0:=j8 (R a) (R b) d0;by_cases c1:G'=∅;{subst c1;have c:({g0}:I ℕ).min' hG=g0:=Finset.min'_singleton g0;refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,w.1,w.2,c.symm,⟨b1,U,rfl,rfl,U5 _ _ _⟩,?_⟩;have b0:({g0}:I ℕ).erase (({g0}:I ℕ).min' hG)=∅:=(by rw[c];simp);change B8 R m tg k (insert (op d0 a b) U) (({g0}:I ℕ).erase (({g0}:I ℕ).min' hG));rw[b0];exact hl}
    · have b2:G'.Nonempty:=Finset.nonempty_iff_ne_empty.2 c1;set g':=G'.min' b2;rcases Nat.lt_trichotomy g0 g' with c3|heq|hgt
      · have c:(insert g0 G').min' hG=g0:=by
          apply le_antisymm;{exact min'_le _ _ (by simp)};{exact Finset.le_min' _ _ _ λz hz=>(by rcases fI1 hz with rfl|hz;{exact le_rfl};{exact lTr (le_of_lt c3) (min'_le _ _ hz)})}
        have bh:g0∉G':=λhm=>by have:=min'_le G' g0 hm;omega
        refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,w.1,w.2,c.symm,⟨b1,U,rfl,rfl,U5 _ _ _⟩,?_⟩;rw[c,Finset.erase_insert bh];exact hl
      · exfalso;obtain ⟨t,d,x,y,S1,rfl,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=bj (fx a) (fx b) (fx x) (fx y) (heq.trans a2.symm)
        · have e1a:a=x:=r a x w.1 e1';have e2b:b=y:=r b y w.2 e2';subst e1a e2b;refine a0 t (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[<- e1] at this;exact lI (lR this)
        · have e1a:a=y:=r a y w.1 e1';have e2b:b=x:=r b x w.2 e2';subst e1a e2b;rw[r9 d0 b a] at j;refine a0 t (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[<- e1] at this;exact lI (lR this)
      · have c:(insert g0 G').min' hG=g':=by
          apply le_antisymm;{exact min'_le _ _ (fIo (Finset.min'_mem _ _))};{exact Finset.le_min' _ _ _ λz hz=>(by rcases fI1 hz with rfl|hz;{exact le_of_lt hgt};{exact min'_le _ _ hz})}
        obtain ⟨t,d,x,y,S1,hk,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy v e1 j;rw[iL w] at a1;have b0:(insert g0 G').erase ((insert g0 G').min' hG)=insert g0 (G'.erase g'):=(by rw[c,Finset.erase_insert_of_ne (ne_of_gt hgt)]);refine ⟨t+1,d,x,y,S1',by omega,hx,hy,a2.trans c.symm,ax,b0▸a1⟩
  {simp only[iR w] at hG ⊢;obtain ⟨t,d,x,y,S1,hk,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 hG;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy v e1 j;rw[iR w] at a1;exact ⟨t+1,d,x,y,S1',by omega,hx,hy,a2,ax,a1⟩}
end CoreTheory
section Packed
def pk:ℕ->(ℕ->ℕ)->ℕ
 | 0,_=>0
 | n+1,f=>(pk n (λj=>f (j+1)))*16+f 0
lemma A2{n:ℕ}{f g:ℕ->ℕ}(h:∀j<n,f j=g j):pk n f=pk n g:=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
  simp only[pk,h 0 (zero_lt_succ n)]
  congr 2;exact ih λj c=>h (j+1) (Nat.succ_lt_succ c)
lemma bz{n:ℕ}{f g:ℕ->ℕ}:pk n f+pk n g=pk n (λj=>f j+g j):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>simp only[pk];rw[<- ih (f:=λj=>f (j+1)) (g:=λj=>g (j+1))];omega
lemma V8{n:ℕ}{f g:ℕ->ℕ}(h:∀j<n,g j≤f j) :
  pk n f-pk n g=pk n (λj=>f j-g j):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
  have q:=h 0 (zero_lt_succ n);have h1:=ih (f:=λj=>f (j+1)) (g:=λj=>g (j+1)) (λj c=>h (j+1) (Nat.succ_lt_succ c))
  have e:pk n (λj=>g (j+1))≤pk n (λj=>f (j+1)):=by
   have:=bz (n:=n) (f:=λj=>g (j+1)) (g:=λj=>f (j+1)-g (j+1))
   have m:pk n (λj=>g (j+1)+(f (j+1)-g (j+1)))=pk n (λj=>f (j+1)):=A2 λj c=>by have:=h (j+1) (Nat.succ_lt_succ c);omega
   omega
  simp only[pk];omega
lemma Y0(q r i:ℕ)(j:r<16) :
   (q*16+r).testBit i=if i<4 then r.testBit i else q.testBit (i-4):=by
 by_cases h:i<4
 · rw[iL h,AX,AX]
   have h1:2^i*(2*2^(3-i))=16:=by
    have:i+(3-i)=3:=(by omega)
    calc 2^i*(2*2^(3-i))=2*(2^i*2^(3-i)):=(by ring)
    _=2*2^(i+(3-i)):=(by rw[<- Nat.pow_add])
    _=2*2^3:=(by rw[this])
    _=16:=(by decide)
   have c:(q*16+r)/2^i=2*(q*2^(3-i))+r/2^i:=(by rw[show q*16=2^i*(2*(q*2^(3-i))) by rw[<- h1];ring];exact mul_add_div (two_pow_pos i) _ _);rw[c,BG]
 {rw[iR h,AX,AX];have e:2^i=16*2^(i-4):=(by rw[show (16:ℕ)=2^4 by rfl,<- Nat.pow_add,show 4+(i-4)=i by omega]);rw[e,<- Nat.div_div_eq_div_mul];have c:(q*16+r)/16=q:=(by rw[Nat.mul_comm,mul_add_div (by omega),nDL j,BA]);rw[c]}
lemma m6{n:ℕ}{f:ℕ->ℕ}(hb:∀j<n,f j<16)(i:ℕ) :
  (pk n f).testBit i=if i/4<n then (f (i/4)).testBit (i %4) else false:=by
 induction n generalizing f i with
 | zero=>simp[pk]
 | succ n ih=>have v:=hb 0 (zero_lt_succ n);simp only[pk];rw[Y0 _ _ _ v];by_cases c:i<4;{have r:i/4=0:=nDL c;have h:i %4=i:=nML c;simp[c,r,h]};{rw[iR c,ih (λj t=>hb (j+1) (Nat.succ_lt_succ t)) (i-4)];have q:i/4=(i-4)/4+1:=(by omega);have e:i %4=(i-4) %4:=(by omega);rw[q,e];by_cases m:(i-4)/4<n<;>simp[m]}
lemma bx{n:ℕ}{f g:ℕ->ℕ}(c:∀j<n,f j<16)(h:∀j<n,g j<16) :
  pk n f&&&pk n g=pk n (λj=>f j&&&g j):=by
 apply tE;intro i;rw[AA,m6 c,m6 h,m6 (λj e=>lLT Nat.and_le_left (c j e))];split_ifs<;>simp
lemma Z2{k:ℕ}(c:k<4)(h:(8:ℕ).testBit k=true):k=3:=by
 have:∀j:Fin 4,(8:ℕ).testBit j.val=true->j.val=3:=(by decide)
 exact this ⟨k,c⟩ h
lemma J8{n:ℕ}{f:ℕ->ℕ}(c:∀j<n,f j<16) :
   (pk n f&&&pk n (λ_=>8)=pk n (λ_=>8))↔∀j<n,8≤f j:=by
 rw[bx c (λ_ _=>by omega)];constructor
 · intro h j r;have hb:=congrArg (fun x=>x.testBit (4*j+3)) h
   rw[m6 (λk q=>lLT Nat.and_le_left (c k q)),
    m6 (λ_ _=>by omega)] at hb
   have z:(4*j+3)/4=j:=(by omega);have e:(4*j+3) %4=3:=(by omega);rw[z,e,iL r,iL r] at hb;simp only[AA] at hb;have h8:(8:ℕ).testBit 3=true:=(by decide);rw[h8,CP] at hb;have m:=c j r;have v:(f j)/8 %2=1:=(by rw[AX] at hb;simpa using hb);omega
 · intro h;apply tE;intro i
   rw[m6 (λk q=>lLT Nat.and_le_left (c k q)),
    m6 (λ_ _=>by omega)]
   split_ifs with t;{rw[AA];have w:=h (i/4) t;have m:=c (i/4) t;cases e:(8:ℕ).testBit (i %4);{simp};{have h3:i %4=3:=Z2 (mod_lt _ (by omega)) e;rw[h3,CP];rw[AX];simp only[CL];omega}};{rfl}
end Packed
structure Shard where
 h1:ℕ
 h2:ℕ
 ph2:ℕ
 orc:J ℕ
structure WS where
 tt:ℕ
 tc:ℕ
 f:ℕ
 t:ℕ
 sp:ℕ
 c:ℕ
 r:ℕ
structure XS where
 w:WS
 x:ℕ
 y:ℕ
 xs:ℕ
structure H9 where
 a:J XS
 b:J XS
structure P2 where
 z1:ℕ
 z2:ℕ
structure J0 where
 ptm:ℕ
 pfm:ℕ
 w:ℕ
noncomputable section FastEval
def st(n:ℕ)(f:ℕ->O):O:=Nat.rec (motive:=λ_=>O) (f 0) (λm _=>f (Nat.succ m)) n
def bv{α:Type}(n:ℕ)(f:ℕ->α):α:=Nat.rec (motive:=λ_=>α) (f 0) (λm _=>f (Nat.succ m)) n
def hb(H k:ℕ):O:=beq (land (shiftRight H k) 1) 1
def r5(ra rb:ℕ)(d:O):ℕ:=rec (add (add (shiftLeft rb 5) (shiftLeft ra 1)) (rec 0 1 d)) (add (add (shiftLeft ra 5) (shiftLeft rb 1)) (rec 0 1 d)) (ble ra rb)
def af(n:ℕ)(chunk:ℕ)(e:J ℕ):J ℕ:=Nat.rec (motive:=λ_=>ℕ->J ℕ->J ℕ) (λ_ a=>a) (λ_ h c a=>rec (bv (land c 0x1fffffffffffffff) λw=>bv (shiftRight c 61) λc'=>rec (w::h c' a) a (beq w 0)) a (beq c 0)) n chunk e
def unpackOrc(chunks:J ℕ):J ℕ:=List.rec (motive:=λ_=>J ℕ) [] (λch _ c=>af 16 ch c) chunks
def Q6(cur:ℕ)(ws:J ℕ)(f:ℕ->J ℕ->O):O:=rec (f cur ws) (List.rec (motive:=λ_=>O) false (λw ws' _=>f w ws') ws) (beq cur 1)
def da(cur:ℕ)(ws:J ℕ)(k:O->ℕ->J ℕ->O):O:=Q6 cur ws λw ws'=>st (shiftRight w 1) λc'=>k (beq (land w 1) 1) c' ws'
def GC:ℕ:=25
def GS:ℕ:=26
def ja:ℕ:=52
def gz:ℕ:=104
def gy:ℕ:=208
def gu:ℕ:=416
def GAllX:ℕ:=0x400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001
def GAllY:ℕ:=0x1ffffff
def gv:ℕ:=0x7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff
def jb:ℕ:=0x800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000
def e5(u:ℕ):ℕ:=bv (lor u (shiftRight u gu)) λu=>bv (lor u (shiftRight u gy)) λu=>bv (lor u (shiftRight u gz)) λu=>bv (lor u (shiftRight u ja)) λu=>land (lor u (shiftRight u GS)) GAllY
def a9(u:ℕ):ℕ:=shiftRight (land (add u gv) jb) GC
def F8(c:ℕ)(v:J WS):ℕ->ℕ->P2:=List.rec (motive:=λ_=>ℕ->ℕ->P2) P2.mk (λw _ j e h=>bv (lor h (land e w.sp)) λz2'=>rec (bv (lor e w.sp) λz1'=>j z1' z2') ⟨c,c⟩ (beq z2' c)) v
def m0(o:ℕ)(v:J WS)(k:J XS->O):O:=List.rec (motive:=λ_=>(J XS->O)->O) (λk=>k []) (λw _ h k=>st (land w.sp o) λu=>rec (st (a9 u) λe=>st (Nat.mod e GAllY) λxc=>st (e5 u) λy=>h λc=>k (⟨w,xc,y,e⟩::c)) (h λc=>k (⟨w,0,0,0⟩::c)) (beq u 0)) v k
def L1(v:J WS)(k:J XS->O):O:=List.rec (motive:=λ_=>(J XS->O)->O) (λk=>k []) (λw _ e k=>e λc=>k (⟨w,0,0,0⟩::c)) v k
def ag(n:ℕ)(f:ℕ->ℕ):ℕ:=Nat.rec (motive:=λ_=>(ℕ->ℕ)->ℕ) (λf=>f 0) (λk _ f=>f (Nat.succ k)) n f
def m8(c:ℕ)(v:J WS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O)(k:J XS->O):O:=P2.rec (motive:=λ_=>O) (λe h=>rec (ret cur ws) (st (xor e h) λo=>rec (m0 o v k) (L1 v k) (beq o 0)) (beq e c)) (F8 c v 0 0)
def v9(a b:XS):O:=rec (rec true false (beq (land a.y b.y) 0)) false (beq (land a.x b.x) 0)
def cy(a b:XS):O:=rec (v9 a b) false (beq a.w.tt b.w.tt)
def B3(a:XS)(m:J XS):O:=List.rec (motive:=λ_=>O) false (λu _ c=>rec c true (v9 a u)) m
def e7(a:XS)(m:J XS):O:=List.rec (motive:=λ_=>O) false (λu _ c=>rec c true (cy a u)) m
def an(e:J XS):J XS->O:=List.rec (motive:=λ_=>J XS->O) (λ_=>false) (λa _ c m=>rec (rec (c (a::m)) true (B3 a m)) (c m) (beq a.x 0)) e
def B2(e:J XS):J XS->O:=List.rec (motive:=λ_=>J XS->O) (λ_=>false) (λa _ c m=>rec (rec (c (a::m)) true (e7 a m)) (c m) (beq a.x 0)) e
def b3(c e covSP:ℕ):O:=st c λc=>rec (st (mul c e) λR=>beq (land R covSP) R) true (beq c 0)
def g6(x y:J XS):J XS:=List.rec (motive:=λ_=>J XS) y (λe _ c=>e::c) x
def Z6(l:J XS):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λe _ c=>lor e.x c) l
def cv(l:J XS):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λe _ c=>lor e.y c) l
def P0(l:J XS):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λe _ c=>lor e.xs c) l
def n9(l:J XS):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λe _ c=>lor e.w.sp c) l
def m4(a c:ℕ)(h:J XS):J XS->O:=List.rec (motive:=λ_=>J XS->O) (λ_=>true) (λu _ e m=>rec (rec (rec (rec (e (u::m)) false (B3 u m)) (e m) (beq u.x 0)) (e m) (beq u.w.tt c)) (e m) (beq u.w.tt a)) h
def u7(a:ℕ)(h:J XS):J XS->J XS->(J XS->J XS->O)->O:=List.rec (motive:=λ_=>J XS->J XS->(J XS->J XS->O)->O) (λp r k=>k p r) (λe _ c p r k=>rec (c p (e::r) k) (c (e::p) r k) (beq e.w.tt a)) h
def D9(a c:ℕ)(j:J XS):J XS->J XS->(J XS->J XS->O)->O:=List.rec (motive:=λ_=>J XS->J XS->(J XS->J XS->O)->O) (λp r k=>k p r) (λe _ h p r k=>rec (rec (h p (e::r) k) (h (e::p) r k) (beq e.w.tt c)) (h (e::p) r k) (beq e.w.tt a)) j
def az(h:J XS):J XS->(J XS->O)->O:=List.rec (motive:=λ_=>J XS->(J XS->O)->O) (λc k=>k c) (λu _ e c k=>rec (e (u::c) k) (e c k) (beq u.x 0)) h
def c6(ett etc ef ex ey c:ℕ)(h:J XS):ℕ->ℕ->ℕ->ℕ:=List.rec (motive:=λ_=>ℕ->ℕ->ℕ->ℕ) (λfB fX fY=>ag (rec (lor fB (mul fX ef)) fB (beq fX 0)) λm=>ag (rec (lor m (mul GAllX fY)) m (beq fY 0)) λj=>rec (xor c (land c j)) c (beq j 0)) (λu _ e fB fX fY=>XS.rec (motive:=λ_=>ℕ) (λuw ux uy uxs=>rec (rec (rec (rec (rec 0 (e fB fX (lor fY uy)) (beq (land uy ey) 0)) (rec (e fB (lor fX uxs) fY) (e (lor fB (mul uxs uy)) fX fY) (beq (land uy ey) 0)) (beq (land ux ex) 0)) (e fB fX fY) (beq uw.tt ett)) (e fB fX fY) (beq (land uy ef) 0)) (e fB fX fY) (beq (land ux etc) 0)) u) h
def g4(ett etc ef c:ℕ)(e:J XS):ℕ->ℕ:=List.rec (motive:=λ_=>ℕ->ℕ) (λfB=>rec (xor c (land c fB)) c (beq fB 0)) (λu _ h fB=>XS.rec (motive:=λ_=>ℕ) (λuw ux uy uxs=>rec (rec (rec (h (lor fB (mul uxs uy))) (h fB) (beq uw.tt ett)) (h fB) (beq (land uy ef) 0)) (h fB) (beq (land ux etc) 0)) u) e
def s8(c:J XS):ℕ->ℕ:=List.rec (motive:=λ_=>ℕ->ℕ) (λr=>r) (λe _ j r=>rec (ag (xor r (land r e.w.sp)) λh=>j h) 0 (beq r 0)) c
def b5(h j:J XS):ℕ->ℕ:=List.rec (motive:=λ_=>ℕ->ℕ) (λr=>r) (λe _ q r=>rec (XS.rec (motive:=λ_=>ℕ) (λew ex ey _=>ag (land r ew.sp) λc=>rec (ag (rec (c6 ew.tt ew.tc ew.f ex ey c h 0 0 0) (g4 ew.tt ew.tc ew.f c h 0) (Bool.and (beq ex 0) (beq ey 0))) λm=>ag (xor r m) λt=>q t) (q r) (beq c 0)) e) 0 (beq r 0)) j
def D7(e c:J XS)(r:ℕ)(k:ℕ->O):O:=az e [] λd=>List.rec (motive:=λ_=>O) (st (s8 c r) k) (λ_ _ _=>st (b5 d c r) k) d
def j0(c poss1 poss2:J XS)(r:ℕ)(k:ℕ->O):O:=az c [] λd=>List.rec (motive:=λ_=>O) (st (s8 poss2 (s8 poss1 r)) k) (λ_ _ _=>st (b5 d poss2 (b5 d poss1 r)) k) d
def p5(m:ℕ)(h:J XS)(k:ℕ->ℕ->J (XS×ℕ)->O) : ℕ->ℕ->J (XS×ℕ)->O:=List.rec (motive:=λ_=>ℕ->ℕ->J (XS×ℕ)->O) k (λe _ v t x j=>st (land m e.w.sp) λc=>rec (st (lor x (land t c)) λq=>st (lor t c) λr=>v r q ((e,c)::j)) (v t x ((e,0)::j)) (beq c 0)) h
def g5(j:J XS)(t:ℕ)(q:J XS)(k:ℕ->ℕ->J (XS×ℕ)->O) : ℕ->ℕ->J (XS×ℕ)->O:=List.rec (motive:=λ_=>ℕ->ℕ->J (XS×ℕ)->O) k (λe _ v r x m=>XS.rec (motive:=λ_=>O) (λew ex ey _=>st (land t ew.sp) λc=>rec (st (rec (c6 ew.tt ew.tc ew.f ex ey c j 0 0 0) (g4 ew.tt ew.tc ew.f c j 0) (Bool.and (beq ex 0) (beq ey 0))) λh=>rec (st (lor x (land r h)) λw=>st (lor r h) λz=>v z w ((e,h)::m)) (v r x ((e,0)::m)) (beq h 0)) (v r x ((e,0)::m)) (beq c 0)) e) q
def dx(h:J XS)(e:ℕ)(c:J XS)(k:ℕ->ℕ->J (XS×ℕ)->O)(q m:ℕ)(j:J (XS×ℕ)):O:=az h [] λd=>List.rec (motive:=λ_=>O) (p5 e c k q m j) (λ_ _ _=>g5 d e c k q m j) d
def F6(uq:ℕ)(es:J (XS×ℕ))(k:J XS->O->O):J XS->O->O:=List.rec (motive:=λ_=>J XS->O->O) k (λp _ e c ch=>st (land p.2 uq) λu=>rec (st (a9 u) λrm=>st (lor p.1.x (Nat.mod rm GAllY)) λnx=>st (lor p.1.y (e5 u)) λny=>rec (st (lor p.1.xs rm) λnxs=>e (⟨p.1.w,nx,ny,nxs⟩::c) true) (rec (st (lor p.1.xs rm) λnxs=>e (⟨p.1.w,nx,ny,nxs⟩::c) true) (e (p.1::c) ch) (beq ny p.1.y)) (beq nx p.1.x)) (e (p.1::c) ch) (beq u 0)) es
def z9(h e:ℕ):ℕ->J XS->O:=Nat.rec (motive:=λ_=>J XS->O) (λc=>rec (st (xor h (land h e)) λj=>rec (D7 c c j λu=>Bool.not (beq u 0)) false (beq j 0)) true (B2 c [])) (λ_ q c=>rec (st (xor h (land h e)) λj=>rec (dx c j c (λm r es=>rec true (st (xor m r) λuq=>rec (F6 uq es (λndef ch=>rec false (q ndef) ch) [] false) false (beq uq 0)) (beq m j)) 0 0 []) false (beq j 0)) true (B2 c []))
def z4(cov Xh j:ℕ)(c:J XS) : J XS->J XS->O->(J XS->J XS->O->O)->O:=List.rec (motive:=λ_=>J XS->J XS->O->(J XS->J XS->O->O)->O) (λfr d0 ch k=>k fr d0 ch) (λe _ h fr d0 ch k=>rec (rec (h fr (e::d0) true k) (h (e::fr) d0 ch k) (b3 (lor Xh e.xs) (lor j e.y) cov)) (h (e::fr) d0 ch k) (beq e.x 0)) c
def M8(uq:ℕ)(es:J (XS×ℕ))(k:J XS->ℕ->ℕ->O->O) : J XS->ℕ->ℕ->O->O:=List.rec (motive:=λ_=>J XS->ℕ->ℕ->O->O) k (λp _ m e h q ch=>st (land p.2 uq) λu=>rec (st (a9 u) λrm=>st (lor p.1.x (Nat.mod rm GAllY)) λnx=>st (lor p.1.y (e5 u)) λny=>rec (st (lor p.1.xs rm) λnxs=>st (lor h rm) λc=>st (lor q ny) λj=>m (⟨p.1.w,nx,ny,nxs⟩::e) c j true) (rec (st (lor p.1.xs rm) λnxs=>st (lor h rm) λc=>st (lor q ny) λj=>m (⟨p.1.w,nx,ny,nxs⟩::e) c j true) (m (p.1::e) h q ch) (beq ny p.1.y)) (beq nx p.1.x)) (m (p.1::e) h q ch) (beq u 0)) es
def J4(z v:ℕ)(es0:J (XS×ℕ))(k:J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) : J (XS×ℕ)->J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O:=List.rec (motive:=λ_=>J (XS×ℕ)->J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) (λ_ fr d0 e m q c ch=>k fr d0 e m q c ch) (λh _ ih esH fr d0 e m q c ch=>List.rec (motive:=λ_=>O) false (λpH tH _=>st (land h.2 z) λu0=>st (land pH.2 v) λt=>rec (rec true (st (a9 u0) λrm=>st (lor h.1.x (Nat.mod rm GAllY)) λnx=>st (lor h.1.y (e5 u0)) λny=>st (lor h.1.xs rm) λnxs=>ih tH fr (⟨h.1.w,nx,ny,nxs⟩::d0) e m q c true) (beq t 0)) (rec (st (a9 t) λrm=>st (lor h.1.x (Nat.mod rm GAllY)) λnx=>st (lor h.1.y (e5 t)) λny=>st (lor h.1.xs rm) λnxs=>st (lor m nxs) λr=>st (lor q ny) λa0=>st (lor c h.1.w.sp) λj=>ih tH fr d0 (⟨h.1.w,nx,ny,nxs⟩::e) r a0 j true) (ih tH (h.1::fr) d0 e m q c ch) (beq t 0)) (beq u0 0)) esH) es0
def B9 (b2 j:ℕ)
  (go:J XS->J XS->J XS->ℕ->ℕ->ℕ->O)
  (fr d0 w:J XS) (b1 Yh h:ℕ) (a2:O):O:=
 rec
  (rec
   (st (lor j (lor h (n9 fr))) λbs=>
    rec true
     (z4 bs b1 Yh fr [] d0 false λr x e0=>
      rec
       (st (xor b2 (land b2 j)) λc=>
        rec
         (rec
          (j0 x x r c λu0=>
           j0 w w r c λuH=>
             rec true
               (st (lor b1 (a9 u0)) λe=>
                st (lor Yh (e5 u0)) λa1=>
                  rec
                    (Bool.not (beq (land (mul e a1) uH) 0))
                    false (beq e 0))
               (beq (land u0 uH) 0))
          (az x [] λc5=>
           az w [] λc3=>
           let run0 (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O):O:=
             List.rec (motive:=λ_=>O)
               (p5 c x (λcd cb v=>p5 c r (λa0 b0 q=>k a0 b0 v q) cd cb []) 0 0 [])
               (λ_ _ _=>g5 c5 c x (λcd cb v=>g5 c5 c r (λa0 b0 q=>k a0 b0 v q) cd cb []) 0 0 [])
               c5
           let runH (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O):O:=
             List.rec (motive:=λ_=>O)
               (p5 c w (λcc ca t=>p5 c r (λz ax m=>k z ax t m) cc ca []) 0 0 [])
               (λ_ _ _=>g5 c3 c w (λcc ca t=>g5 c3 c r (λz ax m=>k z ax t m) cc ca []) 0 0 [])
               c3
           run0 λa0 b0 v q=>
             runH λz ax t m=>
               st (xor c a0) λu0=>
               st (xor c z) λuH=>
                 rec true
                   (st (lor b1 (a9 u0)) λe=>
                    st (lor Yh (e5 u0)) λa1=>
                      rec
                       (st (land uH (xor a0 b0)) λc2=>
                        st (land u0 (xor z ax)) λc1=>
                          let c0:=Bool.or (Bool.not (beq e b1)) (Bool.not (beq a1 Yh))
                          rec
                           (F6 c2 v (λdm e3=>
                            M8 c1 t (λd1 cx ea e2=>
                             J4 c2 c1 q (λd2 cm ch cs e4 bh e1=>
                              rec false
                               (go d2 cm ch cs e4 bh) e1)
                              m [] dm d1 cx ea h e2)
                             [] e a1 e3)
                            [] c0)
                           (rec false
                            (go r x w e a1 h) c0)
                           (Bool.and (beq c2 0) (beq c1 0)))
                       true
                       (rec
                         (Bool.not (beq (land (mul e a1) uH) 0))
                         false (beq e 0)))
                   (beq (land u0 uH) 0))
          a2)
         false (beq c 0))
       (rec
        (st (lor j (lor h (n9 r))) λc4=>
         rec true
          (rec
            (st (xor b2 (land b2 j)) λc=>
              rec
                (j0 x x r c λu0=>
                 j0 w w r c λuH=>
                   rec true
                     (st (lor b1 (a9 u0)) λe=>
                      st (lor Yh (e5 u0)) λa1=>
                       rec
                         (Bool.not (beq (land (mul e a1) uH) 0))
                         false (beq e 0))
                     (beq (land u0 uH) 0))
                false (beq c 0))
            (go r x w b1 Yh h) a2)
          (b3 b1 Yh c4))
        true (B2 x []))
       e0)
     (b3 b1 Yh bs))
   true (B2 w []))
  true (B2 d0 [])
def V2(h e:ℕ):ℕ->J XS->J XS->J XS->ℕ->ℕ->ℕ->O:=Nat.rec (motive:=λ_=>J XS->J XS->J XS->ℕ->ℕ->ℕ->O) (λfr d0 j m q c=>B9 h e (λ_ _ _ _ _ _=>false) fr d0 j m q c false) (λ_ r fr d0 j m q c=>B9 h e r fr d0 j m q c true)
def z3(onOdd:O)(k:J H9->O)(f:XS)(h:J H9):J XS->J XS->J H9->O:=List.rec (motive:=λ_=>J XS->J XS->J H9->O) (λa b r=>k (⟨a,b⟩::r)) (λc _ e a b r=>rec (rec (e a b (c::r)) (e (g6 c.a a) (g6 c.b b) r) (B3 f c.b)) (rec (e (g6 c.b a) (g6 c.a b) r) onOdd (B3 f c.b)) (B3 f c.a)) h
def w5(j:J XS):J XS->(J XS->O)->O:=List.rec (motive:=λ_=>J XS->(J XS->O)->O) (λc k=>k c) (λe _ h c k=>rec (h c k) (h (e::c) k) (beq e.x 0)) j
def s9(j:J H9):J XS->J H9->(J XS->J H9->O)->O:=List.rec (motive:=λ_=>J XS->J H9->(J XS->J H9->O)->O) (λfree e k=>k free e) (λc _ h free e k=>List.rec (motive:=λ_=>O) (h (g6 c.a free) e k) (λ_ _ _=>h free (c::e) k) c.b) j
def g3(e:J H9)(F:ℕ->ℕ->O):O:=
 match e with
 | []=>F 1 1
 | [c]=>
  match c.a,c.b with
  | [a0],[b0]=>F a0.w.tt b0.w.tt
  | [a0],_::_::_=>F a0.w.tt 0
  | _::_::_,[b0]=>F b0.w.tt 0
  | _,_=>F 0 0
 | _::_::_=>F 0 0
def y4(j c m:ℕ)(h:J XS)(t:J H9) : ℕ->ℕ->ℕ->J XS->J XS->O:=List.rec (motive:=λ_=>ℕ->ℕ->ℕ->J XS->J XS->O) (λxs1 q sp1 e d0=>V2 j c m h d0 e xs1 q sp1) (λcm _ r xs1 q sp1 e d0=>rec false (st (lor xs1 (P0 cm.b)) λxs1B=>st (lor q (cv cm.b)) λy1B=>st (lor sp1 (n9 cm.b)) λsp1B=>r xs1B y1B sp1B (g6 cm.b e) (g6 cm.a d0)) (st (lor xs1 (P0 cm.a)) λxs1A=>st (lor q (cv cm.a)) λy1A=>st (lor sp1 (n9 cm.a)) λsp1A=>r xs1A y1A sp1A (g6 cm.a e) (g6 cm.b d0))) t
def A0(h c j:ℕ)(q:J XS):J XS->J H9->O:=List.rec (motive:=λ_=>J H9->O) (λm=>w5 q [] λr=>s9 m r [] λe v=>y4 h c j e v 0 0 0 [] []) (λf _ t m=>rec (z3 true t f m [f] [] []) (t m) (beq f.x 0))
def A1(h j:ℕ)(prom e:J XS):O:=st (n9 prom) λc=>A0 h c j e e []
def g1(c e t:ℕ):O:=rec (rec (beq t e) true (beq t c)) true (beq c 1)
def n7(F:ℕ->ℕ->O)(onOdd:O):J XS->J H9->O:=List.rec (motive:=λ_=>J H9->O) (λc=>s9 c [] [] λ_ h=>g3 h F) (λf _ e c=>rec (z3 onOdd e f c [f] [] []) (e c) (beq f.x 0))
def dz(m:J XS):O:=List.rec (motive:=λ_=>O) false (λf t c=>List.rec (motive:=λ_=>O) false (λ_ _ _=>rec c true (B3 f t)) t) m
def G7(f:XS)(m:J XS):(J XS->O)->O:=List.rec (motive:=λ_=>(J XS->O)->O) (λk=>k []) (λe _ c k=>rec (c k) (c (λr=>k (e::r))) (v9 f e)) m
def bg(m:J XS):O:=List.rec (motive:=λ_=>O) false (λf t e=>List.rec (motive:=λ_=>O) false (λ_ c _=>List.rec (motive:=λ_=>O) false (λ_ _ _=>rec e true (G7 f t dz)) c) t) m
def bf(m:J XS):O:=List.rec (motive:=λ_=>O) false (λf t e=>List.rec (motive:=λ_=>O) false (λ_ c _=>List.rec (motive:=λ_=>O) false (λ_ t2 _=>List.rec (motive:=λ_=>O) false (λ_ _ _=>rec e true (G7 f t bg)) t2) c) t) m
def m9(all h:J XS):(J XS->J XS->O)->O:=List.rec (motive:=λ_=>(J XS->J XS->O)->O) (λk=>k [] []) (λe _ c k=>rec (rec (c λjs fr=>k js (e::fr)) (c λjs fr=>k (e::js) fr) (e7 e all)) (c λjs fr=>k js (e::fr)) (beq e.x 0)) h
def N7(c:ℕ)(js:J XS):(J (XS×ℕ)->ℕ->O)->O:=List.rec (motive:=λ_=>(J (XS×ℕ)->ℕ->O)->O) (λk=>k [] c) (λa _ h k=>h λe s=>st (lor s a.w.sp) λs'=>k ((a,s)::e) s') js
def E2(w j t y1 h z:ℕ)(c1 c2 m:J XS) : J XS->J XS->J XS->J XS->(J XS->J XS->J XS->J XS->O)->O:=List.rec (motive:=λ_=>J XS->J XS->J XS->J XS->(J XS->J XS->J XS->J XS->O)->O) (λd0 r q c k=>k d0 r q c) (λe _ v d0 r q c k=>rec (rec (rec (v (e::d0) r q c k) (v d0 r (e::q) (e::c) k) (rec false (rec (b3 (lor h e.xs) (lor z e.y) j) true (beq h 0)) (Bool.not (e7 e c2)))) (rec (v d0 (e::r) q (e::c) k) (v d0 (e::r) (e::q) (e::c) k) (rec false (rec (b3 (lor h e.xs) (lor z e.y) j) true (beq h 0)) (Bool.not (e7 e c2)))) (rec false (rec (b3 (lor t e.xs) (lor y1 e.y) w) true (beq t 0)) (Bool.not (e7 e c1)))) (v d0 (e::r) (e::q) (e::c) k) (beq e.x 0)) m
def F5(c:ℕ)(r:J XS)(t:ℕ)(c0 c1:J XS)(q z h:ℕ)(c2:J XS)(m x e:ℕ):O:=st (lor h t) λcov1_0=>st (lor cov1_0 e) λcov2_0=>E2 cov1_0 cov2_0 q z m x c1 c2 r c0 [] [] [] λd0 f1 f2 a0=>rec (st (lor h (n9 f1)) λj=>rec true (st (lor j (lor e (n9 f2))) λv=>rec true (j0 d0 d0 a0 c λu0=>j0 c1 c1 f1 c λw=>j0 c2 c2 f2 c λu2=>rec true (st (land u0 u2) λm1=>st (lor q (a9 m1)) λnx1=>st (lor z (e5 m1)) λny1=>rec (st (land u0 w) λm2=>st (lor m (a9 m2)) λnx2=>st (lor x (e5 m2)) λny2=>rec (Bool.not (beq (land (mul nx2 ny2) (land w u2)) 0)) false (beq nx2 0)) true (rec (Bool.not (beq (land (mul nx1 ny1) w) 0)) false (beq nx1 0))) (beq (land (land u0 w) u2) 0)) (b3 m x v)) (b3 q z j)) true (B2 d0 [])
def z8(a1:ℕ)(t:J XS)(v:ℕ)(a0:J (XS×ℕ)) : J XS->J XS->ℕ->ℕ->ℕ->J XS->ℕ->ℕ->ℕ->O:=List.rec (motive:=λ_=>J XS->J XS->ℕ->ℕ->ℕ->J XS->ℕ->ℕ->ℕ->O) (λc0 c1 q x e z m r c=>F5 a1 t v c0 c1 q x e z m r c) (λp _ ih c0 c1 q x e z m r c=>Prod.rec (motive:=λ_=>O) (λa suff=>rec false (rec false (rec (st (lor m a.xs) λnx2=>st (lor r a.y) λny2=>st (lor c a.w.sp) λnc2=>st (lor e (lor nc2 suff)) λh=>rec true (ih c0 c1 q x e (a::z) nx2 ny2 nc2) (b3 nx2 ny2 h)) true (e7 a z)) (rec (st (lor q a.xs) λnx1=>st (lor x a.y) λny1=>st (lor e a.w.sp) λnc1=>st (lor nc1 suff) λj=>rec true (st (lor j c) λh=>rec true (ih c0 (a::c1) nx1 ny1 nc1 z m r c) (b3 m r h)) (b3 nx1 ny1 j)) true (e7 a c1))) (rec (st (lor e suff) λj=>rec true (st (lor j c) λh=>rec true (ih (a::c0) c1 q x e z m r c) (b3 m r h)) (b3 q x j)) true (e7 a c0))) p) a0
def v3(h:ℕ)(j:J XS):O:=rec (m9 j j λjs c=>st (n9 c) λe=>N7 e js λjobsWithSuff _=>z8 h c e jobsWithSuff [] [] 0 0 0 [] 0 0 0) true (bf j)
def B1(c m:ℕ)(e n:ℕ)(q:J XS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O)(F:ℕ->ℕ->ℕ->ℕ->J ℕ->O):O:=rec (rec (rec (F 0 1 1 cur ws) (da cur ws λkill j h=>rec (F 0 1 1 j h) (rec false (ret j h) (v3 c q)) kill) (beq (add n 2) e)) (da cur ws λkill j h=>rec (n7 (λr t=>F (rec 0 1 (beq r 0)) r t j h) (ret j h) q []) (rec false (ret j h) (A1 c m [] q)) kill) (beq (add n 1) e)) (rec (da cur ws λkill j h=>rec (F 0 1 1 j h) (rec false (ret j h) (z9 c 0 m q)) kill) (ret cur ws) (an q [])) (beq n e)
def r7(c uf:ℕ)(v:J WS):O:=List.rec (motive:=λ_=>O) false (λw _ e=>rec e (rec e true (beq (land uf w.f) uf)) (beq (land c w.tc) c)) v
def A8(h uf q m j:ℕ)(P:J J0)(k:ℕ->ℕ->O):ℕ->ℕ->O:=List.rec (motive:=λ_=>ℕ->ℕ->O) k (λe _ c gc fm=>J0.rec (motive:=λ_=>O) (λptm pfm w=>rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m pfm) 0)) (c gc (add fm w)) (beq (land q pfm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def D5(h uf q m j:ℕ)(P:J J0)(k:ℕ->ℕ->O):ℕ->ℕ->O:=List.rec (motive:=λ_=>ℕ->ℕ->O) k (λe _ c gc fm=>J0.rec (motive:=λ_=>O) (λptm pfm w=>rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m ptm) 0)) (c gc (add fm w)) (beq (land q ptm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def cr(ls a b s:ℕ):O:=rec (rec (rec (ble (Nat.succ ls) s) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def Q7(x:ℕ)(v:J WS):(J WS->O)->O:=List.rec (motive:=λ_=>(J WS->O)->O) (λh=>h []) (λw _ c h=>rec (c (λr=>h (w::r))) (c h) (beq w.tt x)) v
def dp(x y:ℕ)(v:J WS):(J WS->O)->O:=List.rec (motive:=λ_=>(J WS->O)->O) (λh=>h []) (λw _ c h=>rec (rec (c (λr=>h (w::r))) (c h) (beq w.tt y)) (c h) (beq w.tt x)) v
def dr(o:WS)(v:J WS)(onDup:O):(J WS->O)->O:=List.rec (motive:=λ_=>(J WS->O)->O) (λh=>h [o]) (λw t c h=>rec (c (λr=>h (w::r))) (rec (h (o::w::t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)) v
def J7(tt j uf:ℕ)(a c:WS)(e:O)(gc:ℕ)(v:J WS)(onDup:O)(h:J WS->O):O:=st (rec (land a.t c.t) (lor a.t c.t) e) λut=>st (mul ut uf) λsp=>dr ⟨tt,j,uf,ut,sp,gc,0⟩ v onDup h
def w9(e h:ℕ)(prom j:J XS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O)(go:ℕ->J ℕ->O):O:=da cur ws λkill q m=>rec (go q m) (st (n9 prom) λc=>rec false (ret q m) (z9 e c h j)) kill
def w7(c e:ℕ)(prom h:J XS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O)(go:ℕ->J ℕ->O):O:=da cur ws λkill m j=>rec (go m j) (rec false (ret m j) (A1 c e prom h)) kill
def P6(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h j g e n z x y a c':ℕ)(t:J XS)(mk:O->(J WS->O)->O)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (k cur ws) (st (Nat.sub (Nat.sub z x) y) λzn=>rec (k cur ws) (rec (rec (mk (k cur ws) (λq=>f zn q cur ws k)) (D9 a c' t [] [] λpr1 pr2=>w7 h j pr1 pr2 cur ws k λr m=>mk (k r m) (λq=>f zn q r m k)) (beq (add n 2) e)) (rec (k cur ws) (D9 a c' t [] [] λpr1 pr2=>w9 h j pr1 pr2 cur ws k λr m=>mk (k r m) (λq=>f zn q r m k)) (m4 a c' t [])) (beq (Nat.succ n) e)) (beq (land zn g) g)) (ble (Nat.succ n) e)
def L3(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h j g e n v1 x z y a c':ℕ)(oa:O)(w:J XS)(mk:O->(J WS->O)->O)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (k cur ws) (st (Nat.sub z y) λzn=>rec (k cur ws) (rec (rec (mk (k cur ws) (λr=>Q7 a r (λq=>f zn q cur ws k))) (u7 c' w [] [] λpr1 pr2=>w7 h j pr1 pr2 cur ws k λt m=>mk (k t m) (λr=>Q7 a r (λq=>f zn q t m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (u7 c' w [] [] λpr1 pr2=>w9 h j pr1 pr2 cur ws k λt m=>mk (k t m) (λr=>Q7 a r (λq=>f zn q t m k))) (g1 v1 x c')) (beq n e)) (beq (land zn g) g)) oa
def L4(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h j g e n v1 v2 z x a c':ℕ)(oc:O)(w:J XS)(mk:O->(J WS->O)->O)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (k cur ws) (st (Nat.sub z x) λzn=>rec (k cur ws) (rec (rec (mk (k cur ws) (λr=>Q7 c' r (λq=>f zn q cur ws k))) (u7 a w [] [] λpr1 pr2=>w7 h j pr1 pr2 cur ws k λt m=>mk (k t m) (λr=>Q7 c' r (λq=>f zn q t m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (u7 a w [] [] λpr1 pr2=>w9 h j pr1 pr2 cur ws k λt m=>mk (k t m) (λr=>Q7 c' r (λq=>f zn q t m k))) (g1 v1 v2 a)) (beq n e)) (beq (land zn g) g)) oc
def k8(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h j g e n r q z x y a c':ℕ)(v t:O)(m:J XS)(mk:O->(J WS->O)->O)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (k cur ws) (L4 f h j g e n r q z x a c' t m mk (L3 f h j g e n r q z y a c' v m mk (P6 f h j g e n z x y a c' m mk k)) cur ws) (ble n e)
def L2(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(z a c':ℕ)(j h:O)(mk:O->(J WS->O)->O)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (nxt cur ws) (rec (nxt cur ws) (mk (nxt cur ws) (λr=>dp a c' r (λe=>f z e cur ws nxt))) h) j
def Q8(f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h j g e n v t z x y a c':ℕ)(q m:O)(r:J XS)(mk:O->(J WS->O)->O)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=L2 f z a c' q m mk (k8 f h j g e n v t z x y a c' q m r mk k) cur ws
def M4 (r t:ℕ) (P:J J0) (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n v1 v2 z:ℕ) (v:J WS) (xs:J XS)
  (a c:WS) (oa oc h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:=
 st tt λtt=>
  rec
   (rec
    (st (rec (lor a.f c.f) (land a.f c.f) h) λuf=>
     rec
      (st (rec (land a.tc c.tc) (lor a.tc c.tc) h) λj=>
       rec
        (rec
         (st (lor a.c c.c) λw=>
          let cont:=λgc fm0=>
           st gc λgc=>
           st (Nat.sub (Nat.sub (add z (add a.c c.c)) fm0) gc) λx=>
             rec (k cur ws)
              (Q8 f r t g e n v1 v2 x a.c c.c a.tt c.tt oa oc xs (J7 tt j uf a c h gc v) cur ws k)
              (beq (land x g) g)
          rec
           (st (land a.f c.f) λq=>
            A8 j uf (xor c.f q) (xor a.f q) w P cont 0 0)
           (st (land a.tc c.tc) λm=>
            D5 j uf (xor c.tc m) (xor a.tc m) w P cont 0 0)
           h)
         (k cur ws) (r7 j uf v))
        (k cur ws) (beq j 0))
      (k cur ws) (beq uf 0))
    (k cur ws) (beq tt c.tt))
   (k cur ws) (beq tt a.tt)
def W7(j m:ℕ)(P:J J0)(ls:ℕ)(f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(g e n t r z:ℕ)(v:J WS)(q:J XS)(a c:WS)(x w h:O)(tt cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=st tt λtt=>rec (k cur ws) (M4 j m P (f tt) g e n t r z v q a c x w h tt cur ws k) (cr ls a.tt c.tt tt)
def W6(j m:ℕ)(P:J J0)(f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(g e n t r z:ℕ)(v:J WS)(q:J XS)(a c:WS)(x w h:O)(tt cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=st tt λtt=>M4 j m P (f tt) g e n t r z v q a c x w h tt cur ws k
abbrev B0:=WS->WS->O->O->O->ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O
abbrev x7:=ℕ->B0
def A4(h:B0)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=rec (k j e) (rec (k j e) (h a c true true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (beq (land ya c.f) ya)
def v0(h:B0)(a c:WS)(xa xc:ℕ)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (nxt cur ws) (rec (nxt cur ws) (h a c true true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (beq (land xa c.tc) xa)
def N4(h:B0)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>v0 h a c xa xc (A4 h a c ya yc k) cur ws) cx) ax
def A3(h:B0)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=rec (rec (k j e) (h a c false true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (h a c true (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k) (beq (land ya c.f) ya)
def u9(h:B0)(a c:WS)(xa xc:ℕ)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (rec (nxt cur ws) (h a c false true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (h a c true (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (beq (land xa c.tc) xa)
def N3(h:B0)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>u9 h a c xa xc (A3 h a c ya yc k) cur ws) cx) ax
def W0(h:B0)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=h a c (beq (land ya c.f) ya) (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k
def N2(h:B0)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>h a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws (W0 h a c ya yc k)) cx) ax
def C9(lb H:ℕ)(h:x7)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=st (r5 a.r c.r true) λgk=>rec (k j e) (rec (k j e) (A4 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K2(lb H:ℕ)(h:x7)(a c:WS)(xa xc:ℕ)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=st (r5 a.r c.r false) λgk=>rec (nxt cur ws) (rec (nxt cur ws) (v0 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def D0(lb H:ℕ)(h:x7)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>K2 lb H h a c xa xc (C9 lb H h a c ya yc k) cur ws) cx) ax
def C7(lb H:ℕ)(h:x7)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=st (r5 a.r c.r true) λgk=>rec (k j e) (rec (k j e) (A3 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K1(lb H:ℕ)(h:x7)(a c:WS)(xa xc:ℕ)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=st (r5 a.r c.r false) λgk=>rec (nxt cur ws) (rec (nxt cur ws) (u9 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def C8(lb H:ℕ)(h:x7)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>K1 lb H h a c xa xc (C7 lb H h a c ya yc k) cur ws) cx) ax
def C5(lb H:ℕ)(h:x7)(a c:WS)(ya yc:ℕ)(k:ℕ->J ℕ->O)(j:ℕ)(e:J ℕ):O:=st (r5 a.r c.r true) λgk=>rec (k j e) (rec (k j e) (W0 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K0(lb H:ℕ)(h:x7)(a c:WS)(xa xc:ℕ)(nxt:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=st (r5 a.r c.r false) λgk=>rec (nxt cur ws) (rec (nxt cur ws) (h (Nat.succ gk) a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (hb H gk)) (ble lb gk)
def C6(lb H:ℕ)(h:x7)(ax cx:XS)(cur:ℕ)(ws:J ℕ)(k:ℕ->J ℕ->O):O:=XS.rec (motive:=λ_=>O) (λa xa ya _=>XS.rec (motive:=λ_=>O) (λc xc yc _=>K0 lb H h a c xa xc (C5 lb H h a c ya yc k) cur ws) cx) ax
def aj(p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(e:J XS)(k:ℕ->J ℕ->O):ℕ->J ℕ->O:=List.rec (motive:=λ_=>ℕ->J ℕ->O) k (λc _ jh cur ws=>p c cur ws jh) e
def Z5(h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(c:J XS)(k:ℕ->J ℕ->O):ℕ->J ℕ->O:=List.rec (motive:=λ_=>ℕ->J ℕ->O) k (λa r e cur ws=>aj (h a) r e cur ws) c
def ge(e:J XS):J XS:=List.rec (motive:=λ_=>J XS) [] (λa _ c=>rec (a::c) c (beq a.w.r 0)) e
def F7(e:J XS):(J XS->J XS->O)->O:=List.rec (motive:=λ_=>(J XS->J XS->O)->O) (λk=>k [] []) (λa _ c k=>rec (c λr s=>k r (a::s)) (c λr s=>k (a::r) s) (beq a.w.r 0)) e
def E0(h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(e:J XS)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=F7 e λr s=>Z5 h r (λq j=>aj (λa c w m=>aj (h a) s m c w) r k q j) cur ws
def N9(h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(c:J XS)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=Z5 h (ge c) k cur ws
def C3(h:B0)(e n:ℕ)(c:J XS)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (E0 (N4 h) c k cur ws) (rec (E0 (N3 h) c k cur ws) (E0 (N2 h) c k cur ws) (ble (Nat.succ n) e)) (ble n e)
def y9(c h:ℕ)(P:J J0)(ls0:ℕ)(f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(g e n q m z:ℕ)(v:J WS)(j:J XS)(k:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (C3 (W7 c h P ls0 f g e n q m z v j) e n j k cur ws) (C3 (W6 c h P f g e n q m z v j) e n j k cur ws) (beq ls0 0)
def v8 (c j:ℕ) (P:J J0) (lb H:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)
  (g e n r q z:ℕ) (v:J WS) (m:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:=
 let h:=λnl=>M4 c j P (f nl) g e n r q z v m
 rec (N9 (D0 lb H h) m k cur ws)
  (rec (N9 (C8 lb H h) m k cur ws) (N9 (C6 lb H h) m k cur ws) (ble (Nat.succ n) e))
  (ble n e)
def E9(v:J WS):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λ_ _ c=>Nat.succ c) v
def H3(j c h:ℕ)(P:J J0)(g:ℕ)(m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:=Nat.rec (motive:=λ_=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (λ_ _ _ _ _ _ _=>false) (λ_ ih k ls0 z v cur ws ret=>st (E9 v) λn=>rec (m8 j v cur ws ret λq=>B1 c h (Nat.succ k) n q cur ws ret λy w t c1 r=>st (Nat.sub k 1) λx=>st (Nat.sub k y) λe=>y9 c h P ls0 (ih x) g e n w t z v q ret c1 r) false (ble n 1)) m
def K5(j c h:ℕ)(P:J J0)(g K:ℕ)(m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:=Nat.rec (motive:=λ_=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (λ_ _ _ _ _ _ _=>false) (λ_ ih k lb z v cur ws ret=>st (E9 v) λn=>rec (m8 j v cur ws ret λq=>B1 c h (Nat.succ k) n q cur ws ret λy t r c1 x=>st (Nat.sub k 1) λw=>st (Nat.sub k y) λe=>v8 c h P lb FF (ih w) g e n t r z v q (y9 c h P 0 (H3 j c h P g K w) g e n t r z v q ret) c1 x) false (ble n 1)) m
def M9(j c h:ℕ)(P:J J0)(g K H2 ph2 k lb z:ℕ)(v:J WS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O):O:=st (E9 v) λn=>rec (m8 j v cur ws ret λm=>B1 c h (Nat.succ k) n m cur ws ret λy r q x w=>st (Nat.sub k 1) λt=>st (Nat.sub k y) λe=>v8 c h P lb H2 (K5 j c h P g K K t) g e n r q z v m (rec ret (y9 c h P 0 (H3 j c h P g K t) g e n r q z v m ret) (beq ph2 1)) x w) false (ble n 1)
def R9(j c h:ℕ)(P:J J0)(g K H1 H2 ph2 z:ℕ)(v:J WS)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O):O:=st (E9 v) λn=>rec (m8 j v cur ws ret λm=>B1 c h (Nat.succ K) n m cur ws ret λy t r x q=>st (Nat.sub K 1) λw=>st (Nat.sub K y) λe=>v8 c h P 0 H1 (M9 j c h P g K H2 ph2 w) g e n t r z v m ret x q) false (ble n 1)
def pL(L:J ℕ):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λd _ c=>add (shiftLeft c 4) d) L
def x2(b:O):ℕ:=rec 0 1 b
def m3(P:J ℕ)(m s k:ℕ):ℕ:=match P with
 | []=>0
 | w::ws=>bif beq (land w m) s then k else m3 ws m s (k+1)
def T6(m s:ℕ):ℕ:=m3 rankP m s 1
def a3(m:ℕ):J ℕ:=(range NCELLS).foldr (λi c=>if Nat.testBit m i then (1<<<i)::c else c) []
def a4(bits:J ℕ)(m:ℕ):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λb _ c=>add (shiftLeft c 1) (rec 0 1 (Bool.not (beq (land m b) 0)))) bits
def a6(tc:ℕ)(bits:J ℕ):ℕ:=List.rec (motive:=λ_=>ℕ->ℕ) (λ_=>0) (λ_ _ e c=>add (shiftLeft (e (shiftRight c 1)) GS) (land c 1)) bits tc
def a7(c e:J ℕ)(P:J ℕ)(w:ℕ):J J0:=List.rec (motive:=λ_=>ℕ->J J0) (λ_=>[]) (λp _ h w=>⟨a4 c p,a4 e p,w⟩::h (shiftLeft w 4)) P w
def n5(tc f:ℕ)(P:J J0):ℕ:=List.rec (motive:=λ_=>ℕ) 0 (λe _ c=>rec (rec c (add c e.w) (beq (land f e.pfm) 0)) (add c e.w) (beq (land tc e.ptm) 0)) P
def dc(e h:J ℕ)(P:J J0)(mz fm tt:ℕ):WS:=
 let tc:=a4 e tt
 let f:=a4 h (xor fm (land tt fm))
 let t:=a6 tc e
 let sp:=mul t f
 let c:=n5 tc f P
 ⟨tt,tc,f,t,sp,c,T6 mz tt⟩
def H6(o:WS)(v:J WS):J WS:=List.rec (motive:=λ_=>J WS) [o] (λw t c=>rec (w::c) (rec (o::w::t) (w::t) (beq o.tt w.tt)) (ble w.tt o.tt)) v
def X6(c e:J ℕ)(P:J J0)(mz tm fm:ℕ)(L:J ℕ):J WS:=
 List.rec (motive:=λ_=>J WS) []
  (λw _ h=>
   let s:=land w mz
   rec
    (rec (H6 (dc c e P mz fm s) h) h (beq (land s fm) fm))
    h (beq (land s tm) 0)) L
def cz(v:J WS)(k:J WS->O):O:=List.rec (motive:=λ_=>(J WS->O)->O) (λk=>k []) (λw _ e k=>st w.tt λtt=>st w.tc λtc=>st w.f λf=>st w.t λt=>st w.sp λsp=>st w.c λc=>st w.r λr=>e λrs=>k (⟨tt,tc,f,t,sp,c,r⟩::rs)) v k
def eu(P:J J0)(k:J J0->O):O:=List.rec (motive:=λ_=>(J J0->O)->O) (λk=>k []) (λe _ h k=>st e.ptm λa=>st e.pfm λb=>st e.w λc=>h λrs=>k (⟨a,b,c⟩::rs)) P k
def x5(e:XS)(g K n z:ℕ)(m:ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(doSkip:ℕ->J ℕ->O)(cur:ℕ)(ws:J ℕ):O:=rec (doSkip cur ws) (st (Nat.sub z e.w.c) λz'=>rec (doSkip cur ws) (m (Nat.succ n) z' (λj r=>h j (e.w::r)) cur ws doSkip) (beq (land z' g) g)) (ble (Nat.succ n) (Nat.succ K))
def g7(g K:ℕ)(m:J XS)(n z:ℕ)(h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)(cur:ℕ)(ws:J ℕ)(ret:ℕ->J ℕ->O):O:=List.rec (motive:=λ_=>ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (λn z h cur ws ret=>rec (ret cur ws) (h z [] cur ws ret) (ble 2 n)) (λe _ j n z h cur ws ret=>x5 e g K n z j h (λc w=>rec (ret c w) (j n z h c w ret) (beq e.x 0)) cur ws) m n z h cur ws ret
def E6(L:J ℕ)(mz tm:ℕ):O:=List.rec (motive:=λ_=>O) false (λw _ c=>rec c true (beq (land w mz) tm)) L
def chkK(Q:J (ℕ×ℕ))(mz K H1 H2 ph2:ℕ)(orc:J ℕ)(ret:ℕ->J ℕ->O):O:=
 let tm:=land T mz
 let fm:=xor mz tm
 rec
  (rec
   (rec
    (let c:=a3 tm
     let j:=a3 fm
     let m:=a4 c tm
     let q:=a4 j fm
     let h:=mul (a6 m c) q
     let P:=a7 c j (Q.map fst) 1
     let g:=pL (Q.map λ_=>8)
     let B:=pL (Q.map λe=>8+(K-e.2))
     let v:=X6 c j P mz tm fm rawP
     cz v λv=>eu P λP=>st h λh=>st g λg=>st B λB=>
      m8 h v 1 orc ret λt=>
       g7 g K t 0 B (λz r=>R9 h h 2 P g K H1 H2 ph2 z r) 1 orc ret)
    false (E6 rawP mz tm))
   false (beq tm mz))
  false (beq tm 0)
def chk(Q:J (ℕ×ℕ))(mz K H1 H2 ph2:ℕ)(orc:J ℕ):O:=chkK Q mz K H1 H2 ph2 (unpackOrc orc) (λ_ _=>true)
end FastEval
abbrev fM(tm fm:ℕ):ℕ:=a6 (a4 (a3 tm) tm) (a3 tm)*a4 (a3 fm) fm
def p9:J ℕ:=
 ((range MAXR).flatMap λi=>(range MAXR).flatMap λj=>if i<j then [j8 (i+1) (j+1) false,j8 (i+1) (j+1) true] else [])
def Y9(e:ℕ)(M:J Shard):ℕ:=
 List.rec (motive:=λ_=>ℕ) 0
  (λp _ c=>@rec (λ_=>ℕ) c (lor p.h2 c) (hb p.h1 e)) M
def mFull(M:J Shard):O:=
 p9.all λc=>
  M.any (λp=>hb p.h1 c&&beq p.h2 FF&&beq p.ph2 1) ||
  (M.any (λp=>hb p.h1 c&&beq p.ph2 1) && st (Y9 c M) λh=>p9.all λe=>ble e c||hb h e)
noncomputable def zK (Q:J (ℕ×ℕ)) (m K:ℕ) (p:Shard):O:=Shard.rec (motive:=λ_=>O) (λa b c o=>chk Q m K a b c o) p
noncomputable def zG (M:J Shard) (i:ℕ):Shard:=M.getD i ⟨0,0,0,[]⟩
set_option maxHeartbeats 0 in
theorem c0_0:zK [] 0x7df01f7c0 10 ⟨FF,FF,1,[0x6641740000104800500001fef9b42497a0382843482c7015908000090c90a02340800c84d0000102826c8121866d09801c44007080605f7f90200001808214201e1000800036220005ba10100480200001fb80080778200c37d800022e87df70684206a10000800dc0037fc]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c1_0:zK [] 0x7c07df7c0 10 ⟨FF,FF,1,[0x6641530000104800500001fef9b42497a0282c7828435025908000090c90a02281800c8490c33740c81a000000a09d801c44007080605f7f50200001408214201c3000800036220005bc010087a1f7dc1400401004800007ee00201be08030df684206830000800dc0037ee]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c2_0:zK [] 0x1f7df7c0 10 ⟨FF,FF,1,[0x66414b0000104800500001fef9b41058f24ba03828435025908000090c90c33b4090921400a06101c81a000000a09d801c44007080605f7ed020002014030e87df70010200b08070c0020000b1880016f400401004800007ee00201be08021df6842041b0000800dc0037de]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c3_0:zK [] 0x7df7c07c0 9 ⟨FF,FF,1,[0x1a1000405200f800082e528a43e000010e801000140a0fefa3048f791010a0003f07010024010100062100281006002401f02001d07b0001080000100002000040008021ec05214aff8010030c00081000008002000004]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c4_0:zK [] 0x79e79e780 9 ⟨FF,FF,1,[0xd0e28a15140000000000080]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c5_0:zK [] 0x1b6db6c0 9 ⟨FF,FF,1,[0x32458000121000f66f216e07319081024492020641a0080a0c4403803680410205020400c80bd004084006e014136a100d0040707c]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c7_0:zK [] 0x5c05d75c0 9 ⟨FF,FF,1,[0x32458000121000f66f216e07319081024492020641a0080a0c4403803680410205020400c80bd004084006e014136a100d0040707c]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c9_0:zK [] 0x3cf00f3c0 9 ⟨FF,FF,1,[0x32458000121000f66f216e07319081024492020641a0080a0c4403803680410205020400c80bd004084006e014136a100d0040707c]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c11_0:zK [] 0x7df7df000 7 ⟨FF,FF,1,[]⟩:=by decide +kernel
def q12:J (ℕ×ℕ):=[(0x7df01f7c0,11),(0x7c07df7c0,11),(0x1f7df7c0,11),(0x7df7c07c0,10),(0x79e79e780,10),(0x6db6db6c0,10),(0x5d75d75c0,10),(0x3cf3cf3c0,10),(0x7df7df000,8)]
noncomputable def o12:=zK q12 0x7df7df7c0 12
def l12:J Shard:=[⟨0x1c003fffff000000000,FF,1,[]⟩,⟨0x2000000000000000000,0x1fc000000000000000000,1,[0x4040030300000000020a4552280000001c0033c0000000009000181e0600204418003002914000200000528a70198160000002000000c]⟩,⟨0x2000000000000000000,0x3ffc0003ffff0003fe00000000000000000000,0,[0x42252a8484d2888554b50860a0184410aa00002b1280600aaa5a800a342000400000004004c088002000020600000aa300205800154ac0056134]⟩,⟨0x2000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003c0000000000000000000000000000000000000,0,[0x803024031d103001800600506]⟩,⟨0x4000000000000000000,FF,1,[]⟩,⟨0x8000000000000000000,0x7ff0003fff0000000000000000000,1,[0x406252a848196b4a230aa086080308821aa0000352d544a08c015000460020441e0000029169452000000000701981780000008000000]⟩,⟨0x8000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003f80000000000000000000000000000,0,[0x40181201c70818008400080800000000981100434ac00561358002001800002a8c0090a0005000600506]⟩,⟨0x10000000000000000000,FF,1,[]⟩,⟨0x1e0000000000000000000,FF,1,[0x1001b0802c000040890292b74a81096944455504818100008aaad851a800002a89a00c00151c2863880056421426e100400000000946004200016000001400100aa8c00814000a]⟩,⟨0x200000000000000000000,0x1fff0003fc00000000000000000000,1,[0x40004c27020842b4036e0e3040e220001c0800980200200000401600600000081881a40102d0280c8081000000000000000]⟩,⟨0x200000000000000000000,0x600000000000000000000000000000,0,[0x3420aa506b0004500dc62d010001c01008000809080080002000007402f008a20206aa48800140a830001000000040000900]⟩,⟨0x200000000000000000000,0x700003fffc0003800000000000000000000000000000,0,[0x30800000c04600480406e2a94158002062806c71e800000102008080440040080800001a018713e01000062235448a004001408000001000020000650540]⟩,⟨0x200000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000,0,[0xc00002180120002c00001002101800040000]⟩,⟨0x7ff0003fc00000000000000000000,FF,1,[]⟩,⟨0x80000000000000000000000000000,0x400003fff00003fffc0003f00000000000000000000000000000,1,[0x1000b2004200a500c800100694100250040000394001000025800888038010000348041f8012c011060420d20390025010032c011060401a407]⟩,⟨0x80000000000000000000000000000,0x300000003c0000003f0000003fc000003ff000003ff8000000000000000000000000000000000000000000000000000,0,[0x20000401000000000000000c00004000000000400180000800000280000a080000109004000001030d4c]⟩,⟨0x100000000000000000000000000000,FF,1,[]⟩,⟨0x200000000000000000000000000000,0x700003fffc0003c00000000000000000000000000000,1,[0x10000018029292a00810309c810810600600c400c000c021c0c02f070210040e0c11182008010810820]⟩,⟨0x200000000000000000000000000000,0x30000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000,0,[0x80002000004408000040000302040090a0c000401000004000018060802b000001000004000204351c5104f2110380000020010000062040090a0]⟩,⟨0x200000000000000000000000000000,0x300000003c0000003c00000000000000000000000000000000000000000000000000000000000000000000000000000,0,[]⟩,⟨0x400000000000000000000000000000,FF,1,[]⟩,⟨0x800000000000000000000000000000,0x1fc0003000000000000000000000000000000,1,[0x420000080000020410001000000100618181c81081060014012141800080002000800000600c010c000c0200c0300]⟩,⟨0x800000000000000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fe000000000000000000000000000000000000,0,[0x20950158000008020000001021a8e0592b81803c1c0840881c181441390884e000008000000020108182008010818410045040090a0]⟩,⟨0x1ffc0003000000000000000000000000000000,FF,1,[0x2001000000840010110900090000040000410008004010000200000018000000108002040e020f008820e0010c70106410009000004000200000078083c005083c00208300000]⟩,⟨0x1000003ffc00003fff00003e0000000000000000000000000000000000000,FF,1,[0x20011000008100080040100004000000218e020c2800410600001041041060000000044800100804028e006200020146080002220002014400421000002080041000]⟩,⟨0x300000003c0000003f0000003fc000003fe000000000000000000000000000000000000000000000000000000000000,FF,1,[0x10000000]⟩]
set_option maxHeartbeats 0 in
theorem c12_0:o12 (zG l12 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_1:o12 (zG l12 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_2:o12 (zG l12 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_3:o12 (zG l12 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_4:o12 (zG l12 4):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_5:o12 (zG l12 5):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_6:o12 (zG l12 6):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_7:o12 (zG l12 7):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_8:o12 (zG l12 8):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_9:o12 (zG l12 9):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_10:o12 (zG l12 10):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_11:o12 (zG l12 11):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_12:o12 (zG l12 12):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_13:o12 (zG l12 13):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_14:o12 (zG l12 14):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_15:o12 (zG l12 15):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_16:o12 (zG l12 16):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_17:o12 (zG l12 17):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_18:o12 (zG l12 18):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_19:o12 (zG l12 19):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_20:o12 (zG l12 20):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_21:o12 (zG l12 21):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_22:o12 (zG l12 22):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_23:o12 (zG l12 23):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_24:o12 (zG l12 24):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_25:o12 (zG l12 25):=by decide +kernel
theorem f12:mFull l12=true:=by decide +kernel
def q13:J (ℕ×ℕ):=[(0x7df7df7c0,13)]
noncomputable def o13:=zK q13 0xfffffffc0 13
def l13:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c13_0:o13 (zG l13 0):=by decide +kernel
theorem f13:mFull l13=true:=by decide +kernel
def q14:J (ℕ×ℕ):=[(0x7df01f7c0,11)]
noncomputable def o14:=zK q14 0xfff03ffc0 11
def l14:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c14_0:o14 (zG l14 0):=by decide +kernel
theorem f14:mFull l14=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c15_0:zK [] 0xfc003ffff 11 ⟨FF,FF,1,[0xf2b87c92958f955ff959eaff67c4012fe027283f87217fd9f401c00007e01e00e1ea090bf4205ab5ff7c77f9b3fe1ebfc500c8440610950a2510028c888148035480800004027d208070037fffe07ef1fbe000017f004e1e10bfc04fab8000000d3f015e805defffff9faffdfbffafbfceffff1fae7ffebe57fe,0x25009010100ac2514485514010020a7000010000013ce8d9e557fcae75]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c16_0:zK [] 0x3f03ffff 11 ⟨FF,FF,1,[0x90a061040600001601340a0000280cf6b12010800ea0a18487321c8e10a00f000007a088080060200200040000e2010c0000808001dff7d10200004100b00700c000008004180c006c440c47200001b90010c0010404000eff72007ebc800021c83f06dff5e000e9005d36000800004007c012ee1c30800077fe,0x29001db8d800000002162812000000000000001002400010020000900400020110112484e000e003fee0207001ff60006003c79ffddfa70a4e1c0600080077c6826180c001000efb82403a14102000e170160113fd5e2259a4848d0201c44b2d40820816c003946402807340a00003406750682921403]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c17_0:zK [] 0x3e03efbe 9 ⟨FF,FF,1,[0x2ce0010000020e082100000800000001000000001080000]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c18_0:zK [] 0x79e01e79e 9 ⟨FF,FF,1,[0x3]⟩:=by decide +kernel
def q19:J (ℕ×ℕ):=[(0x3e03efbe,10),(0x79e01e79e,10)]
noncomputable def o19:=zK q19 0xfbe03efbe 11
def l19:J Shard:=[⟨0x1ff000000000,FF,1,[0x1808268000000000000260000000000004010005002200b018fa0002828410a022d28604110129025228420228800000d825000144480188]⟩,⟨0x1ffe00000000000,FF,1,[0x185048aa1011541032060206820a01310e3826404088081410800fc08002013e0400300809e0c0f2320381d380ade0290a8201802aff802ffe577f2bf7efe56f017ec2fcb65eef3c0a15003f24a29514002000400000]⟩,⟨0x1ffc00200000000000000,FF,1,[0x840201b008cf04020461004a4c46400004a221825002014018bfdbfecb77eb17779f74]⟩,⟨0x7ff0003fe00000000000000000000,FF,1,[0x64065411335368001e090801f31948c0028002025a98022094120420214003c00c020e04021700606f084002148318f01a01006082000010240e804cc101ac00f7ff0020067f00ff82f9ffff061fff15ffe08]⟩,⟨0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003f80000000000000000000000000000,FF,1,[0x1c801f3c10148981004440203ff8000814019000030c02c80782e7f1880e70623fc3ce0044f079f267fe067a02040f0e7fc1ee1f307140037857c0]⟩]
set_option maxHeartbeats 0 in
theorem c19_0:o19 (zG l19 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c19_1:o19 (zG l19 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c19_2:o19 (zG l19 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c19_3:o19 (zG l19 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c19_4:o19 (zG l19 4):=by decide +kernel
theorem f19:mFull l19=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c20_0:zK [] 0x3cf00f3cf 10 ⟨FF,FF,1,[0xb90180f5bf416e079ca024200029532900600d28940001b00d2100e003c1081042100a101000c08000030e0200bfa000810800dc02906dd0080e0f4c0182c9020003b30be4d4f00c60906004a490105906810011811038002d000028209081038096017c080805c08000de0051005222000f1000c000007c101e,0xa8004308180f285248b20008120018000010400540d4000100817e01000078405f641e908000fadc270482c9204c1181e000b01800a0042]⟩:=by decide +kernel
def q21:J (ℕ×ℕ):=[(0x3cf00f3cf,11)]
noncomputable def o21:=zK q21 0xbef02fbef 11
def l21:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c21_0:o21 (zG l21 0):=by decide +kernel
theorem f21:mFull l21=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c22_0:zK [] 0x7df01f7df 11 ⟨FF,FF,1,[0x1ac2117fd95fe42be57ff6605f7ceff760bf02ffb2fe8726ddc68f1007bfff7ffbf3807fc0d81a37ffffffbf7dcdfdc]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c23_0:zK [] 0xfff000fff 10 ⟨FF,FF,1,[0x8040042a8080a8a45000209005204125805000000b140125204c06479f9fff2f200002040000c4400b200003e02787e42fe09d580092440c0000051fe5afc8f3bcabf94f57fd9e11fc0b3fdfff9faffd004102413307fe7f7d7c265f07f000061000017ff02c0000000002000000000000001fe8f1bc0affeec0,0x3000001001]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c24_0:zK [] 0x3b03befb 10 ⟨FF,FF,1,[0xa20ba0000082908000004004402080004080f00007e5cfdf4e142143002806f404030d803f7f9592680c16904b01284805064850420400504d00028335012186a060075080101000f81000a00100080002c444005b010000801bf78010c2f81a41d10000800dc0037fc]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c26_0:zK [] 0xdc0037df7 10 ⟨FF,FF,1,[0x120202c48a0202701004cf1e55fe586b957fe9ce41dfe67c03810fa105afbecf7fc90182288024480d4410004efffdfdf2007e02f7000d36fffefbfdfee7dffc]⟩:=by decide +kernel
def q28:J (ℕ×ℕ):=[(0xfff03ffc0,12),(0xfc003ffff,12),(0x3f03ffff,12),(0xfbe03efbe,12),(0xbef02fbef,12),(0x7df01f7df,12),(0xfff000fff,11),(0xefb03befb,11),(0xdf7037df7,11)]
noncomputable def o28:=zK q28 0xfff03ffff 13
def l28:J Shard:=[⟨0x1000000000,FF,1,[]⟩,⟨0x2000000000,0x7ff0003ffffc003ffffc000000000,1,[0x800d000000000aa3d14801818600600c004019208e8000c00203a96ec3fa911c31004effc7b59bf2]⟩,⟨0x2000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003f80000000000000000000000000000,0,[0x67ecb4402030121900a08207620001820020102020c0040080015520300a268470182958222181ee00000000876]⟩,⟨0x7fc000000000,FF,1,[]⟩,⟨0x800000000000,0x7ff0003ffffc003ff000000000000,1,[0x43080000200000080801020000007408c251288d6ca1a87aab6d55d632502eb8a8143431a8480081b301045e510206b08a2a2b08020ca1d1fb07a8210881e52653abc8a810a]⟩,⟨0x800000000000,0x3f00003fffc0003f80000000000000000000000000000,0,[0x6d4218eda20044109020020000004a9000080800e00005800faf84fb03de212009202700000120a0000a008208093e2040300400c04040400083802002008020de14e11abe1c1c15c9af0301]⟩,⟨0x800000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fc00000000000000000000000000000000000000000000,0,[0x91b390301b012100019c2298102495800]⟩,⟨0x1f000000000000,FF,1,[0x1410800013400010e0000004cbcca4c00d630370c20104c0484000080490200043c630c8e1d1100104004020400c01000045000240c00020482220821ebfc1bbe3ebf9f67ab008ac400501ef]⟩,⟨0x1fc003e0000000000000,FF,1,[0xe0008208003087a5800d41a024270068c4760070000200505408883da65e2ae013b823533fa1dba21a99ec9501139ee3513efafe9435b8170e4b0110ec609eba85286fefe5805858432f04c17]⟩,⟨0x1e0000000000000000000,FF,1,[0x45ed6df7247c60137f6550013110a366e]⟩,⟨0x1ff0003fe00000000000000000000,FF,1,[0x40004eac002080510080c04849104428a1a000080c4c0497df0000204020800804080012002400882a7e4a7eefc8889084be81fbdac00193f00204d4186064010500280420100400843116254a045284962]⟩,⟨0x7e0000000000000000000000000000,FF,1,[0x800010a100099bf00cc8cb801c00478302c0780100014000040b450150000842006254000420002042110440c028c0000586c0106900292314001c0000204010681d20052d5aa9ffee18fd5ffbf3fe9]⟩,⟨0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003800000000000000000000000000000,FF,1,[0x6c93ebfd0b3efde1519f5b21040024dc03e1829a07122368af00021ffdbd920a6]⟩]
set_option maxHeartbeats 0 in
theorem c28_0:o28 (zG l28 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_1:o28 (zG l28 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_2:o28 (zG l28 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_3:o28 (zG l28 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_4:o28 (zG l28 4):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_5:o28 (zG l28 5):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_6:o28 (zG l28 6):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_7:o28 (zG l28 7):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_8:o28 (zG l28 8):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_9:o28 (zG l28 9):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_10:o28 (zG l28 10):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_11:o28 (zG l28 11):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c28_12:o28 (zG l28 12):=by decide +kernel
theorem f28:mFull l28=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c29_0:zK [] 0x9c09e79e7 10 ⟨FF,FF,1,[0xb90180f5bf416e079ca024200029532900600d28940001b00d2100e003c1081042100a101000c08000030e0200bfa000810800dc02906dd0080e0f4c0182c9020003b30be4d4f00c60906004a490105906810011811038002d000028209081038096017c080805c08000de0051005222000f1000c000007c101e,0xa8004308180f285248b20008120018000010400540d4000100817e01000078405f641e908000fadc270482c9204c1181e000b01800a0042]⟩:=by decide +kernel
def q30:J (ℕ×ℕ):=[(0x9c09e79e7,11)]
noncomputable def o30:=zK q30 0xdc0df7df7 12
def l30:J Shard:=[⟨0x7ff000000000,FF,1,[0x3e7c0de4b00b4ae18014ff3f38cdffff7dfbffea3592acff7d9dfefffedfbeef75e7bb5c3bfe10f700eae003b776f6c0cbfd81e384ceac3e0546bdfd0e2bbedb7f807dc59df40edfcfc59bfec]⟩,⟨0x1800000000000,FF,1,[0xfebefeffffdfe5f6dffc03c06fefbfb7df8d783f5ffe3279969e8fbafa3eedfff3efdca35fb5f98df9f3f0f6c3d65d9951ffff5031f7cbfbe907eef79c41c047b128cff6bcc7c8011a47fffffdffffffffffdac0fbf97fbffff]⟩,⟨0x1ffc003fe000000000000,FF,1,[0xeefffdf7bfae0f1dff780e0e77effdeffffdf9bfafeff1a67f7ddcfbdffa8eeffbbfebf2fcc7f5ffdf47ffff8ffff7c83593f79c21d023a1ebcef37d3ffffd026853fb50ee82feffffffffbfffefff9ffffe8c3fbb64fdbffffeb7ff18febf5fdbe7fff7fffffffffbfffffffffffdfbffeffffbeff87fffbf6e,0x77c7fbfa82a83]⟩,⟨0x7fff0003fe00000000000000000000,FF,1,[0x3f79bbebbbd687f0dffd15fabbac9750630215dc81681003bff7fff7dffec1a1fb4feee7fa5c7f7ffffdfe3ffc20fdba1fb54e3f8e00f5007ffaf0a7f68409a8225ffdbfdffffffd78fdde183dffe5f1fffffc7effdfff71fef7dffdf7]⟩,⟨0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003800000000000000000000000000000,FF,1,[0xffbffb9a187d77affefffbe7ffffffffbfffbffe307c039de02bfefff7fffbffeed41ef8c301effdef50403429f686ffffffdefbb41d0600035c10a82289ff68201a823a0f4437f7fdfffffff42bf7fffff77fffffffdf7fffffffffbfbf9bfffff7fff7fceefeffdd9643a841fdbc861bbd5ff9ffeffffbafff,0x3d057e5ffaffff7f7fedfffbffffbdff7f7f9dbefffd]⟩]
set_option maxHeartbeats 0 in
theorem c30_0:o30 (zG l30 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c30_1:o30 (zG l30 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c30_2:o30 (zG l30 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c30_3:o30 (zG l30 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c30_4:o30 (zG l30 4):=by decide +kernel
theorem f30:mFull l30=true:=by decide +kernel
def q31:J (ℕ×ℕ):=[(0xdc0df7df7,13)]
noncomputable def o31:=zK q31 0xfc0ffffff 13
def l31:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c31_0:o31 (zG l31 0):=by decide +kernel
theorem f31:mFull l31=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c32_0:zK [] 0x2fbefbc0 10 ⟨FF,FF,1,[0x66414b0000104800500001fef9b41058f24ba03828435025908000090c90c33b4090921400a06101c81a000000a09d801c44007080605f7ed020002014030e87df70010200b08070c0020000b1880016f400401004800007ee00201be08021df6842041b0000800dc0037de]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c33_0:zK [] 0x2f02fbef 10 ⟨FF,FF,1,[0xa20ea0000082908000000009402080004080e0000fd5cfdf4e14b0c00421bc0404030b803f7f95c16a49a0104b012848050668004a09a8248500408205012186a060075080101000e020008801bef02000800600100005888001778010c2f81a41710000800dc0037fc]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c34_0:zK [] 0xbefbef 10 ⟨FF,FF,1,[0xa20e9000008290800000000880a080004080e0000fc7cfdf4e14b0c00421bd0080410b803f7f55c16904649a09012848050668004a09a824861a81a2121401020020075080101000e020008801bef2010c2f84f020008004002020058880016a41438000800dc0037fa]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c35_0:zK [] 0x2fbc0bef 9 ⟨FF,FF,1,[0x690000029f8004002e11424180243c4b009064bcbc01000c107ec00000280000048008021ee02180085010007a83a020054006001086020040440481a008023204003a0e7aa0002000000528a43e0030c01001200040000000040]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c36_0:zK [] 0x2ebaebae 9 ⟨FF,FF,1,[0xd1010393142850000000080]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c37_0:zK [] 0x2baebac0 9 ⟨FF,FF,1,[0x32458000121000f66f216e07319081024492020641a0080a0c4403803680410205020400c80bd004084006e014136a100d0040707c]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c39_0:zK [] 0x9e79e7 9 ⟨FF,FF,1,[0x288e0000282000254002e00d3b4e155180500280dab81921b14240a13400d40920001a08040e04002dc0800010119012458040707a]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c41_0:zK [] 0xf00f3cf 9 ⟨FF,FF,1,[0x288e0000282000254002e00d3b4e155180500280dab81921b14240a13400d40920001a08040e04002dc0800010119012458040707a]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c43_0:zK [] 0x2fbef02f 7 ⟨FF,FF,1,[]⟩:=by decide +kernel
def q44:J (ℕ×ℕ):=[(0x2fbefbc0,11),(0x2f02fbef,11),(0xbefbef,11),(0x2fbc0bef,10),(0x2ebaebae,10),(0x2baebaeb,10),(0x279e79e7,10),(0xf3cf3cf,10),(0x2fbef02f,8)]
noncomputable def o44:=zK q44 0x2fbefbef 12
def l44:J Shard:=[⟨0x1000000000,FF,1,[]⟩,⟨0x2000000000,0x1ffc003ffffc000000000,1,[0x40c001030522800002000052280000001c003384000000008800081e060020441e000002945a452000000000701981780000008000000]⟩,⟨0x2000000000,0x7c0003ffff0003fe00000000000000000000,0,[0x42252d6554481a5110aa086020184552d4215401002a2500c015000a352b001584d0204020000000000442440000000006001005518000280014]⟩,⟨0x2000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003ff800000000000000000000000000000000000,0,[0x8030240315103001800600506]⟩,⟨0x7fc000000000,FF,1,[]⟩,⟨0x800000000000,0x1ffc003ff000000000000,1,[0x2000002e00037a000006c00c030010006040092c0201dd4000002b8010062150801400002a220000066008c02521502002a00002a]⟩,⟨0x800000000000,0x7ff0003fe00000000000000000000,0,[0xc000000600010802020110010e290008e008043002400040000000000600003406a0d2001000020000034036]⟩,⟨0x800000000000,0x1ffc0003f80000000000000000000000000000,0,[0x100000049000400000400004081000008000002401848506480501180040090a0c0b2800200a50000200d25254800008000200080000300c0016000c00020c0300]⟩,⟨0x800000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003e0000000000000000000000000000000000000,0,[0x2881000900002200000100080041000000000600000]⟩,⟨0x1f000000000000,FF,1,[0x2000b85180102800000402064001020015a000004000000001810d470292d9c84a07072011000e0855104e42207070123c0041073850d1900815000431c041]⟩,⟨0x1e0000000000000,FF,1,[0x304800480400100000000003f0107800820f00010408181c8108106803006000c000c050e0600f07021006070608182008011408410608300000]⟩,⟨0x1c00200000000000000,FF,1,[0x64700208300000002110000804020147900250001002120900010025800110601800080348081f8012c011060401b203c00880008051]⟩,⟨0x6000000000000000000,FF,1,[0x414aa941204b043042895410a01000a940011800808015000000000004000981100052b020a8940300050521380003000600506]⟩,⟨0x1f8000000000000000000,FF,1,[0x20000080234aacad28108048082144aad4a851a04000070001080017590842580000001000094600400000]⟩,⟨0x200000000000000000000,0x1fff0003fc00000000000000000000,1,[0x800455282b000444500d8e2d000003c4f008000446a89880080028150540]⟩,⟨0x200000000000000000000,0x1e00000000000000000000000000000,0,[0x8984c1410856806dd1c4181c080020080080400080280180040e206200816814041000000000000000]⟩,⟨0x200000000000000000000,0x1fff00003fffc0002000000000000000000000000000000,0,[0x300800060048000ba142a941580022806f18f40000000200920020000800001a80b8040000000214080004a20206a8a880014080000001000200005000000]⟩,⟨0x200000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc000020000000000000000000000000000000000000000000000,0,[0x6]⟩,⟨0x1fff0003fc00000000000000000000,FF,1,[0x80052a000080000000240090a0200001910500045040090a0]⟩,⟨0x1e00000000000000000000000000000,FF,1,[0x40019000200a500400200000000000612020092c003007001d20380000000c00004000000000400180000800000240000a080000109004000010810d4c]⟩,⟨0x1fc0002000000000000000000000000000000,FF,1,[0x400220010002001000802008000000002000004408000040000302040090a0c000401000002000018060802b000001000004002100351c5104f2110380000020010000062040090a0]⟩,⟨0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fe000000000000000000000000000000000000,FF,1,[0x1000000863c0410000000820040088000805182020820c0000000421000002080041000]⟩]
set_option maxHeartbeats 0 in
theorem c44_0:o44 (zG l44 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_1:o44 (zG l44 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_2:o44 (zG l44 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_3:o44 (zG l44 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_4:o44 (zG l44 4):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_5:o44 (zG l44 5):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_6:o44 (zG l44 6):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_7:o44 (zG l44 7):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_8:o44 (zG l44 8):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_9:o44 (zG l44 9):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_10:o44 (zG l44 10):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_11:o44 (zG l44 11):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_12:o44 (zG l44 12):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_13:o44 (zG l44 13):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_14:o44 (zG l44 14):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_15:o44 (zG l44 15):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_16:o44 (zG l44 16):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_17:o44 (zG l44 17):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_18:o44 (zG l44 18):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_19:o44 (zG l44 19):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_20:o44 (zG l44 20):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c44_21:o44 (zG l44 21):=by decide +kernel
theorem f44:mFull l44=true:=by decide +kernel
def q45:J (ℕ×ℕ):=[(0x2fbefbef,13)]
noncomputable def o45:=zK q45 0x3fffffff 13
def l45:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c45_0:o45 (zG l45 0):=by decide +kernel
theorem f45:mFull l45=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c46_0:zK [] 0xd80d80db6 8 ⟨FF,FF,1,[0x3]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c47_0:zK [] 0xf80fbe 7 ⟨FF,FF,1,[0x800]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c48_0:zK [] 0xb80b80bae 7 ⟨FF,FF,1,[0x80000000]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c49_0:zK [] 0xd00d00034 6 ⟨FF,FF,1,[0x3]⟩:=by decide +kernel
set_option maxHeartbeats 0 in
theorem c52_0:zK [] 0xe80e80eba 6 ⟨FF,FF,1,[0x3]⟩:=by decide +kernel
def q53:J (ℕ×ℕ):=[(0xd80d80db6,9),(0xf80fbe,8),(0xb80b80bae,8),(0xf80f8003e,7),(0xe80e80eba,7)]
noncomputable def o53:=zK q53 0xf80f80fbe 10
def l53:J Shard:=[⟨0x7ffff000000000,FF,1,[0x8500202b528aa116dd2a816d353c1ea801406461241c0393706baa00d0283598030958350d403012bac0809406a041a0606cfc461b1172c600a206df62c172dc91ba21ca13fbfd94dd089ac2190aa8247e1e7d3826f7fea61d7a84a049a8fddf2ebc0049d80780]⟩,⟨0x1c00380000000000000,FF,1,[0x2f2d8ef6200301a947efd5cb81c7f6427e7b8c5a540398cca30dddb9f3c09bba294186c593381269652821a8298e811f3ec2bf7b154a8a903f4c5108ea0aa0f485946109858065074ca618aca82aa54540265540fa1b07e8063ffdbb1ae]⟩,⟨0x7fc0003ffff0003fffe000000000000000000,FF,1,[0xc82908002205a41085a0500000e9ea500d834282c39a83d400e8cb0a8041a01a80d451074ea4e311808272039a0544d01c000201]⟩,⟨0x3c00003fff00003f8000000000000000000000000000000000000,FF,1,[0x7ffff16600ec1808801106013f6180100c154b06c10008118098040c8902060480144059d00409cd04d2a10a010180104401e1309008028d806602e04007c140a0c004001883500f069d2500d90011801da1010037fff0affff]⟩,⟨0x300000003c0000003f0000003fc000003ff000003fc0000000000000000000000000000000000000000000000000000,FF,1,[0x3c4032300006c000e029f6d63b5e9640000046013700003badec250004000c00210101efb883f58758090c8060a6902ff250c3800f640e07e3943f554a3ec7007ddeb0020270275a]⟩]
set_option maxHeartbeats 0 in
theorem c53_0:o53 (zG l53 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c53_1:o53 (zG l53 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c53_2:o53 (zG l53 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c53_3:o53 (zG l53 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c53_4:o53 (zG l53 4):=by decide +kernel
theorem f53:mFull l53=true:=by decide +kernel
def q54:J (ℕ×ℕ):=[(0xf80f80fbe,11)]
noncomputable def o54:=zK q54 0xf80fbefbe 12
def l54:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c54_0:o54 (zG l54 0):=by decide +kernel
theorem f54:mFull l54=true:=by decide +kernel
def q55:J (ℕ×ℕ):=[(0xf80fbefbe,13)]
noncomputable def o55:=zK q55 0xfbefbefbe 13
def l55:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c55_0:o55 (zG l55 0):=by decide +kernel
theorem f55:mFull l55=true:=by decide +kernel
def q56:J (ℕ×ℕ):=[(0x2fbefbef,13)]
noncomputable def o56:=zK q56 0xbefbefbef 13
def l56:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c56_0:o56 (zG l56 0):=by decide +kernel
theorem f56:mFull l56=true:=by decide +kernel
def q57:J (ℕ×ℕ):=[(0x7df7df7c0,13)]
noncomputable def o57:=zK q57 0x7df7df7df 13
def l57:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c57_0:o57 (zG l57 0):=by decide +kernel
theorem f57:mFull l57=true:=by decide +kernel
def q58:J (ℕ×ℕ):=[(0xf80f80fbe,11)]
noncomputable def o58:=zK q58 0xfbef80fbe 11
def l58:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c58_0:o58 (zG l58 0):=by decide +kernel
theorem f58:mFull l58=true:=by decide +kernel
def q59:J (ℕ×ℕ):=[(0xfbef80fbe,12)]
noncomputable def o59:=zK q59 0xffffc0fff 12
def l59:J Shard:=[⟨FF,FF,1,[]⟩]
set_option maxHeartbeats 0 in
theorem c59_0:o59 (zG l59 0):=by decide +kernel
theorem f59:mFull l59=true:=by decide +kernel
def q61:J (ℕ×ℕ):=[(0xfffffffc0,14),(0xfff03ffff,14),(0xfc0ffffff,14),(0x3fffffff,14),(0xfbefbefbe,14),(0xbefbefbef,14),(0x7df7df7df,14),(0xffffc0fff,13),(0xdf7df7df7,13)]
noncomputable def o61:=zK q61 0xfffffffff 15
def l61:J Shard:=[⟨0x1000000000,FF,1,[]⟩,⟨0x2000000000,0x1c003ffffc000000000,1,[0x450ff04a3fcab07fc]⟩,⟨0x2000000000,0x2000000000000000000,0,[0xbff7fbfff9fefffeffffb4111a80ffffffffefdfd7ff7ffdffffbe0010128806037f6bff7ffff87eec03ffffff7ffff87ffffffffffffff600fb4074009f407a0edffffffffffff7ff7ffffffffffdffeffff7ffbffeffffe878737afffeffffff7ffdffffdffff7f7ff7f7ff7ffc0a18186901fbff7ffdef7ef,0x4904617f5fe0c187830705fab0b98e2b8aec5771d468ec2bd5d9f23a8983081c1a08181c31c33468d9a34689f5515ead8aced6d5abd75ab6bfbeeb5ab7cfff3dff82ff9efb87f1e8f3d821ff7ffff]⟩,⟨0x2000000000,0x4000000000000000000,0,[]⟩,⟨0x2000000000,0x8000000000000000000,0,[0xfceffc17fcf7dc3fc7708ee71821efefbff7fbfff9fefffff7d7effffbffdffffdfeff7ffdfddffbfbffffffbffeebfffd7ff7ffdffffffbdff7fbffffff7fffbf7ff7ee4cfd857be47b9bfb3feffdc3ff7fffffefffff5c7fdfff7effefffffffbcfbfb6063fefffffffffffffff5fdfbbef77edef77b7bfdf7,0x4804608823644000347a9817f1f735b781e8f2ae63d468ec5e1a2841c8c482870c02306052d4143f0c527b4e92d525a8624abbf6eea28becffce7f]⟩,⟨0x2000000000,0x1f0000000000000000000,0,[0x24a100aefd79e238b48cb8accaf98d7118249868385dbf0d3a4f158e9315cb5596de9d870c1290fffbfdff77ffffffffbf7fffdffff7ffffffefffff7ffffefff7fbfffdfff7ffffffffffffffbffdfffffdff183b076267ce7f79e7ffffeecffffffffffffabfff739fffffffffffffffdf]⟩,⟨0x2000000000,0x200000000000000000000,0,[0xffffff6fffefffbfffffffffd7feffffbffffffdfeffefffffeffdfffffffeffffffffff9a10f80d9c1f4078014200470bdf700febfffbffffffffff8ca00029ad52fff1adfffffffdfffffffffffdf9fdffffff3e035d3ff91a07481fdffffffffffffbaffffbffffffbffeffffffffbffffffc3fdfffef7eff,0xda03b5f7c183e0c45f2c2f91791562bb3c696f59e46a278181c31f0640f5ee8d1a3427aa8abada2b4ed5b2d51a1ef175efbedae9ffd0f4d3fe62d3fe7c83e8e83b9d006ffffffffede767effffb9f55ffd7ffffffff5ffffffffffdbf7ffffaffffffffb7fbfdfffffeffffffffa6057cb2fd3ffffffbffbffef,0x110d0]⟩,⟨0x2000000000,0x7ff0003fc00000000000000000000,0,[0x32e7c1bd1428a3828a3c14a83a542950bf88cb28f9336e8fff3ffaa2bd09257a22d7a48bfa827fd58be82bffdf3fde2]⟩,⟨0x2000000000,0x780000000000000000000000000000,0,[0xffffff7fbf7ffffdfffbf7ffffffeffffffeffffdfffbffffff7ffdffbf11c862a8809886436f554423186ad370fab3deac006537dffafffdffffefffbffbd544da99ae554e6b3759fb3ddc3ffbffdfffbdeffcfff7bffbffdefffffdff7effffefeffffdffff7dbfffffefd7fffdffff7bffffffff7fffffbff,0x3dca90d590aadffff]⟩,⟨0x2000000000,0x800000000000000000000000000000,0,[0x8b9007d0190620c49228847e380a30ea2ab43d0ea0402321b43d275201441e5d56ff88c034d6c202356fffc5300edd6901451d6d7ffc048051ddc3768ad0eb004904550ea4002415115275026009aa4ea00603adfd446018a82027fa245300a351018a5bfffffb1584a0822636a05008018db855617ea003f600,0x180903fa031015cb68487fe61212b36c2c4ec227885853fa03270308302aa2124ff3009381649c6c276c47f611640fe203120c418191084ff18097ff3cdffe78fffe4027fdf3f7fefdfffdffdfbffffbf7fffefffea07e90b181c3]⟩,⟨0x2000000000,0x1f00003fffc0003000000000000000000000000000000,0,[0xddffeff873d89edfbfefbffdfa1fe4230ff9c3f7de4ea79e9c72e6e6b5d7f8d751fc0c3aadff5f6d77effeff7effefdffef7eebeffbed7fffbd7f757ddbfffff7fbfdf7fffebfeffffff7ffffefff7fdf7ffefefefff33fe8276e15dfdffffdfffffeffff77bc3cef7afffffdefffffffdefffffbffffffffff7,0xffe61ffc3bff30401009ff9efbb99fbf7fefdfffda1]⟩,⟨0x2000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fe00000000000000000000000000000000000000000000,0,[0x3ffcdeffcfef7fffeefd5bdf7fe94351b10e86bf6358aa80ad0edbdffe0f59634474bc2c7d5776fffff9ffefffdfdbeffe1d709ae0a2cf1031c]⟩,⟨0x7fc000000000,FF,1,[]⟩,⟨0x800000000000,0x1c003ff000000000000,1,[0xfbb3dffc67555db345c9a25bffcc2f87003cedec]⟩,⟨0x800000000000,0x2000000000000000000,0,[0x921232448ca10517f5ffffdefffee8a5931848b971663150a688e2408ff08a165683a0205ea6430a4a2392047fab863feffff00c3f36bffe030fbfc660f7df1ffffffbdfec24a8440fd47dd7f731b42911911505e44ab90aa8787c1890fffc8cf3f7bffff99f9cff39fbfbfffdfbdfe60123518ffffc41a832b1,0xc444841e0dc0630468dd086800c3b32281080600840c036b2100e00181ec59b419e1eb0fffffffffc3d3fc30077ffffc3ff068f41d101f0f05a148e4829503a4417462dd7f6e20ece200ea50a603fdbffffefd414100fdefffffffffffffbdfffff7ffff7ddec9f7efff7f7eb345ea682ea534c6410f309cafb8,0x880a105500151040802200807582000007100892bd121000003208042000402811000041188456422a187d0]⟩,⟨0x800000000000,0x4000000000000000000,0,[]⟩,⟨0x800000000000,0x8000000000000000000,0,[0x9324c83daf7fc11fba4186e683afdd26ef743b9390483dc7bc11df5d055e28a00a234800c7ac4a050020000403a267c14469008d8ff8845fffe420ef7fffc841bbff0f5fffab30be1affc1c22a830133e1491845b20d6968823955085507828021fff7ffffeffff7fffffbfffffffffff5133b39ffe7effec3af,0x30766ca524c14b01201981897e1a1485270842b5843655010a800300009009001082e211542315d6bdb23881b01e61342515e4ffabe687f14007f79f9a114007da2382404d067f1000a18a7bffffffffffffbfffffff58050020ba026ffcfafff7ee7a2d15010521dca447fd4f5f8524d505a00703a1f43bf]⟩,⟨0x800000000000,0x10000000000000000000,0,[]⟩,⟨0x800000000000,0x20000000000000000000,0,[0x9a0bfa3dcd1da747fffefffe3fc7747fbff7e7ff77fdd903fff963f9891ff9ddfb99ff97fefcc43ffb907bfc07fa43ffdc81fbfe03ffe1ffbfdffffffeffd10ff920eee03e21ff9207eef01ff00f015b2090128103ff6c03c02a3fcb020082e44fe7306404a100f601c036a9f8e4ff002ef810bbfffe09f9f77f,0x104e4897fdbdbc9bff964e81bff734ad08e028cba66ea3da556d5d8b722765155647e1ffcffffffffffffffffffffff9cfff3fffffff04127c3ef6ea3ff9ffdf7ffffe78]⟩,⟨0x800000000000,0x1c0000000000000000000,0,[]⟩,⟨0x800000000000,0x200000000000000000000,0,[0xec42e86da008e004443f77127edd08fad0a0501529c0030039ba870e0d021c285344712047f8610b9c8a48446006b0545000400050108108c2a0917e63840500110424089e021aafdfff27fee80000001513fda10000089afbdffff8a035c030fcb5ff684ffd0002177fbb7ffff7fa1f9eefdd39c1bfd7bdfffb,0x940f0c20028443951d950480d97feb3a17a9c0b692322968eaa1fbf57efeda4228fb041c005040ffdac057d16fbe4647fb61efbe8f7f5fdd7fa4217fc98e650826a10103ff3bbf734c7e77c825ff9c72affdf8893e57fe20e85fdf8801a000a21dffc4ceff7e11fa1f6fffbf7fc3dfdfef647dfebfabf110fc79,0x21206000]⟩,⟨0x800000000000,0x7ff0003fc00000000000000000000,0,[0x6d321288d54d23a9ff98138ac13608a093c129bfc7c427fefbf3cad0495f048ff58004601f58f5800860307ea3c0010e019feb0bf80003837e384fb2afee416951ffc00585d001f77bb7b6fbbaf4fbbd3eabf7ffffdf57b2]⟩,⟨0x800000000000,0x80000000000000000000000000000,0,[0x8008cf01e32c07feff7fe4d380ff4c70a1e1c3efefd8f1fbf1e8a00bf7f848a00600107beffc5b1c07ec8c10e10ff76fdfc0bcbf17fdfcaec9dfffda9bc90ba1a3c7dffdd597eff2be580ffdafbff963ffdce9ff7d1fffcb3f9ff79863fe777ee159cffd00c1bfbeefa80bec66c63fe6311fdbe87b1f66ed2db7,0xf2d7ff5d1f6bffaf47f6ffceffe5eafaffcea3fe6311fdace5cc60bf3abff958ff98c47f5cc4fbddd93821188deef6ee6bcd07926dbdbfbfc0bcbf8bfdf804c5c49affde1d403009a0a80021edfeff102f97f8bff5f00989c723d93b7ff7c6da03b804e8251000469207861ee3c47df8fd8a11cbfeff840a2006,0xf3ffcc9fea213feff3fdfeea3d53fe37fe89ff3451c28b3b027fcfffe87fdd16387aa7f97fd15fe68df47def3fcf57fba3fffeffcffbbffb860ff71043820f0413feefffbc30bfdc4106085fe41e4201ee04080125fdc007fe4201de0410002f60001fcfeeffff5c2ff7fbe40f7fef7fe959ff48f73fefe77dfb,0x6e7faaeb3fef]⟩,⟨0x800000000000,0x700000000000000000000000000000,0,[]⟩,⟨0x800000000000,0x800000000000000000000000000000,0,[0xffff5c1e0082040d7012407647c47ff01fbf8021c5812f58fd9d6a58043f0a8aeb304d278e2042000016aa401ad3204004206ae47fdbff7fe1effeffffbffe04443d2859fdd2d00143fbfa00fbfea103535fb7effd60e0004205647fdf88211d49d75ecebb012d6fda2c220a1fbf7febfdfe91e041a5f4308050,0xa07c037f8e5a0a0440910800030bf1e720c223b23558090618c2853447120a3fc210b8cc142442201e1004a00006000814401008001420100144004900881e10200077f0040008406020eba02202827b7dc00f81b0104082173fdf7b6dd23e04729ebf4e200408001aeb5bf89022010a0badf23ffbfde0187e5a,0x3dfff194040e4655c6e9e02a00000035ff9000000201c20100102030024080fc0c0488400010bfe33c838883daad92ab8028004600f41014000000a2a0018000520820028fc60000108a03002422094080e0a0209d0d0040501edfa74]⟩,⟨0x800000000000,0x1ffc0003000000000000000000000000000000,0,[0x1dffe50922affce301ded4c000508800014f5ee22ede3fe05ffefbffbc07160eba92d25c510fef7fdf7ff5cf7153c3fbf7b5f53c3d7d4f0f69c095bb486c36c43]⟩,⟨0x800000000000,0xff00003e0000000000000000000000000000000000000,0,[0xbbff9e707675dfbeffef7efdd752a93788dfbe56ba7fe13ec6dfeedbe1f78de6da5bd0094b18701937f54020004200920141eeddf117df17cdba5bed00ca54653b861195bfed4031c0061601320a08492187888f8100fc80223904092ffbb82001002061232dfedff7dc47c0807c800410001bd002000040fb7e,0x1f]⟩,⟨0x800000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003f000000000000000000000000000000000000000000000,0,[0xfbb4f0fb8bcdd25b9396dc232dff7842924ac47807f3e0bf7dd96cb7dbfb1e1599048c5fbdfbdc5bddfbd816]⟩,⟨0x1000000000000,FF,1,[]⟩,⟨0x2000000000000,0x1c003fc000000000000,1,[0x62a1ffc51ff325ffcc350fedec]⟩,⟨0x2000000000000,0x2000000000000000000,0,[0xfffffffeff19ffbfbffbf3e0a28782aa82e12efff731134befebfff7bffffffac406594dd39ecc55422a081c181f80803ed019a241f3801922ffeb515d87a1404e87494014d7feffffff6bffe0200fbf1087f7ff8cf6ff7febff7dffffdb0fe0a578d5db9255fefff61bff7ff7efffeffedefa87375ffe6bfbfb,0x254107b83ffc8d006e957878250d81058a4e0355fe07afdffd7ffff7efffefffffff]⟩,⟨0x2000000000000,0x1c000000000000000000,0,[0x76003dafff91af8008041fe23a37fbf7ff7edd1b0b25dffee6fa2ffbffffdffffffd6ff2ff7fffff7ffffe83148a1070627f70a8d02000087800c0233fd9f1ae37fff7f7ffff7bffd0ffa19d25afdf7e0106effffffff6c20ec82af1ab6d0020ee701bf7ffbf7fdfffbffeffffedef5ffffe62fbfbbfff]⟩,⟨0x2000000000000,0x7e0000000000000000000,0,[0x3937ffb7b64fff00413bc3c7ff3eeffffdfa3a7bfff02fabdffdf9fdeeda7caeafefcffffefffffffeffffff7fffbf77ffffffffffa5304c9dd8240040bfedc83a811ff180083af7ce7fb9ffcff8177ffffffffffff9]⟩,⟨0x2000000000000,0x7ff0003f800000000000000000000,0,[0x62a3e66d55b474f04ff6bfa3bfffcf7efcfd141b7a124f416a0040bf8021df8909fd42d2a0fd51687fa196900186fc427daf5e85faffe4bfdd58]⟩,⟨0x2000000000000,0x780000000000000000000000000000,0,[0x7f5ff7eeabfab7f17ffffaefff56fe2ffaffcffffffff7fffdfefffbfefffffbfdffffefef7fdffe8ffabfd5f9d121ab7df76f7fdfc3c006fff7f1be40361dffbffff1ff9ffbff01eff83e9b94a77f7fff1fe7fbfc062c48dbfeff7c2fefffffe7f7fc1c7bf4549b53ffe7b62354e733b38]⟩,⟨0x2000000000000,0x800000000000000000000000000000,0,[0xd0319ef782e90e3df1fb05e2a71fe0a117fefdfffd808f82ffdfdff72d31cefd0c2a87580248513c68000000002202040490815275112009a50ff4300880000402061012d40d00a27a0708ffbbe1ffffffc2047b30b3bf008418022a820131b502fc18700021000060583efa60010c08bf5010fa0c01e7a60010,0xf611008001fe332660823fdb208001200cc080800450010160001eab1e200b181055010702444030600600d12c83a40904f280406c3009641548148394890ba6ee4e9490f641e006720900866fff30dffe78fbf1ffce03061dbc7eed7011d080fb10d5664787144000218ac0248c072e42eb7ee0979210009640,0x18a001fe32a52204a5847f4064e0612302a44249fe60133816138d84ed88f]⟩,⟨0x2000000000000,0x1ffc00003fff00003fffc0003000000000000000000000000000000,0,[0x1f00022865fff01ffc363ff380e00ef68c8a8033dd771f9fc0bf7fdefe2c0c7ef7b839b7fedf7effbdfbdf7f7efffdffffdf7edfffbffdffbfdffbf39436fdf6aafbe50edff95c627ef6fffffeddfffffef7edf7fffdfdfdfbfeff4e9165fbffbeff1c0a3ff9f6ffe7fed5bbf7fefbdf97bdd39b5aa946d6]⟩,⟨0x2000000000000,0x300000003c0000003f0000003fc000003ff000002000000000000000000000000000000000000000000000000000000,0,[0xf4c6d6]⟩,⟨0x1c000000000000,FF,1,[]⟩,⟨0x20000000000000,0x7c003c0000000000000,1,[0x77ffc7137ff3ff7fbfdfeffbffbffffffffffffdf7dfffbf7ffffffffffbbfdffffbbffffffffff7fdfff7fffffffdffffffff7ffbffbfff7fffdfffffffffeffffbfffffffefffffffffffffffeffff]⟩,⟨0x20000000000000,0x18000000000000000000,0,[0x7f5367afe21feb0daf27fbfdbdffe25a30abfe97ac2d9bfef9f13fbf3f4280d023ffdff749ffbf761407408ff7fffffffbff7ffbfffefffd375ffc4361b6fc9fffefffff5ba0ab9ffbb82bc9fbeffbff7ff7ffbffff7fffdfdf7ff5eddff7f]⟩,⟨0x20000000000000,0x7e0000000000000000000,0,[0xfffffbff27b93c45f30eb8527fe00362047f10d86ff7bd07fffbffa6ffff7efffffffdff8dffff241fd43be07d07fde1a0ffed5b6ebc7fecf7abbb76f1fde4fffffffffffffffffffffffffffffffffffffffffffffffffffffff9ff97ffe7ff3fbffff93ff41c3e0ffa0fc307fffffffffffffffffff3ffffff,0x7fbe64f1050f9cc3a0a1f000f01110d86f9e07fff7e9bfeff7ffffb]⟩,⟨0x20000000000000,0x1ffff0003f800000000000000000000,0,[0xff5211570499010e2215fbfeffa2ef4eefd9fee6fd613fd831febf6fdf81fffdffefffffff87dfc3d87bf0fdffffc3de2da1d801192003bb70076034b77ffdf861f70f7ff]⟩,⟨0x20000000000000,0x7c0002000000000000000000000000000000,0,[0xef0e08f9e14682a11ffc1d8d1f8ffda37082b8f810d0dbc21c108fb8bc0028287018049d0c7acfe8014373f8211fc61ec81fffded8218fbd4367dc244f1ffba5037c4051c0412287c3ea046feffff3d10ef8a3ff9877ffdffffe6e37ef0f62373f823f8c37fbe07cec70e82dbf0ffc09443d286ce0c0050]⟩,⟨0x20000000000000,0x7ff00003ff800000000000000000000000000000000000,0,[0x308fc1d0c71f68d082c00142de1c101f000a0099a18eb3d002839fc101fd903ff7fbfdbffe68203ca1a7709163c6dd2370034008287fdfbefb9a007bdfdf7fdbfbf7fffdefdfff7fdfff3febbfffbef7bf78b1ffffffbefffbbffffff7fbfffedf887f7fdff7befe0bff5fb7f7ef7dfbfedffcd7fe7ed]⟩,⟨0x20000000000000,0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000,0,[0x3bffe777dffe7ee37556fffdfd61308844cf5fb23fbefbcb8050fefeba3a2a6fbfbffbdfdfefbf7bbe96f7bf7bbe]⟩,⟨0x1c0000000000000,FF,1,[]⟩,⟨0x200000000000000,0x1ffc00000000000000000,1,[0xfffffdffffffdffffffffffffeffffffbeffdff7ff7ffdffffbfffeff7ff6f7ffffdfeffbefffff7bfbffffffffffbfefffefffbff7fffbffffffffffffffffffffffffffffbffffbfffcff7fffffffffffffffffffffffffffffffffffffffffff9ffffbfffeffffff7fffffffffffffffffdfffff7fffffffe,0x77ffc76fff3ffedffbeffeffbfffffffffffffffedeffffefbeffbf7fffbfef7ffdefffffff]⟩,⟨0x200000000000000,0x7fc0003ffff0003fe00000000000000000000,0,[0x7fbeff7f7fb3ffbfeffefffffbfdfeffeff7fffefffeffffdffffffff7ffffff7ffffffffffffbffdffffffffffffffdc4ffff04dffdc01fffffbfee47fffdf7feff7f7fbffffdfffffeffffffdfffdf9c03f623ff07f7ff3801ff7ffefffb7ffefffbff3823]⟩,⟨0x200000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003f8000000000000000000000000000000000000,0,[0x1fc137ee0ffff7effeefbfbedffe5eeffe7dbfffbdefddfbffdffffbfffedfffffbfffdffffdfff7ffbffffff7ffefffff79c0fa25f807dfce01fbfeff382ffeffff7fff81eefbef7bf7bbe]⟩,⟨0x1c00000000000000000,FF,1,[]⟩,⟨0x2000000000000000000,0x1c000000000000000000,1,[0x104201c7f5f6fea82181d89400000a0004d24852a4210acdedeb3162bf77911169955f0fc03b8381f0bff7ffff7feffbfffdd8fc7ffffffc7fefffefffffffffffbafffffffe8ff]⟩,⟨0x2000000000000000000,0x1e0000000000000000000,0,[0x24abfdffffbbaff731b72a3945665bcd23254328b7693564565aaebf7fffbfffb0ffffdfffdfffffffffefffbfffffeffff7f7ffefffeffdef]⟩,⟨0x2000000000000000000,0x200000000000000000000,0,[0xa15276ac8aaad7ef6b56f7a60fff2b67407ffc767fdfffbffff64464c2a7fad7ffefdffefffff901867e4c0af71fffffbffdfffeffffefffffdfffffefffffe0310f380fb60360e814003ffc305d080005370c1fffffbff7fffffffffffffbeedffffffeffffffeffefffffffeffbfffffdd17f9ffffffffff7f,0x1b835afe0c3c182fae1739164558ad9d71a57ab2227038311c085a3468d0814]⟩,⟨0x2000000000000000000,0x7fff0003fc00000000000000000000,0,[0x47e8a928a2f4aa29505f0328becbb089745d5ec4debf42280503ee082940fee9c4182b05e0ffb3fc03ffffbffeeffe5c228b2cdfe7fb87ffffffbfbffdbff3fff7ffffff7bfff7fffffb]⟩,⟨0x2000000000000000000,0x7ff00003fffc0003800000000000000000000000000000,0,[0x18e6f89f7b7fffbfdffbbbb7ef7ffeffff5ffe7ef7fbe3e7c4f13465e7d2fd508702950450e92102bfe0554210c9102bfe5e854043a8a027a4a80215d268022ac4207de08a281f7062481ffafc03044940fde0189fff80603fcabc64100fb884ba5258aeba7dbdf7fffefffffffffdffffffb]⟩,⟨0x2000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000,0,[0x3dce4fff9f387eeb1c7a5effeaefffdef7dffbfb77ffdc1cdc1b57befefffcca6a]⟩,⟨0x4000000000000000000,FF,1,[]⟩,⟨0x8000000000000000000,0x1f0000000000000000000,1,[0x1bba56822bfbe47ff8a6a274cff2a32c6971548a197504c540f96cbf7fff7fff7fdfffefdfffffffdff7fffffdfffffffff]⟩,⟨0x8000000000000000000,0x200000000000000000000,0,[0xc228af9123b07ffc9698c07df801fc7b077effffd97c9fadfbf8ffffffffffffffff7fffffffffdff7ffff71ffffe202711d88e704fec2bc5a001063f880a00000befc20bfd9fd89ffbfdfffffffc17f0d329dabf7e50a017ff00a097fffffffb07feffbe91d87fdfbfffff7ffffffddfffffe475e02f8ef7fff,0xc811403045bff0f05e6173917b1dac697c2a0d0838589a00000400140719ed4401a4b5a430a441197df7b6f7]⟩,⟨0x8000000000000000000,0x1ffc0003ffff0003fc00000000000000000000,0,[0x18e6860cfbdbfdffbba0d8f7fffffcc5feef3f45d15021732dfd8ff5e0bcbffbfc6deffe5cf4597ffffbfffffff7ffdfdfbeffffff7ffefffffffffeffefdfffff4088203cfdc7fffbfbfd02500000397e20853a0ff433aa10a5ffe401ddfd43ff4248036fffffcfb98ffefdffedffffef7ffefff7ff]⟩,⟨0x8000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003e0000000000000000000000000000000000000,0,[0x3b2ffef1b77ff7bf35efff37ddddf7]⟩,⟨0x10000000000000000000,FF,1,[]⟩,⟨0x20000000000000000000,0x1c0000000000000000000,1,[0xbdd36cfeec86a6edeec]⟩,⟨0x20000000000000000000,0x200000000000000000000,0,[0xcd08a5408579f777b48d59156557befddecfbebcfa7e957a9f0c7f7bde7c38ff87f7fffdffff67f5efddfffffffffffffffffffffff6cc7aa7c7fdffffeffffffffffffffffffffff4b04ec1f4329ffcb00017097fb682823f9cfbd9e7febfff7f1800fa5553ff8abfffffffbfff7ff878fffdffff7fffffffff,0x3998029669d93dfffb98aee16ae2bcfe7208cfe5f66913df67049350]⟩,⟨0x20000000000000000000,0x7fff0003fc00000000000000000000,0,[0xe8455e1896fe851bb9428d7728f7ffeffe02e21b775effedfdbb1fe2a54dcbdf6f2be3bffffbfffc3efffe947f9121abbe69ffdffffdffeeffffffff7ffffffff]⟩,⟨0x20000000000000000000,0x3f00003fffc0003800000000000000000000000000000,0,[0x1091133dfff83df7feef93bf367dbaf7afbfff9cfda7d57f77ffbfff66fff7dfffbf1bffdfe4fbfc4241dc03503807e01c03a8100d88068360113f7f9ffdfff9509ff884c01d80403c0202da0366e7a0e21feefd6acffe23881b93ff77da0e21ffbef688c40a4ffdf7bfffe7dfce7effff77ffffbbfffffffff]⟩,⟨0x20000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fc00000000000000000000000000000000000000000000,0,[0xcf7fb7f6e953fdbfb703abfdf]⟩,⟨0x1c0000000000000000000,FF,1,[]⟩,⟨0x200000000000000000000,0x400000000000000000000,1,[0xc489988a3fc806421936440a37984ef613fe7791e4d1fe5a0e09cd9391e38fef7bc]⟩,⟨0x200000000000000000000,0x7ff0003f800000000000000000000,0,[0xc3eff450a2a4a142f65429545100a05f11193851f3a0a2cda04bff7eff5d3fefef3ffdbffe7078ae15e8493bcb28c18b3101320102800bf2a43ea8a5542c4bf869400506fe867fdbffebfad20fd0a8ff90fd47f7f0]⟩,⟨0x200000000000000000000,0x80000000000000000000000000000,0,[0xd5fd3f47dfdcffbf6bffcfdebf39ccf043546432049153b97bede699f97ca977fbf8e297ffffff7ffdf7ff7fa7fff7fffffffdfffffff73d563f97e802986a54c058091a5fa1ac1b500414742dfeffeffeffff77ffbfca9b5304928af7fe5afdfe640fe3ef77bf7eeabeaffdeafeca0d979c9ab0f38539d6fdc1,0x7fe8bf4497f]⟩,⟨0x200000000000000000000,0x700000000000000000000000000000,0,[0xffffbfbf77ff94f9f7fffdf3ffff5ff7e4fdffafffff7f8c7fefff8fff3fdfe9feff3ffffcfffffdffffffffff7ffdfffffffffff7ff79fbffffd7ffe07fefecbfeff36ff7753f53dfff5]⟩,⟨0x200000000000000000000,0x800000000000000000000000000000,0,[0x8804c6d408a0001700c07f9578a04a3fa00042880b27f5800ffe9f93c0621f381f40588b9c0fe41c417a0448520fc1a612d0848bf8d010d0620c0956d8d841fed9504fa82cc00227ffcd0cac601f080b0004d021c20284000803c23feda08b19040098d1542080faa310830f8259026c647c1100090042020008,0x83e70c0bffcf1fdc01927dcbdffd0020a17fef19fcfffff7fffd01fbf7ffeefffa389431543ae009208de55423a2a80854a02202101003000020052e55915275024013255e749500428a880322fe1a5888004009b8013ff9510a44283ef0442f0c2f86642a90131240ffd7e018224b87faefd20d0fffefffad54,0x703832305c18681910391a4904b08fe80c9c8610605488493fce012702c271b09db88fec2340002285a0cda4e918c005488a1d2040aff81560ac4020340252a220120800002c7c941000091480280a]⟩,⟨0x200000000000000000000,0x3fffc0003000000000000000000000000000000,0,[0xc27fa8703fff9dfff3fbd24fdeff9ff9e93dffedff9f773fbfcff9fff9fdffffff7ffffffff651dffffdfdfffba7fffffffbffff7bdc2fdb6effe53fddfddf13da6361dd3fff9f1ff767fbb0fff7fffffff3dfffffeff137fbfebbfffffbffffffdff27efffffffe7fdfdff87ffbfb2ffbfd77ff753f53dff0f5,0x2004e7010ffe1d1ce8007ef]⟩,⟨0x200000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff0000000000000000000000000000000000000000000,0,[0x34f3db9defde3f7ffe95436431528085f77210e031087fe47b5ef80ca59f4beec89498c2307ffff3fbfdfffdfffdceef3bfdd5017d7f7df1dffea725841f10]⟩,⟨0x400000000000000000000,FF,1,[0xfbb6b69dd3b69edb9edb3aa7b73aa76b4ffffffb774ecfbb5f5e66]⟩,⟨0x7ff0003f800000000000000000000,FF,1,[0x62289ac3ab97265ab0060032e415e1ffe49bf467b9a8fc4fb549f7a7f7ae7bff67ff6ebed70301f713c003a4af7a3a0540001c0b0007e02e204a2a46815202003a550d07fa1ca800840ce82d07ff425400046e0246eeab9ebccf6fd93d05d2c00576d49fcf20ffe53b44ea8]⟩,⟨0x80000000000000000000000000000,0x1ffc0003f00000000000000000000000000000,1,[0xd6a5adf56dff5dad5ad]⟩,⟨0x80000000000000000000000000000,0xe0000000000000000000000000000000000000,0,[0xfffefffffdfdff0485fffdfff01037f7fff7f0205df0c1031bc1428084043f1f7c1d0efdfbdf7c0634831b2f7e3f7c1a1d7efef8051f40047bfbbfdffbf7bfbf7d1b83a185bc7de0fbf7bef0fc1f65ef8fb20f7fbe17e03f7d83c39ff4db3e1e1cffa7efdf71dc1bdee1d36f1d20bde17bd0784fb2ecf0e13e7e,0xe041ff7]⟩,⟨0x80000000000000000000000000000,0x1fff0000300000000000000000000000000000000000000,0,[0xead6d7f9afbafedb3b021890000987208909040043fd1180480430452e01ffd7ee80c40bff04180010024607f7f9ec402015dabfbdedbbaa441aa89eba420844250b13f84077800106aefc12120807b9ff4141f08b800700e0bc0e]⟩,⟨0x80000000000000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc000020000000000000000000000000000000000000000000000,0,[0x1fdff7ffddfffaaffcd777bcbefef795a95de07f7ef7877dfefdef0bdea7ffbddff1fffbbdff7f3db769aa7db9d29aa67afb5c9debdbab3f9efb92566e5efb79ea5e5dd9d5eda5d0d5ef52]⟩,⟨0x100000000000000000000000000000,FF,1,[]⟩,⟨0x200000000000000000000000000000,0x700003fffc0003c00000000000000000000000000000,1,[0xf53dddf5bbef7bdfad0e7fbdf8d7b5f5bdfbefbfff7bdfffbf7d9dfdfdf7bfff66f7bf0406f02c7ef2027fc0fbdf03b1bedfbfe9c02cff83bfbffdfdfbf03b0ff7fde01d3fc1bfefdfbffc1383dfefd7fffffdffc2ce1dfdffdff79ffeffdefbfdffff0e9c37fbfdbffffefeff7c2c0dffdc3a06fb]⟩,⟨0x200000000000000000000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000,0,[0x3feddfcbbfff857ffbf7c3dbfdff7fff6fb401fdff7f7fefbffeff7ffedefbf7df7ffdfefdefff795fb9ffbfd6edff777bb77fdbdcf73a7dfeffeffba47f7ffcffd7fdf6df7fbfffbfefbfefbbbff7bfefb7dfdea0ffbeeee]⟩,⟨0x400000000000000000000000000000,FF,1,[]⟩,⟨0x800000000000000000000000000000,0x1fc0003000000000000000000000000000000,1,[0x10040012aff7f60197eb822ebcff7fbfc50086e9010ab8adfd60830977b010265bf5820c697bd80a4571ffc1dc5bdf18c6c310a1c043f0bee3bbdf11fbf1f70efbf10a370118bf7fff6f70477ff7244580882ffecbd]⟩,⟨0x800000000000000000000000000000,0x2000000000000000000000000000000000000,0,[0xa3bba4c1df7b4777bd6ddcbae854043f14000003000081a80000202e92a00c2bf141fe8610804081084a2010080f40680a2740e1189207de088070803f923d82fa002189243ff5f00c1180fdf5c782100be49b61ebdf7f400421fb6d4c1235513eeafd55030e0180ff2af2fd706008108158162406f23bdf7e0a,0x182c2541161d2040aff814202010002900010ab10aaa28014ff780d]⟩,⟨0x800000000000000000000000000000,0x30000003fc000003ff000003ffc00003fff00003fc000000000000000000000000000000000000,0,[0x1280000003080283ff420020080121000d01ae2060101f40811fa21200c0010024407fbfac6002015de004c37aa4848d5513fef7f7754a810f003027c02040c100032057e0802000704]⟩,⟨0x800000000000000000000000000000,0x300000003c0000003c00000000000000000000000000000000000000000000000000000000000000000000000000000,0,[]⟩,⟨0x7c0003000000000000000000000000000000,FF,1,[0x7a91fffc0edd7fff3fccbbe0dd21daef4b7a1befadfa5ef7effffb063f5defe365d86f83ddfdfff7c7dfc5f61e2fdfdffdf7fffb2f61df65efa7dbdeabfdef4affdf7befffdfff7a57f7fffefe977efdfdfffa5defdef49f7bffdf7c4fdf9f16fbc00909f008125777a0e]⟩,⟨0x7800000000000000000000000000000000000,FF,1,[0x6221a869fbdc1cde00e86a4dfefbbbab74affc44026b093c1bcbbef8f7e78b16fde8277fb5ef4ae2aa14fdee0e6f58d2f75f713affcaf189f71ed9f7efceee91313d3759ce0e6dbfb6]⟩,⟨0x1f00003f8000000000000000000000000000000000000,FF,1,[0xfefbde876f7da0ffdfeeff7bba57ad7b7f7dddf5833ee75b7adbdffdafbaffeeddfeefedf777df6b7ffedbfb4b6abdb6d6f018e83bd06c5dbdf4c2feffbde06c3df70efbdfedeff7f7f77ffdf777bffba214fdf7afff7f61ffefbe5effbfbaefdfbfde40f16f7ffbf7efbf2e809e29bf7eff7dfbddf4a10545de,0x7db5b4fbdde]⟩,⟨0x300000003c0000003f0000003fc000003ff000003ffc00003fe00000000000000000000000000000000000000000000,FF,1,[0x7ddfdb7dedbf77dfdb4b69e75ffcac6a13f6cb3fdfcd3856a9d3ebceb02854d408024202240d777eedc5283a0a28b5ddef7bbba9f77df7deef7bbb56d5e]⟩]
set_option maxHeartbeats 0 in
theorem c61_0:o61 (zG l61 0):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_1:o61 (zG l61 1):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_2:o61 (zG l61 2):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_3:o61 (zG l61 3):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_4:o61 (zG l61 4):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_5:o61 (zG l61 5):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_6:o61 (zG l61 6):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_7:o61 (zG l61 7):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_8:o61 (zG l61 8):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_9:o61 (zG l61 9):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_10:o61 (zG l61 10):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_11:o61 (zG l61 11):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_12:o61 (zG l61 12):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_13:o61 (zG l61 13):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_14:o61 (zG l61 14):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_15:o61 (zG l61 15):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_16:o61 (zG l61 16):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_17:o61 (zG l61 17):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_18:o61 (zG l61 18):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_19:o61 (zG l61 19):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_20:o61 (zG l61 20):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_21:o61 (zG l61 21):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_22:o61 (zG l61 22):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_23:o61 (zG l61 23):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_24:o61 (zG l61 24):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_25:o61 (zG l61 25):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_26:o61 (zG l61 26):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_27:o61 (zG l61 27):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_28:o61 (zG l61 28):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_29:o61 (zG l61 29):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_30:o61 (zG l61 30):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_31:o61 (zG l61 31):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_32:o61 (zG l61 32):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_33:o61 (zG l61 33):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_34:o61 (zG l61 34):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_35:o61 (zG l61 35):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_36:o61 (zG l61 36):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_37:o61 (zG l61 37):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_38:o61 (zG l61 38):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_39:o61 (zG l61 39):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_40:o61 (zG l61 40):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_41:o61 (zG l61 41):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_42:o61 (zG l61 42):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_43:o61 (zG l61 43):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_44:o61 (zG l61 44):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_45:o61 (zG l61 45):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_46:o61 (zG l61 46):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_47:o61 (zG l61 47):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_48:o61 (zG l61 48):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_49:o61 (zG l61 49):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_50:o61 (zG l61 50):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_51:o61 (zG l61 51):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_52:o61 (zG l61 52):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_53:o61 (zG l61 53):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_54:o61 (zG l61 54):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_55:o61 (zG l61 55):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_56:o61 (zG l61 56):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_57:o61 (zG l61 57):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_58:o61 (zG l61 58):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_59:o61 (zG l61 59):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_60:o61 (zG l61 60):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_61:o61 (zG l61 61):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_62:o61 (zG l61 62):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_63:o61 (zG l61 63):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_64:o61 (zG l61 64):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_65:o61 (zG l61 65):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_66:o61 (zG l61 66):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_67:o61 (zG l61 67):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_68:o61 (zG l61 68):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_69:o61 (zG l61 69):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_70:o61 (zG l61 70):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_71:o61 (zG l61 71):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_72:o61 (zG l61 72):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_73:o61 (zG l61 73):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_74:o61 (zG l61 74):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_75:o61 (zG l61 75):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_76:o61 (zG l61 76):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_77:o61 (zG l61 77):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_78:o61 (zG l61 78):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_79:o61 (zG l61 79):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_80:o61 (zG l61 80):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_81:o61 (zG l61 81):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_82:o61 (zG l61 82):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_83:o61 (zG l61 83):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_84:o61 (zG l61 84):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_85:o61 (zG l61 85):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_86:o61 (zG l61 86):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_87:o61 (zG l61 87):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_88:o61 (zG l61 88):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_89:o61 (zG l61 89):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_90:o61 (zG l61 90):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_91:o61 (zG l61 91):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_92:o61 (zG l61 92):=by decide +kernel
set_option maxHeartbeats 0 in
theorem c61_93:o61 (zG l61 93):=by decide +kernel
theorem f61:mFull l61=true:=by decide +kernel
section Soundness
lemma bR(c e t:O):(@rec (λ_=>O) e t c:O)=bif c then t else e:=by cases c<;>rfl
lemma nl(a b:ℕ):land a b=a&&&b:=rfl
lemma no(a b:ℕ):lor a b=a|||b:=rfl
lemma nx(a b:ℕ):xor a b=a^^^b:=rfl
lemma gt(a b:ℕ):add a b=a+b:=rfl
lemma gq(a b:ℕ):shiftLeft a b=a<<<b:=rfl
lemma gx(a b:ℕ):shiftRight a b=a>>>b:=rfl
lemma b8(n:ℕ)(f:ℕ->O):st n f=f n:=by cases n<;>rfl
lemma y5{α:Type}(n:ℕ)(f:ℕ->α):bv n f=f n:=by cases n<;>rfl
lemma y3{x y:ℕ}(h:x≠y):beq x y=false:=Bool.eq_false_iff.2 λc=>h (qE c)
lemma F0(ra rb:ℕ)(d:O):r5 ra rb d=j8 ra rb d:=by unfold r5 j8;cases ble ra rb<;>cases d<;>simp[CN]
lemma P5(v:J WS):E9 v=v.length:=by
 induction v with|nil=>rfl|cons _ _ ih=>exact congrArg Nat.succ ih
lemma dw(v:J WS):∀k:J WS->O,cz v k=k v:=by
 induction v with
 | nil=>intro k;rfl
 | cons w t ih=>intro k;cases w with|mk tt tc f e sp c r=>change st tt (λtt=>st tc (λtc=>st f (λf=>st e (λe=>st sp (λsp=>st c (λc=>st r (λr=>cz t (λrs=>k (⟨tt,tc,f,e,sp,c,r⟩::rs)))))))))=_;simp only[b8];exact ih (λrs=>k (⟨tt,tc,f,e,sp,c,r⟩::rs))
lemma et(P:J J0):∀k:J J0->O,eu P k=k P:=by
 induction P with
 | nil=>intro k;rfl
 | cons e t ih=>intro k;cases e with|mk a b c=>change st a (λa=>st b (λb=>st c (λc=>eu t (λrs=>k (⟨a,b,c⟩::rs)))))=_;simp only[b8];exact ih (λrs=>k (⟨a,b,c⟩::rs))
lemma d5(x y:J XS):g6 x y=x++y:=by
 induction x with|nil=>rfl|cons e t ih=>exact congrArg (e::·) ih
lemma gd(L:J ℕ):pL L=pk L.length (λj=>L.getD j 0):=by
 induction L with
 | nil=>rfl
 | cons d t ih=>have c:pL (d::t)=pL t*16+d:=(by unfold pL;dsimp only;rw[gt,gq,CN]);rw[c,ih];rfl
lemma Y2{α β:Type}{f:α->β}{L:J α}(h:(L.map f).Nodup) :
  ∀a∈L,∀b∈L,f a=f b->a=b:=by
 induction L with
 | nil=>simp
 | cons x t ih=>rw[BM,BU] at h;intro a e b hb c;rcases mC1 e with rfl|ha';{rcases mC1 hb with rfl|hb';{rfl};{exact absurd (c▸mM hb') h.1}};{rcases mC1 hb with rfl|hb';{exact absurd (c.symm▸mM ha') h.1};{exact ih h.2 a ha' b hb' c}}
lemma n8(i j:ℕ):(1<<<i).testBit j=decide (j=i):=by
  rw[Nat.testBit_shiftLeft];by_cases e:i≤j
  · have h:j≥i:=e;simp only[h,decide_true,AN]
    cases q:j-i with
    | zero => have:j=i:=by omega
              subst this;simp
    | succ m => have c:j≠i:=by omega
                simp[c,Nat.testBit_succ]
  · have c:j≠i:=by omega
    simp[e,c]
lemma y0(x i:ℕ):beq (land x (1<<<i)) 0=!x.testBit i:=by
 cases h:x.testBit i;{simp only[CT];have e:x&&&(1<<<i)=0:=(by apply tE;intro j;rw[AA,n8,AD];by_cases m:j=i;{subst m;simp[h]};{simp[m]});change beq (x&&&(1<<<i)) 0=true;rw[e];rfl}
 · simp only[CS]
   have c:x&&&(1<<<i)≠0:=by
    intro e
    have:=congrArg (λn=>n.testBit i) e
    rw[AA,n8,h,AD] at this;simp at this
   exact y3 c
lemma g2{m i:ℕ}(e:m<2^NCELLS)(h:m.testBit i=true):i<NCELLS:=by by_contra j;have c:=nLT (lTL e (nPL (by omega) (nNG j)));rw[h] at c;exact bN c
lemma d9{a b m k:ℕ}(hb:b<2^m) :
   (a*2^m+b).testBit k=if k<m then b.testBit k else a.testBit (k-m):=by
 by_cases j:k<m
 · rw[iL j,AX,AX];have q:m=k+(m-k-1+1):=(by omega)
   have e:2^m=2^k*(2^(m-k-1)*2):=by
    conv_lhs=>rw[q]
    rw[Nat.pow_add,BE]
   have c:(a*2^m+b)/2^k=a*2^(m-k-1)*2+b/2^k:=by
    rw[e,show a*(2^k*(2^(m-k-1)*2))+b=b+2^k*(a*2^(m-k-1)*2) by ring,
     Nat.add_mul_div_left _ _ (two_pow_pos k),BF]
   rw[c,BF,Nat.add_mul_mod_self_right]
 · rw[iR j,AX,AX];have h:k=m+(k-m):=(by omega)
   have c:(a*2^m+b)/2^k=a/2^(k-m):=by
    conv_lhs=>rw[h]
    rw[Nat.pow_add,<- Nat.div_div_eq_div_mul,show a*2^m+b=b+2^m*a by ring,Nat.add_mul_div_left _ _ (two_pow_pos m),nDL hb,BB]
   rw[c]
lemma j6{a b:ℕ}(h:beq (land a b) 0=false) :
  ∃k,a.testBit k=true/\b.testBit k=true:=by
 by_contra hall;push Not at hall
 have e:a&&&b=0:=by
  apply tE;intro k;rw[AA,AD];cases c:a.testBit k;{simp}
  . have:=hall k c;cases hb:b.testBit k<;>simp_all
 change beq (a&&&b) 0=false at h;rw[e] at h;exact bN h
def e6(p:ℕ->J ℕ->(ℕ->J ℕ->O)->O):Prop:=∀cur ws k,p cur ws k=true->∃c' w',k c' w'=true
lemma e6.ret:e6 (λcur ws k=>k cur ws):=λcur ws _ h=>⟨cur,ws,h⟩
lemma e6.false:e6 (λ_ _ _=>false):=λ_ _ _ h=>bN h
lemma V3{cur:ℕ}{ws:J ℕ}{f:ℕ->J ℕ->O}(h:Q6 cur ws f=true) :
   ∃w ws',f w ws'=true:=by
 unfold Q6 at h;cases h1:beq cur 1<;>simp only[h1] at h
 {exact ⟨cur,ws,h⟩}
 · cases ws with
   | nil=>exact bN h
   | cons w ws'=>exact ⟨w,ws',h⟩
lemma p6{cur:ℕ}{ws:J ℕ}{k:O->ℕ->J ℕ->O}(h:da cur ws k=true) :
  ∃b c' w',k b c' w'=true:=by
 obtain ⟨w,ws',e⟩:=V3 h;simp only[b8] at e;exact ⟨_,_,ws',e⟩
lemma y6 {p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀x∈e,e6 (p x)):e6 (λcur ws k=>aj p e k cur ws):=by
 induction e with
 | nil=>exact e6.ret
 | cons c t ih=>intro cur ws k h;obtain ⟨r,m,h1⟩:=j c (by simp) cur ws _ h;exact ih (λx q=>j x (by simp[q])) r m k h1
lemma C2{p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}{e:J XS}(m:∀x∈e,e6 (p x)){cur:ℕ}{ws:J ℕ}{k:ℕ->J ℕ->O}(h:aj p e k cur ws=true) :
  ∀x∈e,∃q j k1,p x q j k1=true:=by
 induction e generalizing cur ws with
 | nil=>intro x hx;simp at hx
 | cons c t ih=>intro x hx;rcases mC1 hx with rfl|hx;{exact ⟨cur,ws,_,h⟩};{obtain ⟨q,j,h1⟩:=m c (by simp) cur ws _ h;exact ih (λy r=>m y (by simp[r])) h1 x hx}
lemma E1 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀a∈e,∀b∈e,e6 (h a b)):e6 (λcur ws k=>Z5 h e k cur ws):=by
 induction e with
 | nil=>exact e6.ret
 | cons a r ih=>intro cur ws k w;obtain ⟨z,m,h1⟩:=y6 (λc v=>j a (by simp) c (by simp[v])) cur ws _ w;exact ih (λx t y q=>j x (by simp[t]) y (by simp[q])) z m k h1
lemma V9{h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}{j:J XS}(hh:∀a∈j,∀b∈j,e6 (h a b)){cur:ℕ}{ws:J ℕ}{k:ℕ->J ℕ->O}(h0:Z5 h j k cur ws=true) :
  ∀a∈j,∀b∈j,a≠b->(∃t q w,h a b t q w=true)\/(∃t q w,h b a t q w=true):=by
 induction j generalizing cur ws with
 | nil=>intro a z;simp at z
 | cons x r ih=>have e:∀c∈r,e6 (h x c):=λc hc=>hh x (by simp) c (by simp[hc]);intro a z b hb m;rcases mC1 z with rfl|ha';{rcases mC1 hb with rfl|hb';{exact absurd rfl m};{exact lI (C2 e h0 b hb')}};{rcases mC1 hb with rfl|hb';{exact lR (C2 e h0 a ha')};{obtain ⟨t,q,h1⟩:=y6 e cur ws _ h0;exact ih (λu hu v hv=>hh u (by simp[hu]) v (by simp[hv])) h1 a ha' b hb' m}}
def a5(m:ℕ):J ℕ:=(range NCELLS).foldr (λi c=>if m.testBit i then i::c else c) []
lemma b4(m:ℕ):a3 m=(a5 m).map (λi=>1<<<i):=by
 unfold a3 a5
 suffices ∀L:J ℕ,L.foldr (λi c=>if m.testBit i then (1<<<i)::c else c) [] =
  (L.foldr (λi c=>if m.testBit i then i::c else c) []).map (λi=>1<<<i) from this _
 intro L;induction L with
 | nil=>rfl
 | cons a t ih=>simp only[List.foldr_cons];split_ifs<;>simp[ih]
lemma b7(m:ℕ)(i:ℕ):i∈a5 m↔i<NCELLS/\m.testBit i=true:=by
 unfold a5
 suffices ∀L:J ℕ,i∈L.foldr (λj c=>if m.testBit j then j::c else c) []↔i∈L/\m.testBit i=true by
  simpa[List.mem_range] using this (range NCELLS)
 intro L;induction L with
 | nil=>simp
 | cons a t ih=>simp only[List.foldr_cons,BK];split_ifs with e;{simp only[BK,ih];constructor;{rintro (rfl|⟨h1,h2⟩);exact ⟨lI rfl,e⟩;exact ⟨lR h1,h2⟩};{rintro ⟨rfl|h1,h2⟩;exact lI rfl;exact lR ⟨h1,h2⟩}};{rw[ih];constructor;{rintro ⟨h1,h2⟩;exact ⟨lR h1,h2⟩};{rintro ⟨rfl|h1,h2⟩;exact absurd h2 e;exact ⟨h1,h2⟩}}
lemma d3 (c:J ℕ) (m k:ℕ) : (a4 (c.map (fun i=>1<<<i)) m).testBit k =
      if hk:k<c.length then m.testBit (c[k]) else false:=by
  induction c generalizing k with
  | nil=>simp[a4]
  | cons i ps ih =>
    have e:a4 ((i::ps).map (λj=>1<<<j)) m =
        a4 (ps.map (λj=>1<<<j)) m*2^1+(@rec (λ_=>ℕ) 0 1 (m.testBit i)):=by
      rw[BM];unfold a4;dsimp only;rw[y0,Bool.not_not,gt,gq,CN]
    rw[e];have q:(@rec (λ_=>ℕ) 0 1 (m.testBit i))<2^1:=(by cases m.testBit i<;>decide)
    rw[d9 q]
    cases k with
    | zero => simp only[↓reduceIte,CC,zero_lt_succ,↓reduceDIte,CX]
              cases m.testBit i<;>decide
    | succ k'=>simp only[show ¬(k'+1<1) by omega,↓reduceIte,Nat.add_sub_cancel,CC];rw[ih k'];by_cases h:k'<ps.length;{simp[h,Nat.succ_lt_succ h]};{simp[h,show ¬(k'+1<ps.length+1) by omega]}
lemma A7(bits:J ℕ)(m:ℕ):a4 bits m<2^bits.length:=by
 induction bits with
 | nil=>simp[a4]
 | cons b bs ih=>
  have c:a4 (b::bs) m=a4 bs m*2+(@rec (λ_=>ℕ) 0 1 (Bool.not (beq (land m b) 0))):=(by unfold a4;dsimp only;rw[gt,gq,CN]);have e:(@rec (λ_=>ℕ) 0 1 (Bool.not (beq (land m b) 0)))≤1:=(by cases Bool.not (beq (land m b) 0)<;>decide)
  rw[c,CC,BE];omega
lemma j7(m k:ℕ) :
  (a4 (a3 m) m).testBit k=decide (k<(a5 m).length):=by
 rw[b4,d3];split_ifs with hk;{have c:(a5 m)[k]∈a5 m:=gM hk;rw[(b7 m _).1 c |>.2];simp[hk]};{simp[hk]}
lemma F2(c:J ℕ)(a b:ℕ) : a4 (c.map (λi=>1<<<i)) (a&&&b) =
  a4 (c.map (λi=>1<<<i)) a&&&a4 (c.map (λi=>1<<<i)) b:=by
 apply tE;intro k;rw[AA,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_and a b (c[k])};{rfl}
lemma H5(c:J ℕ)(a b:ℕ) : a4 (c.map (λi=>1<<<i)) (a|||b) =
  a4 (c.map (λi=>1<<<i)) a|||a4 (c.map (λi=>1<<<i)) b:=by
 apply tE;intro k;rw[AB,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_or a b (c[k])};{rfl}
lemma t9(tc b:ℕ)(bs:J ℕ) :
  a6 tc (b::bs)=a6 (tc>>>1) bs*2^GS+(tc&&&1):=by
 unfold a6;dsimp only;rw[gt,gq,nl,gx,CN]
lemma p4(bs:J ℕ):a6 0 bs=0:=by
 induction bs with
 | nil=>rfl
 | cons b t ih=>rw[t9];simp[ih]
lemma k9(tc:ℕ)(bits:J ℕ)(k:ℕ) : (a6 tc bits).testBit k =
    (decide (k/GS<bits.length)&&decide (k %GS=0)&&tc.testBit (k/GS)):=by
 induction bits generalizing tc k with
 | nil=>simp[a6]
 | cons b bs ih=>
  rw[t9];have h2:tc&&&1<2^GS:=(by rw[AZ];have v:2≤2^GS:=(by norm_num [GS]);have j:=mod_lt tc (by decide:0<2);omega);rw[d9 h2];by_cases q:k<GS
  · rw[iL q];have h:k/GS=0:=nDL q;have c:k %GS=k:=nML q;rw[h,c,CC];simp only[zero_lt_succ,decide_true,AN]
    cases k with
    | zero=>simp
    | succ k'=>
     have j:tc %2<2^(k'+1):=by
      have:2≤2^(k'+1):=Nat.le_self_pow (by omega) 2
      have:=mod_lt tc (by decide:0<2);omega
     rw[AZ,nLT j];simp
  {rw[iR q];have r:GS≤k:=nNG q;have m:0<GS:=(by norm_num [GS]);have h:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div m r).symm;have c:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod r).symm;rw[ih (tc>>>1) (k-GS),c,AV,CC];have t:1+(k-GS)/GS=k/GS:=(by omega);rw[t];have e:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[<- h];simp);rw[e]}
lemma c9(tc y:ℕ)(bits:J ℕ)(hy:y<2^GC) : a6 tc bits*y<2^(GS*bits.length)/\∀k,(a6 tc bits*y).testBit k =
    (decide (k/GS<bits.length)&&tc.testBit (k/GS)&&y.testBit (k %GS)):=by
 induction bits generalizing tc with
 | nil=>refine ⟨by simp[a6],λk=>by simp[a6]⟩
 | cons b bs ih=>
  obtain ⟨ih_lt,ih_bit⟩:=ih (tc>>>1);have c:a6 tc (b::bs)*y=(a6 (tc>>>1) bs*y)*2^GS+(tc&&&1)*y:=(by rw[t9];ring);have r:(tc&&&1)*y<2^GC:=(by rw[AZ];rcases Nat.mod_two_eq_zero_or_one tc with h|h<;>rw[h]<;>simp[hy])
  have t:(tc&&&1)*y<2^GS:=lt_trans r (by norm_num [GC,GS]);constructor;{rw[c,CC];have v:2^(GS*(bs.length+1))=2^(GS*bs.length)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);have a1:a6 (tc>>>1) bs*y+1≤2^(GS*bs.length):=ih_lt;have hm:=Nat.mul_le_mul_right (2^GS) a1;rw[Nat.add_mul,BD] at hm;rw[v];omega}
  · intro k;rw[c,d9 t];by_cases x:k<GS
    · rw[iL x];have q:k/GS=0:=nDL x;have e:k %GS=k:=nML x;rw[q,e,CC];simp only[zero_lt_succ,decide_true,AN];rw[AZ,Nat.testBit_zero]
      cases h0:tc %2 with
      | zero=>simp
      | succ m=>have hm:m=0:=(by have:=mod_lt tc (by decide:0<2);omega);subst hm;simp
    {rw[iR x];have z:GS≤k:=nNG x;have w:0<GS:=(by norm_num [GS]);have q:(k-GS)/GS+1=k/GS:=(by have:=Nat.div_eq_sub_div w z;omega);have e:(k-GS) %GS=k %GS:=(by have:=Nat.mod_eq_sub_mod z;omega);rw[ih_bit (k-GS),e,AV,CC];have a0:1+(k-GS)/GS=k/GS:=(by omega);rw[a0];have j:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[<- q];simp);rw[j]}
lemma t4(a b:ℕ)(bits:J ℕ) :
  a6 (a|||b) bits=a6 a bits|||a6 b bits:=by
 apply tE;intro k;rw[AB,k9,k9,k9,AB];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma X2(a b:ℕ)(bits:J ℕ) :
  a6 (a&&&b) bits=a6 a bits&&&a6 b bits:=by
 apply tE;intro k;rw[AA,k9,k9,k9,AA];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma m5(tc:ℕ)(bits:J ℕ)(j:bits.length≤24) :
  a6 tc bits %GAllY=tc %2^bits.length:=by
 have h:∀(bs:J ℕ) (c:ℕ),a6 c bs %GAllY=(c %2^bs.length) %GAllY:=by
  intro bs;induction bs with
  | nil=>intro c;simp[a6,Nat.mod_one]
  | cons b t ih=>
   intro c;rw[t9,CC];have m:2^GS %GAllY=2:=(by norm_num [GS,GAllY]);have e:(c/2 %2^t.length)*2+c %2=c %2^(t.length+1):=(by have h1:=nDM (c %(2*2^t.length)) 2;rw[Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at h1;rw[BE,Nat.mul_comm (2^t.length) 2];linarith)
   calc (a6 (c>>>1) t*2^GS+(c&&&1)) %GAllY
     = ((a6 (c>>>1) t %GAllY)*(2^GS %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[Nat.add_mod,Nat.mul_mod])
    _=(((c>>>1) %2^t.length %GAllY)*(2 %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[ih (c>>>1),m,nML (by norm_num [GAllY]:2<GAllY)])
    _=((c>>>1 %2^t.length)*2+(c&&&1)) %GAllY:=(by rw[<- Nat.mul_mod,<- Nat.add_mod])
    _=(c %2^(t.length+1)) %GAllY:=(by rw[AY,Nat.pow_one,AZ,e])
 rw[h bits tc];have q:tc %2^bits.length<GAllY:=(by have h1:=mod_lt tc (two_pow_pos bits.length);have h2:2^bits.length≤2^24:=nPL (by omega) j;have h3:2^24<GAllY:=(by norm_num [GAllY]);omega);exact nML q
def T1:ℕ->ℕ
 | 0=>0
 | n+1=>(T1 n<<<GS)+((1<<<GC)-1)
def P8:ℕ->ℕ
 | 0=>0
 | n+1=>(P8 n<<<GS)+(1<<<GC)
lemma gb:gv=T1 24:=by decide
lemma gp:jb=P8 24:=by decide
lemma dv(n j:ℕ):(P8 n).testBit j=(decide (j/GS<n)&&decide (j %GS=GC)):=by
 induction n generalizing j with
 | zero=>simp[P8]
 | succ n ih=>
  have m:P8 (n+1)=P8 n*2^GS+(1<<<GC):=(by rw[show P8 (n+1)=(P8 n<<<GS)+(1<<<GC) from rfl,CN]);have t:1<<<GC<2^GS:=(by rw[CN,BD];norm_num [GC,GS]);rw[m,d9 t];by_cases h:j<GS;{rw[iL h,n8,nDL h,nML h];simp}
  · rw[iR h,ih (j-GS)];have q:GS≤j:=nNG h;have c:0<GS:=(by norm_num [GS]);have r:(j-GS)/GS+1=j/GS:=(Nat.div_eq_sub_div c q).symm;have e:(j-GS) %GS=j %GS:=(Nat.mod_eq_sub_mod q).symm;rw[e]
    have:decide ((j-GS)/GS<n)=decide (j/GS<n+1):=(by rw[<- r];simp)
    rw[this]
lemma ak(n:ℕ):∀u<2^(GS*n),(∀r<n,u.testBit (GS*r+GC)=false)->∀k,(((u+T1 n)&&&P8 n)>>>GC).testBit k =
    (decide (k/GS<n)&&decide (k %GS=0)&&decide (∃c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
 have c2:GS=26:=rfl;have c3:GC=25:=rfl;have e2:2^GS=2*2^GC:=(by norm_num [GS,GC]);have e:2^GC<2^GS:=(by norm_num [GC,GS])
 induction n with
 | zero=>intro u hu _ k;have e3:u=0:=(by simp at hu;exact hu);subst e3;simp[T1,P8]
 | succ n ih=>
  intro u hu x k;set uhi:=u/2^GS;set ulo:=u %2^GS
  have j:u=uhi*2^GS+ulo:=by
    have:=nDM u (2^GS);change u=u/2^GS*2^GS+u %2^GS;linarith
  have h:ulo<2^GC:=(by have e1:u.testBit GC=false:=(by simpa using x 0 (zero_lt_succ n));have b0:ulo<2^GS:=mod_lt u (two_pow_pos GS);have c5:ulo.testBit GC=false:=(by rw[j,d9 b0,iL (by omega:GC<GS)] at e1;exact e1);by_contra ch;have e0:2^GC≤ulo:=nNG ch;have m:ulo/2^GC=1:=Nat.div_eq_of_lt_le e0 (by rw[<- e2];exact b0);rw[AX,m] at c5;simp at c5);have a1:uhi<2^(GS*n):=(by have cs:2^(GS*(n+1))=2^(GS*n)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);rw[cs] at hu;exact Nat.div_lt_of_lt_mul (by linarith));have c0:∀r<n,uhi.testBit (GS*r+GC)=false:=(by intro r hr;have hg:=x (r+1) (Nat.succ_lt_succ hr);rw[j,d9 (lt_trans h e)] at hg;have ch:¬(GS*(r+1)+GC<GS):=(by rw[c2,c3];omega);rw[iR ch] at hg;have ax:GS*(r+1)+GC-GS=GS*r+GC:=(by rw[c2,c3];omega);rwa[ax] at hg);have ca:(1<<<GC)-1=2^GC-1:=(by rw[CN,BD]);have a2:ulo+((1<<<GC)-1)<2^GS:=(by rw[ca];omega);have cm:u+T1 (n+1)=(uhi+T1 n)*2^GS+(ulo+((1<<<GC)-1)):=(by rw[show T1 (n+1)=(T1 n<<<GS)+((1<<<GC)-1) from rfl,CN,j];ring);have dm:P8 (n+1)=P8 n*2^GS+(1<<<GC):=(by rw[show P8 (n+1)=(P8 n<<<GS)+(1<<<GC) from rfl,CN]);have b2:((ulo+((1<<<GC)-1))&&&(1<<<GC)).testBit GC=decide (ulo≠0):=(by rw[AA,n8];simp only[decide_true,CP];rw[AX,ca];by_cases h0:ulo=0;{rw[h0,BB,nDL (by have:=two_pow_pos GC;omega)];simp};{have w:0<ulo:=Nat.pos_of_ne_zero h0;have m:(ulo+(2^GC-1))/2^GC=1:=Nat.div_eq_of_lt_le (by have:=two_pow_pos GC;omega) (by omega);simp[h0,m]});have bs:1<<<GC<2^GS:=(by rw[CN,BD];exact e);rw[AV,AA,cm,dm,d9 a2,d9 bs];by_cases d2:k=0
  · subst d2;have d1:GC+0<GS:=(by omega);rw[iL d1,iL d1];simp only[BA,Nat.zero_div,zero_lt_succ,decide_true,Nat.zero_mod,AN,Nat.mul_zero];rw[← AA,b2]
    congr 1;apply propext;constructor
    · intro e4;by_contra hall;push Not at hall;apply e4;apply tE;intro c;rw[AD];by_cases hc:c<GC;{have a0:=hall c hc;simp only[BB] at a0;rw[j,d9 (lt_trans h e),iL (by omega:c<GS)] at a0;cases c1:ulo.testBit c<;>simp_all}
      {exact nLT (lTL h (nPL (by omega) (nNG hc)))}
    {rintro ⟨c,hc,a0⟩ h0;simp only[BB] at a0;have z:(0:ℕ)<2^GS:=two_pow_pos GS;rw[j,h0,d9 z,iL (by omega:c<GS)] at a0;simp at a0}
  · by_cases c4:k<GS
    · have t:¬(GC+k<GS):=by omega
      rw[iR t,iR t,dv];have cb:GC+k-GS=k-1:=(by rw[c3,c2];omega);have cd:(GC+k-GS) %GS=k-1:=(by rw[cb];exact nML (by omega));have cx:k-1≠GC:=(by rw[c3,c2] at *;omega);have cc:k %GS=k:=nML c4;rw[cd,cc];simp[cx,d2]
    · have t:¬(GC+k<GS):=by omega
      rw[iR t,iR t];have q:GS≤k:=nNG c4;have ax:GC+k-GS=GC+(k-GS):=(by omega);rw[ax,<- AA,<- AV,ih uhi a1 c0 (k-GS)];have w:0<GS:=(by omega);have m:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div w q).symm;have d0:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod q).symm;rw[d0];have b1:decide ((k-GS)/GS<n)=decide (k/GS<n+1):=(by rw[<- m];simp);rw[b1]
      congr 1;congr 1
      apply propext;constructor<;>rintro ⟨c,hc,c1⟩<;>refine ⟨c,hc,?_⟩
      · rw[j,d9 (lt_trans h e)];have bh:1≤k/GS:=Nat.div_pos q w;have v:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS bh;rw[BC] at this;omega);rw[iR v]
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[<- m,Nat.mul_add,BC];omega)
        rwa[this]
      · rw[j,d9 (lt_trans h e)] at c1;have bh:1≤k/GS:=Nat.div_pos q w;have v:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS bh;rw[BC] at this;omega);rw[iR v] at c1
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[<- m,Nat.mul_add,BC];omega)
        rwa[this] at c1
lemma F9{u:ℕ}{bits:J ℕ}(a0:bits.length≤24)(bh:u<2^(GS*bits.length))(hg:∀r<bits.length,u.testBit (GS*r+GC)=false) : (a9 u=a6 (a9 u %GAllY) bits) /\
  ∀r<bits.length,(a9 u %GAllY).testBit r=decide (∃c<GC,u.testBit (GS*r+c)=true):=by
 have b2:u<2^(GS*24):=lTL bh (nPL (by omega) (Nat.mul_le_mul_left GS a0));have c1:∀r<24,u.testBit (GS*r+GC)=false:=λr hr=>(by by_cases v:r<bits.length;{exact hg r v};{exact nLT (lTL bh (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG v);omega)))})
 have c3:∀k,(a9 u).testBit k =
   (decide (k/GS<24)&&decide (k %GS=0)&&decide (∃c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;unfold a9;rw[gb,gp];exact ak 24 u b2 c1 k
 have q:∀k,(a9 u).testBit k =
   (decide (k/GS<bits.length)&&decide (k %GS=0)&&decide (∃c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;rw[c3 k];by_cases v:k/GS<bits.length;{simp[v,lTL v a0]};{simp only[v,decide_false,AP];have b1:¬∃c<GC,u.testBit (GS*(k/GS)+c)=true:=(by rintro ⟨c,hc,ca⟩;have c0:u<2^(GS*(k/GS)+c):=lTL bh (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG v);omega));have h0:=nLT c0;rw[ca] at h0;exact bN h0);simp[b1]}
 have bs:∀(f:ℕ->O) (L:J ℕ) (r:ℕ),(L.foldr (λj a1=>bif f j then a1|||(1<<<j) else a1) 0).testBit r =
   (decide (r∈L)&&f r):=by
  intro f L r;induction L with
  | nil=>simp
  | cons a t ih=>simp only[List.foldr_cons,BK];cases c2:f a;{simp only[AG,ih];by_cases x:r=a;{subst x;simp[c2]};{simp[x]}};{simp only[AH,AB,ih,n8];by_cases x:r=a;{subst x;simp[c2]};{simp[x]}}
 let xc:=(range bits.length).foldr (λr a1=>bif (a9 u).testBit (GS*r) then a1|||(1<<<r) else a1) 0;have e:∀r,xc.testBit r=(decide (r<bits.length)&&(a9 u).testBit (GS*r)):=λr=>(by have h:=bs (λj=>(a9 u).testBit (GS*j)) (range bits.length) r;change xc.testBit r=_ at h;simp only[List.mem_range] at h;exact h);have w:a9 u=a6 xc bits:=(by apply tE;intro k;rw[q k,k9,e (k/GS),q (GS*(k/GS))];have z:0<GS:=(by norm_num [GS]);simp only[Nat.mul_div_cancel_left _ z,Nat.mul_mod_right,decide_true,CP];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp)
 have a2:xc<2^bits.length:=(by by_contra c5;have c4:xc/2^bits.length≠0:=Nat.div_ne_zero_iff.2 ⟨(two_pow_pos _).ne',nNG c5⟩;obtain ⟨j,hj⟩:∃j,(xc/2^bits.length).testBit j=true:=(by by_contra b0;push Not at b0;exact c4 (tE λj=>by rw[AD];cases h:(xc/2^bits.length).testBit j;rfl;exact absurd h (b0 j)));have ax:=e (bits.length+j);rw[Nat.testBit_div_two_pow,BF] at hj;rw[hj] at ax;simp[show ¬(bits.length+j<bits.length) by omega] at ax);have m:a9 u %GAllY=xc:=(by rw[w,m5 xc bits a0,nML a2]);refine ⟨m▸w,λr hr=>?_⟩;rw[m,e r,q (GS*r)];have z:0<GS:=(by norm_num [GS]);simp[Nat.mul_div_cancel_left r z,hr]
lemma D3{u v:ℕ}{m m2 s h:ℕ}(z:m2=2*m)(w:h=2*s)(q:∀j,v.testBit j=true↔∃r<m,u.testBit (GS*(h*r)+j)=true)(j:ℕ) :
   (v|||(v>>>(GS*s))).testBit j=true↔∃r<m2,u.testBit (GS*(s*r)+j)=true:=by
 subst z;subst w;rw[AB,AF,AV,q j,q (GS*s+j)];constructor;{rintro (⟨r,t,c⟩|⟨r,t,c⟩);{exact ⟨2*r,by omega,by rwa[show s*(2*r)=2*s*r by ring]⟩};{exact ⟨2*r+1,by omega,by rwa[show GS*(s*(2*r+1))+j=GS*(2*s*r)+(GS*s+j) by ring]⟩}}
 · rintro ⟨r,t,c⟩;by_cases he:r %2=0
   · have e:2*(r/2)=r:=by omega
     exact lI ⟨r/2,by omega,by rwa[show 2*s*(r/2)=s*r by rw[show s*r=s*(2*(r/2)) from congrArg (λx=>s*x) e.symm];ring]⟩
   · have e:2*(r/2)+1=r:=by omega
     exact lR ⟨r/2,by omega,by rwa[show GS*(2*s*(r/2))+(GS*s+j)=GS*(s*r)+j by rw[show GS*(s*r)=GS*(s*(2*(r/2)+1)) from congrArg (λx=>GS*(s*x)) e.symm];ring]⟩
lemma L6{u:ℕ}{n:ℕ}(hn:n≤24)(a1:u<2^(GS*n)){c:ℕ}(hc:c<GC) :
  (e5 u).testBit c=decide (∃r<n,u.testBit (GS*r+c)=true):=by
 unfold e5;simp only[y5,nl,no,gx,AA];have hg:GAllY.testBit c=true:=(by have h:∀j:Fin GC,GAllY.testBit j.val=true:=(by decide);exact h ⟨c,hc⟩);rw[hg,CP];set x:=u|||(u>>>gu);set w:=x|||(x>>>gy);set u3:=w|||(w>>>gz);set u4:=u3|||(u3>>>ja);set u5:=u4|||(u4>>>GS)
 have h0:∀j,u.testBit j=true↔∃r<1,u.testBit (GS*(32*r)+j)=true:=λj=>
  ⟨λh=>⟨0,by omega,by simpa using h⟩,λ⟨r,hr,e⟩=>by have z:r=0:=(by omega);subst z;simpa using e⟩
 have h1:∀j,x.testBit j=true↔∃r<2,u.testBit (GS*(16*r)+j)=true:=λj=>D3 (s:=16) rfl rfl h0 j;have h2:∀j,w.testBit j=true↔∃r<4,u.testBit (GS*(8*r)+j)=true:=λj=>D3 (s:=8) rfl rfl h1 j;have h3:∀j,u3.testBit j=true↔∃r<8,u.testBit (GS*(4*r)+j)=true:=λj=>D3 (s:=4) rfl rfl h2 j;have h4:∀j,u4.testBit j=true↔∃r<16,u.testBit (GS*(2*r)+j)=true:=λj=>D3 (s:=2) rfl rfl h3 j;have h5:u5.testBit c=true↔∃r<32,u.testBit (GS*r+c)=true:=(by have v:=D3 (s:=1) rfl rfl h4 c;simp only[BD,BC] at v;exact v)
 have q:∀k≥n,u.testBit (GS*k+c)=false:=λk hk=>
  nLT (lTL a1 (nPL (by omega) (by have:=Nat.mul_le_mul_left GS hk;omega)))
 have m:u5.testBit c=true↔∃r<n,u.testBit (GS*r+c)=true:=(by rw[h5];constructor;{rintro ⟨r,_,e⟩;by_cases t:r<n;{exact ⟨r,t,e⟩};{rw[q r (nNG t)] at e;exact bN e}};{rintro ⟨r,hr,e⟩;exact ⟨r,by omega,e⟩});cases hb:u5.testBit c;{have a0:¬∃r<n,u.testBit (GS*r+c)=true:=λa2=>bN (hb.symm.trans (m.2 a2));simp[a0]};{simp[m.1 hb]}
lemma J6{xc ym covSP:ℕ}{c:J ℕ}(hy:ym<2^GC)(h:b3 (a6 xc c) ym covSP=false) :
   ∃r<c.length,∃ci<GC,xc.testBit r=true/\ym.testBit ci=true/\covSP.testBit (GS*r+ci)=false:=by
 unfold b3 at h;rw[b8] at h;cases t:beq (a6 xc c) 0
 · simp only[t,b8] at h;set R:=a6 xc c*ym
   have w:(R&&&covSP)≠R:=λhe=>by change beq (R&&&covSP) R=false at h;rw[he,AS] at h;exact bN h
   have z:∃k,R.testBit k=true/\covSP.testBit k=false:=by
    by_contra hall;push Not at hall;apply w;apply tE;intro k;rw[AA];cases m:R.testBit k;{simp}
    . have:=hall k m;cases a0:covSP.testBit k<;>simp_all
   obtain ⟨k,m,a0⟩:=z;have e:=((c9 xc ym c hy).2 k).symm;rw[m] at e;simp only[AE,CL] at e;obtain ⟨⟨hr,v⟩,q⟩:=e;have a1:k %GS<GC:=(by by_contra x;have h0:=nLT (lTL hy (nPL (by omega) (nNG x)));rw[q] at h0;exact bN h0);have j:GS*(k/GS)+k %GS=k:=nDM k GS;exact ⟨k/GS,hr,k %GS,a1,v,q,by rwa[j]⟩
 {simp only[t] at h;exact bN h}
structure n3 (tm fm : ℕ) (w : WS) : Prop where
 htc:w.tc=a4 (a3 tm) w.tt
 hf:w.f=a4 (a3 fm) (fm^^^(w.tt&&&fm))
 ht:w.t=a6 w.tc (a3 tm)
 hsp:w.sp=w.t*w.f
lemma n3.fs{tm fm:ℕ}{w:WS}(c:n3 tm fm w){r:ℕ} :
  w.tc.testBit r=if hr:r<(a5 tm).length then w.tt.testBit ((a5 tm)[r]) else false:=by
 rw[c.htc,b4,d3]
lemma n3.fu{tm fm:ℕ}{w:WS}(j:n3 tm fm w){c:ℕ} :
  w.f.testBit c=if h:c<(a5 fm).length then !w.tt.testBit ((a5 fm)[c]) else false:=by
 rw[j.hf,b4,d3];split_ifs with h;{have e:fm.testBit ((a5 fm)[c])=true:=((b7 fm _).1 (gM h)).2;rw[AC,AA,e];cases w.tt.testBit ((a5 fm)[c])<;>rfl}
 {rfl}
lemma n3.fv{tm fm:ℕ}{w:WS}(j:n3 tm fm w)(fy:(a5 fm).length≤GC) : w.sp<2^(GS*(a5 tm).length)/\∀k,w.sp.testBit k =
  (decide (k/GS<(a5 tm).length)&&w.tc.testBit (k/GS)&&w.f.testBit (k %GS)):=by
 have c:w.f<2^GC:=(by rw[j.hf,b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have e:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=c9 w.tc w.f (a3 tm) c;rw[e] at h;rw[j.hsp,j.ht];exact h
lemma n3.fw{tm fm:ℕ}{w:WS}(e:n3 tm fm w){r c:ℕ}(h:r<(a5 tm).length)(j:c<(a5 fm).length) :
  x6 w.tt ((a5 tm)[r]) ((a5 fm)[c])↔w.tc.testBit r=true/\w.f.testBit c=true:=by
 rw[e.fs,e.fu,dite_eq_left h,dite_eq_left j];unfold x6;cases w.tt.testBit ((a5 tm)[r])<;>cases w.tt.testBit ((a5 fm)[c])<;>simp
def dn(v:J WS)(S:I ℕ):Prop:=(v.map WS.tt).Nodup/\(v.map WS.tt).toFinset=S
lemma dn.mem{v:J WS}{S:I ℕ}(h:dn v S){x:ℕ}:x∈S↔∃w∈v,w.tt=x:=by rw[<- h.2,CW,BL]
lemma dn.card{v:J WS}{S:I ℕ}(h:dn v S):S.card=v.length:=by rw[<- h.2,List.toFinset_card_of_nodup h.1,BY]
def Q3(tm fm:ℕ)(S:I ℕ)(a:XS):Prop:=
 n3 tm fm a.w/\a.xs=a6 a.x (a3 tm) /\
 (∀r,a.x.testBit r=true↔∃e:r<(a5 tm).length,∃c,∃h:c<(a5 fm).length,Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c])) /\
 (∀c,a.y.testBit c=true↔∃h:c<(a5 fm).length,∃r,∃e:r<(a5 tm).length,Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c]))
lemma n0(l:J XS)(k:ℕ):(n9 l).testBit k=true↔∃e∈l,e.w.sp.testBit k=true:=by
 induction l with
 | nil=>simp[n9]
 | cons e t ih=>change (e.w.sp|||n9 t).testBit k=true↔_;rw[AB,AF,ih];simp[exists_eq_or_imp]
lemma ah{tm fm:ℕ}(fy:(a5 fm).length≤GC)(v:J WS)(bs:(v.map WS.tt).Nodup)(b1:∀w∈v,n3 tm fm w) :
  let c:=fM tm fm
  ∀z1 z2:ℕ,
   (∀k,z1.testBit k=true->c.testBit k=true) ->
   (∀k,z2.testBit k=true->z1.testBit k=true) ->
   let p:=F8 c v z1 z2
   (∀k,p.z1.testBit k=(z1.testBit k||decide (∃w∈v,w.sp.testBit k=true))) /\
   (∀k,p.z2.testBit k=true↔z2.testBit k=true\/(z1.testBit k=true/\∃w∈v,w.sp.testBit k=true) \/
     ∃w1∈v,∃w2∈v,w1.tt≠w2.tt/\w1.sp.testBit k=true/\w2.sp.testBit k=true):=by
 intro c;have r:∀k,c.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have c0:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have c3:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) c0).2 k;rw[c3,j7,j7] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have j:∀w∈v,∀k,w.sp.testBit k=true->c.testBit k=true:=(by intro w hw k hk;rw[(b1 w hw).fv fy |>.2 k] at hk;simp only[AE,CL] at hk;rw[r k,AE,CL,CL];refine ⟨hk.1.1,?_⟩;rw[(b1 w hw).fu] at hk;split_ifs at hk with hfc;{exact hfc};{exact False.elim hk.2})
 induction v with
 | nil=>intro z1 z2 _ _;simp[F8]
 | cons w t ih=>
  intro z1 z2 ax c1;set z2':=z2|||(z1&&&w.sp)
  have bh:F8 c (w::t) z1 z2 =
     @rec (λ_=>P2) (F8 c t (z1|||w.sp) z2') ⟨c,c⟩ (beq z2' c):=by
   unfold F8;dsimp only;rw[nl,no,y5];cases beq z2' c<;>simp only[y5,no]<;>rfl
  dsimp only;rw[bh];have m:∀k,z2'.testBit k=true->(z1|||w.sp).testBit k=true:=(by intro k hk;simp only[z2',AB,AA,AF,AE] at hk ⊢;rcases hk with h2|⟨h1,_⟩;exact lI (c1 k h2);exact lI h1);have z:∀k,(z1|||w.sp).testBit k=true->c.testBit k=true:=(by intro k hk;rw[AB,AF] at hk;exact hk.elim (ax k) (j w (by simp) k))
  cases a1:beq z2' c with
  | true=>
   have c5:z2'=c:=qE a1;constructor
   · intro k
     cases a2:c.testBit k with
     | true=>have b0:=c5.symm▸a2;have c4:=m k b0;rw[AB,AF] at c4;rcases c4 with h1|hw1;{simp[h1]};{rw[dT ⟨w,by simp,hw1⟩,AL]}
     | false=>have h1:z1.testBit k=false:=(by cases hb:z1.testBit k;rfl;have:=ax k hb;rw[a2] at this;exact bN this);have h2:¬∃x∈w::t,x.sp.testBit k=true:=(by rintro ⟨x,hx,q⟩;have:=j x hx k q;rw[a2] at this;exact bN this);rw[h1,decide_eq_false h2];rfl
   {intro k;constructor;{intro a2;have b0:z2'.testBit k=true:=c5.symm▸a2;simp only[z2',AB,AA,AF,AE] at b0;rcases b0 with h2|⟨h1,hw1⟩;{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)}};{rintro (h2|⟨h1,_⟩|⟨w1,hw1,_,_,_,c2,_⟩);{exact ax k (c1 k h2)};{exact ax k h1};{exact j w1 hw1 k c2}}}
  | false=>
   rw[BM,BU] at bs;obtain ⟨ih1,ih2⟩:=ih bs.2 (λx hx=>b1 x (by simp[hx])) (λx hx=>j x (by simp[hx])) (z1|||w.sp) z2' z m;constructor;{intro k;rw[ih1 k,AB];cases z1.testBit k<;>simp[exists_eq_or_imp]}
   · intro k;rw[ih2 k];simp only[z2',AB,AA,AF,AE];constructor;{rintro ((h2|⟨h1,hw1⟩)|⟨h1|hw1,x,hx,q⟩|⟨w1,hw1,w2,b2,a0,h1,h2⟩);{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)};{exact lR (lI ⟨h1,x,by simp[hx],q⟩)};{have a0:w.tt≠x.tt:=fun e=>bs.1 (e▸mM hx);exact lR (lR ⟨w,by simp,x,by simp[hx],a0,hw1,q⟩)};{exact lR (lR ⟨w1,by simp[hw1],w2,by simp[b2],a0,h1,h2⟩)}}
     · rintro (h2|⟨h1,x,hx,q⟩|⟨w1,hw1,w2,b2,a0,h1,h2⟩);{exact lI (lI h2)};{rcases mC1 hx with rfl|hx;{exact lI (lR ⟨h1,q⟩)};{exact lR (lI ⟨lI h1,x,hx,q⟩)}}
       · rcases mC1 hw1 with rfl|hw1'<;>rcases mC1 b2 with rfl|hw2'
         {exact absurd rfl a0};{exact lR (lI ⟨lR h1,w2,hw2',h2⟩)};{exact lR (lI ⟨lR h2,w1,hw1',h1⟩)};{exact lR (lR ⟨w1,hw1',w2,hw2',a0,h1,h2⟩)}
lemma W5{tm fm:ℕ}{S:I ℕ}(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){o:ℕ}(ho:∀r (hr:r<(a5 tm).length),∀c (hc:c<(a5 fm).length),o.testBit (GS*r+c)=true↔∃w∈S,Uq S w ((a5 tm)[r]'hr) ((a5 fm)[c]'hc))(bs:∀k,o.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length)(v:J WS)(cc:∀w∈v,n3 tm fm w)(hS:∀w∈v,w.tt∈S) : ∀(k:J XS->O),
   ∃xs,m0 o v k=k xs/\xs.map XS.w=v/\∀e∈xs,Q3 tm fm S e:=by
 induction v with
 | nil=>intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih=>
  intro k;have c1:=cc w (by simp);have cx:=hS w (by simp);obtain ⟨wsp_lt,wsp_bit⟩:=c1.fv fy;set u:=w.sp&&&o;have b1:u<2^(GS*(a5 tm).length):=lLT Nat.and_le_left wsp_lt;have c2:∀r<(a5 tm).length,u.testBit (GS*r+GC)=false:=λr _=>(by rw[AA,wsp_bit];have a1:(GS*r+GC) %GS=GC:=(by rw[BG,nML (by norm_num [GC,GS]:GC<GS)]);rw[a1,c1.fu];split_ifs with hc;{omega};{simp})
  have m:∀r (hr:r<(a5 tm).length),∀c (hc:c<(a5 fm).length),
     u.testBit (GS*r+c)=true↔Uq S w.tt ((a5 tm)[r]'hr) ((a5 fm)[c]'hc):=λr hr c hc=>by
   rw[AA,AE,wsp_bit,ho r hr c hc];have d2:0<GS:=(by norm_num [GS]);have dm:(GS*r+c)/GS=r:=(by rw[mul_add_div d2,nDL (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rw[dm,a1,AE,AE,CL];constructor;{rintro ⟨⟨⟨_,cd⟩,hf⟩,x,e4,z⟩;have d0:=(c1.fw hr hc).2 ⟨cd,hf⟩;have e0:w.tt=x:=(by by_contra hne;exact z.2 w.tt cx hne d0);rwa[e0]};{intro z;obtain ⟨cd,hf⟩:=(c1.fw hr hc).1 z.1;exact ⟨⟨⟨hr,cd⟩,hf⟩,w.tt,cx,z⟩}
  have q:(a3 tm).length≤24:=(by rw[b4,BY];exact fx)
  have j:=F9 (u:=u) (bits:=a3 tm) q
   (by rw[b4,BY];exact b1)
   (by rw[b4,BY];exact c2)
  have ch:m0 o (w::t) k=@rec (λ_=>O) (m0 o t λa0=>k (⟨w,a9 u %GAllY,e5 u,a9 u⟩::a0)) (m0 o t λa0=>k (⟨w,0,0,0⟩::a0))
     (beq u 0):=by
   unfold m0;dsimp only;rw[nl,b8];cases beq u 0<;>simp only[b8]<;>rfl
  rw[ch]
  cases e1:beq u 0 with
  | true=>have bh:u=0:=qE e1;obtain ⟨xs',c3,b2,ax⟩:=ih (λx hx=>cc x (by simp[hx])) (λx hx=>hS x (by simp[hx])) (λa0=>k (⟨w,0,0,0⟩::a0));refine ⟨⟨w,0,0,0⟩::xs',c3,by simp[b2],λe he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨c1,(p4 _).symm,λr=>?_,λc=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,c,hc,z⟩;have:=(m r hr c hc).2 z;rw[bh,AD] at this;exact bN this}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,z⟩;have:=(m r hr c hc).2 z;rw[bh,AD] at this;exact bN this}}};{exact ax e he}
  | false=>
   obtain ⟨xs',c3,b2,ax⟩:=ih (λx hx=>cc x (by simp[hx])) (λx hx=>hS x (by simp[hx])) (λa0=>k (⟨w,a9 u %GAllY,e5 u,a9 u⟩::a0));refine ⟨⟨w,a9 u %GAllY,e5 u,a9 u⟩::xs',c3,by simp[b2],λe he=>?_⟩;rcases mC1 he with rfl|he
   · refine ⟨c1,j.1,fun r=>?_,fun c=>?_⟩
     · constructor
       · intro d1
         have c4:r<(a5 tm).length:=by
          by_contra cm;have e2:(a5 tm).length≤r:=nNG cm
          have cb:a9 u %GAllY<2^(a5 tm).length:=by
           have:=m5 (a9 u %GAllY) (a3 tm) q
           rw[<- j.1,b4,BY] at this;rw[this];exact mod_lt _ (two_pow_pos _)
          have h0:=nLT (lTL cb (nPL (by omega) e2));rw[d1] at h0;exact bN h0
         have h2:=j.2 r (by rw[b4,BY];exact c4);rw[d1] at h2;obtain ⟨c,e3,b0⟩:=of_decide_eq_true h2.symm;have a2:c<(a5 fm).length:=(by have c5:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at b0;exact b0.2);have hb:=(bs (GS*r+c) c5).2;have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans e3 (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨c4,c,a2,(m r c4 c a2).1 b0⟩
       {rintro ⟨hr,c,hc,z⟩;rw[j.2 r (by rw[b4,BY];exact hr)];exact dT ⟨c,lTL hc fy,(m r hr c hc).2 z⟩}
     {constructor;{intro ca;have c0:c<GC:=(by by_contra cm;have cs:e5 u<2^GC:=(by unfold e5;simp only[y5,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));have h0:=nLT (lTL cs (nPL (by omega) (nNG cm)));rw[ca] at h0;exact bN h0);rw[L6 fx b1 c0] at ca;obtain ⟨r,hr,b0⟩:=of_decide_eq_true ca;have a2:c<(a5 fm).length:=(by have c5:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at b0;exact b0.2);have hb:=(bs (GS*r+c) c5).2;have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans c0 (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨a2,r,hr,(m r hr c a2).1 b0⟩};{rintro ⟨hc,r,hr,z⟩;rw[L6 fx b1 (lTL hc fy)];exact dT ⟨r,hr,(m r hr c hc).2 z⟩}}
   {exact ax e he}
lemma W4{tm fm:ℕ}{S:I ℕ}(c:∀r (hr:r<(a5 tm).length),∀z (hc:z<(a5 fm).length),∀w∈S,¬Uq S w ((a5 tm)[r]'hr) ((a5 fm)[z]'hc))(v:J WS)(a2:∀w∈v,n3 tm fm w)(hS:∀w∈v,w.tt∈S) : ∀(k:J XS->O),
  ∃xs,L1 v k=k xs/\xs.map XS.w=v/\∀e∈xs,Q3 tm fm S e:=by
 induction v with
 | nil=>intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih=>intro k;obtain ⟨xs',a1,q,j⟩:=ih (λx hx=>a2 x (by simp[hx])) (λx hx=>hS x (by simp[hx])) (λa0=>k (⟨w,0,0,0⟩::a0));refine ⟨⟨w,0,0,0⟩::xs',a1,by simp[q],λe he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨a2 w (by simp),(p4 _).symm,λr=>?_,λz=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,z,hc,m⟩;exact False.elim (c r hr z hc w.tt (hS w (by simp)) m)}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,m⟩;exact False.elim (c r hr z hc w.tt (hS w (by simp)) m)}}};{exact j e he}
lemma v4{mz tm fm:ℕ}(fn:mz<2^NCELLS)(ff:tm=T&&&mz)(fr:fm=mz^^^tm)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){v:J WS}{S:I ℕ}(hr:dn v S)(a2:∀w∈v,n3 tm fm w)(d0:∀t f,TF tm fm t f->∃w∈S,x6 w t f){cur:ℕ}{ws:J ℕ}{ret:ℕ->J ℕ->O}{k:J XS->O} :
  let a0:=fM tm fm
  ∃xs,m8 a0 v cur ws ret k=k xs/\xs.map XS.w=v/\∀e∈xs,Q3 tm fm S e:=by
 intro a0;obtain ⟨ea,d1⟩:=ah fy v hr.1 a2 0 0 (λ_ h=>by simp at h) (λ_ h=>by simp at h);set p:=F8 a0 v 0 0;have c:∀k,a0.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have e0:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have ec:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) e0).2 k;rw[ec,j7,j7] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have m:p.z1=a0:=by
  apply tE;intro k;rw[ea k,AD,AK,c k];by_cases ax:k/GS<(a5 tm).length/\k %GS<(a5 fm).length;{simp only[ax.1,ax.2,decide_true,CP,CL];have ht:=(b7 tm ((a5 tm)[k/GS])).1 (gM ax.1);have hf:=(b7 fm ((a5 fm)[k %GS])).1 (gM ax.2);obtain ⟨x,c1,b1⟩:=d0 _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a1,rfl⟩:=hr.mem.1 c1;refine ⟨w,a1,?_⟩;rw[(a2 w a1).fv fy |>.2 k];obtain ⟨ex,f2⟩:=((a2 w a1).fw ax.1 ax.2).1 b1;simp[ax.1,ex,f2]}
  · have cd:(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length))=false:=by
      by_cases h1:k/GS<(a5 tm).length;{have h2:¬(k %GS<(a5 fm).length):=λh2=>ax ⟨h1,h2⟩;simp[h1,h2]};{simp[h1]}
    rw[cd,decide_eq_false_iff_not];rintro ⟨w,a1,bs⟩;rw[(a2 w a1).fv fy |>.2 k] at bs;simp only[AE,CL] at bs;rw[(a2 w a1).fu] at bs;split_ifs at bs with f3;{exact ax ⟨bs.1.1,f3⟩};{exact False.elim bs.2}
 have b2:∀r (hr_lt:r<(a5 tm).length),∀q (hc_lt:q<(a5 fm).length),
    (p.z1^^^p.z2).testBit (GS*r+q)=true↔∃w∈S,Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
  intro r hr_lt q hc_lt;have eb:0<GS:=(by norm_num [GS]);have cx:(GS*r+q)/GS=r:=(by rw[mul_add_div eb,nDL (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have cs:(GS*r+q) %GS=q:=(by rw[BG,nML (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);have h1:p.z1.testBit (GS*r+q)=true:=(by rw[m,c,cx,cs];simp[hr_lt,hc_lt]);rw[AC,h1,Bool.true_xor]
  have e3:p.z2.testBit (GS*r+q)=false↔∀w1∈v,∀w2∈v,w1.tt≠w2.tt->w1.sp.testBit (GS*r+q)=true->w2.sp.testBit (GS*r+q)=false:=by
    constructor
    · intro hf w1 b0 w2 c0 c4 z;by_contra c3;have bh:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
      have:=(d1 (GS*r+q)).2 (lR (lR ⟨w1,b0,w2,c0,c4,z,bh⟩))
      rw[hf] at this;exact bN this
    · intro c5;cases hb:p.z2.testBit (GS*r+q);{rfl}
      · exfalso;rcases (d1 (GS*r+q)).1 hb with h0|⟨h0,_⟩|⟨w1,b0,w2,c0,c4,z,c3⟩;{simp at h0};{simp at h0}
        . have:=c5 w1 b0 w2 c0 c4 z;rw[c3] at this;exact bN this
  have j:∀w∈v,w.sp.testBit (GS*r+q)=true↔x6 w.tt ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=λw hw=>(by rw[(a2 w hw).fv fy |>.2,cx,cs,(a2 w hw).fw hr_lt hc_lt];simp[hr_lt]);rw[Bool.not_eq_true',e3];constructor
  · intro c5;have ht:=(b7 tm ((a5 tm)[r])).1 (gM hr_lt);have hf:=(b7 fm ((a5 fm)[q])).1 (gM hc_lt);obtain ⟨x,c1,b1⟩:=d0 _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a1,rfl⟩:=hr.mem.1 c1;refine ⟨w.tt,c1,b1,fun y eq ef d2=>?_⟩;obtain ⟨w2,cm,rfl⟩:=hr.mem.1 eq;have fc:=(j w a1).2 b1;have e4:=(j w2 cm).2 d2
    have:=c5 w a1 w2 cm (Ne.symm ef) fc
    rw[e4] at this;exact bN this
  · rintro ⟨x,c1,b1,c2⟩ w1 b0 w2 c0 c4 z;by_contra c3;have bh:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
    have f0:=(j w1 b0).1 z;have ey:=(j w2 c0).1 bh;have e1:w1.tt=x:=(by by_contra hc;exact c2 w1.tt (hr.mem.2 ⟨w1,b0,rfl⟩) hc f0);have e2:w2.tt=x:=(by by_contra hc;exact c2 w2.tt (hr.mem.2 ⟨w2,c0,rfl⟩) hc ey);exact c4 (e1.trans e2.symm)
 have cc:∀k,(p.z1^^^p.z2).testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length:=by
  intro k hk
  have ch:p.z1.testBit k=true:=by
    cases h1:p.z1.testBit k
    · exfalso
      have h2:p.z2.testBit k=false:=by
        cases e4:p.z2.testBit k;{rfl}
        · rcases (d1 k).1 e4 with h0|⟨h0,_⟩|⟨w1,b0,_,_,_,z,_⟩;{simp at h0};{simp at h0}
          . have:=ea k;rw[h1] at this;simp[show ∃w∈v,w.sp.testBit k=true from ⟨w1,b0,z⟩] at this
      rw[AC,h1,h2] at hk;exact bN hk
    {rfl}
  rw[m,c k,AE,CL,CL] at ch;exact ch
 have hS:∀w∈v,w.tt∈S:=λw hw=>hr.mem.2 ⟨w,hw,rfl⟩
 have ca:m8 a0 v cur ws ret k=@rec (λ_=>O)
    (m0 (p.z1^^^p.z2) v k) (L1 v k) (beq (p.z1^^^p.z2) 0):=by
  unfold m8;have cb:F8 a0 v 0 0=⟨p.z1,p.z2⟩:=rfl;rw[cb];dsimp only;rw[m,AS];dsimp only;rw[nx,b8]
 rw[ca]
 cases f1:beq (p.z1^^^p.z2) 0 with
 | true=>
  have fa:p.z1^^^p.z2=0:=qE f1
  have dm:∀r (hr_lt:r<(a5 tm).length),∀q (hc_lt:q<(a5 fm).length),∀w∈S,¬Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
    intro r hr_lt q hc_lt w es ew
    have:=(b2 r hr_lt q hc_lt).2 ⟨w,es,ew⟩
    rw[fa,AD] at this;exact bN this
  exact W4 dm v a2 hS k
 | false=>exact W5 fx fy b2 cc v a2 hS k
lemma C0 {m:ℕ} {v:J WS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {k:J XS->O} (hk:∀x,k x=true->∃c' w',ret c' w'=true)
  (h:m8 m v cur ws ret k=true):∃c' w',ret c' w'=true:=by
 have a2:∀o l (e:J XS->O),m0 o l e=true->∃x,e x=true:=by
  intro o l;induction l with
  | nil=>intro e q;exact ⟨[],q⟩
  | cons w t ih =>
    intro e q
    have a0:m0 o (w::t) e=@rec (λ_=>O) (m0 o t λj=>e (⟨w,a9 (land w.sp o) %GAllY,e5 (land w.sp o),a9 (land w.sp o)⟩::j)) (m0 o t λj=>e (⟨w,0,0,0⟩::j))
      (beq (land w.sp o) 0):=by
     unfold m0;dsimp only;rw[b8];cases beq (land w.sp o) 0<;>simp only[b8]<;>rfl
    rw[a0] at q;cases hu:beq (land w.sp o) 0<;>rw[hu] at q
    {obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩};{obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩}
 have a1:∀l (e:J XS->O),L1 l e=true->∃x,e x=true:=by
  intro l;induction l with
  | nil=>intro e q;exact ⟨[],q⟩
  | cons w t ih=>intro e q;obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩
 unfold m8 at h;cases hp:F8 m v 0 0 with
 | mk z1 z2=>
  rw[hp] at h;dsimp only at h;cases hz:beq z1 m<;>simp only[hz,b8] at h
  {exact ⟨cur,ws,h⟩}
  · cases ho:beq (xor z1 z2) 0<;>simp only[ho] at h
    {obtain ⟨x,z⟩:=a2 _ v k h;exact hk x z};{obtain ⟨x,z⟩:=a1 v k h;exact hk x z}
structure D6 (tm fm : ℕ) (S : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (a : XS) : Prop where
 mem:a.w.tt∈S
 ws:n3 tm fm a.w
 hx:∀r,a.x.testBit r=true->∃hr:r<(a5 tm).length,∃ci,∃hc:ci<(a5 fm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
 hy:∀ci,a.y.testBit ci=true->∃hc:ci<(a5 fm).length,∃r,∃hr:r<(a5 tm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
def b9(tm fm:ℕ)(S:I ℕ)(c:ℕ->ℕ->ℕ->Prop)(a:XS):Prop:=D6 tm fm S c a/\a.xs=a6 a.x (a3 tm)
lemma b9.of_XOk{tm fm hi:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{t:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(q:KS tm fm S hi f t c Pi){a:XS}(z:a.w.tt∈S)(j:Q3 tm fm S a) :
  b9 tm fm S t a:=by
 refine ⟨⟨z,j.1,λr hr=>?_,λci hc=>?_⟩,j.2.1⟩;{obtain ⟨e,ci,h,m⟩:=(j.2.2.1 r).1 hr;have v:=((b7 tm _).1 (gM e)).2;have x:=((b7 fm _).1 (gM h)).2;exact ⟨e,ci,h,q.uq_env ⟨v,x⟩ m⟩};{obtain ⟨h,r,e,m⟩:=(j.2.2.2 ci).1 hc;have v:=((b7 tm _).1 (gM e)).2;have x:=((b7 fm _).1 (gM h)).2;exact ⟨h,r,e,q.uq_env ⟨v,x⟩ m⟩}
lemma g8 {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {h:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (e:KS tm fm S hi f h c Pi) {a b:XS} (m:D6 tm fm S h a) (hb:D6 tm fm S h b)
  (q:a.w.tt≠b.w.tt) (j:v9 a b=true):c a.w.tt≠c b.w.tt:=by
 unfold v9 at j;cases hx:beq (land a.x b.x) 0;{simp only[hx] at j;cases hy:beq (land a.y b.y) 0;{obtain ⟨r,a1,z⟩:=j6 hx;obtain ⟨ci,a0,v⟩:=j6 hy;obtain ⟨hr,ci1,_,e1⟩:=m.hx r a1;obtain ⟨_,ci2,_,e2⟩:=hb.hx r z;obtain ⟨hc,r1,_,e3⟩:=m.hy ci a0;obtain ⟨_,r2,_,e4⟩:=hb.hy ci v;have ea:=e.fk a.w.tt m.mem _ _ _ _ e1 e3;have eb:=e.fk b.w.tt hb.mem _ _ _ _ e2 e4;exact λt=>e.s1 a.w.tt m.mem b.w.tt hb.mem q t _ _ ea eb};{simp only[hy] at j;exact bN j}};{simp only[hx] at j;exact bN j}
lemma bd {tm fm r:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {j:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S r f j c Pi) {a b:XS} (v:D6 tm fm S j a) (hb:D6 tm fm S j b)
  (m:c a.w.tt=c b.w.tt):cy a b=false:=by
 unfold cy;cases h:beq a.w.tt b.w.tt;{simp only[h];cases t:v9 a b;{rfl};{exfalso;exact g8 q v hb (λe=>by rw[e,AS] at h;exact bN h) t m}};{rfl}
lemma s0 {tm fm hi h:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (r:KS tm fm S hi f e c Pi) {a:XS} {m:J XS} (ha:D6 tm fm S e a) (q:c a.w.tt=h)
  (v:∀u∈m,D6 tm fm S e u/\c u.w.tt=h):e7 a m=false:=by
 induction m with
 | nil=>rfl
 | cons u t ih=>change @rec (λ_=>O) (e7 a t) true (cy a u)=false;obtain ⟨hu,j⟩:=v u (by simp);rw[bd r ha hu (q.trans j.symm)];exact ih (λx z=>v x (by simp[z]))
lemma r8{tm fm hi q:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{h:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(z:KS tm fm S hi f h c Pi){r:J XS}(e:∀u∈r,D6 tm fm S h u/\c u.w.tt=q) :
  ∀m,(∀u∈m,D6 tm fm S h u/\c u.w.tt=q)->B2 r m=false:=by
 induction r with
 | nil=>intro _ _;rfl
 | cons a t ih=>intro m v;change @rec (λ_=>O) (@rec (λ_=>O) (B2 t (a::m)) true (e7 a m)) (B2 t m) (beq a.x 0)=false;obtain ⟨ha,j⟩:=e a (by simp);cases hx:beq a.x 0;{simp only[hx,s0 z ha j v];exact ih (λu hu=>e u (by simp[hu])) (a::m) (λu hu=>by rcases mC1 hu with rfl|hu;exact ⟨ha,j⟩;exact v u hu)};{exact ih (λu hu=>e u (by simp[hu])) m v}
lemma am{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{a0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(z:KS tm fm S 0 f a0 c Pi){xs:J XS}(j:(xs.map (λe=>e.w.tt)).Nodup)(q:∀u∈xs,D6 tm fm S a0 u) :
  ∀m,(∀u∈m,D6 tm fm S a0 u)->(∀u∈xs,∀v∈m,u.w.tt≠v.w.tt)->an xs m=false:=by
 induction xs with
 | nil=>intro _ _ _;rfl
 | cons a t ih=>
  intro m hm h;rw[BM,BU] at j;have ha:=q a (by simp);have ax:c a.w.tt=0:=Nat.le_zero.1 (z.lab a.w.tt ha.mem)
  have r:B3 a m=false:=by
   clear ih j q
   induction m with
   | nil=>rfl
   | cons u ms ihm=>change @rec (λ_=>O) (B3 a ms) true (v9 a u)=false;have hu:=hm u (by simp);have a2:c u.w.tt=0:=Nat.le_zero.1 (z.lab u.w.tt hu.mem);have a1:a.w.tt≠u.w.tt:=h a (by simp) u (by simp);cases hh:v9 a u;{exact ihm (λx hx=>hm x (by simp[hx])) (λx hx y hy=>h x hx y (by simp[hy]))};{exfalso;exact g8 z ha hu a1 hh (ax.trans a2.symm)}
  change @rec (λ_=>O) (@rec (λ_=>O) (an t (a::m)) true (B3 a m)) (an t m) (beq a.x 0)=false;cases hx:beq a.x 0;{simp only[hx,r];refine ih j.2 (λu hu=>q u (by simp[hu])) (a::m) (λu hu=>by rcases mC1 hu with rfl|hu;exact ha;exact hm u hu) (λu hu v hv=>by rcases mC1 hv with rfl|hv;exact λe=>j.1 (e▸mM hu);exact h u (by simp[hu]) v hv)};{exact ih j.2 (λu hu=>q u (by simp[hu])) m hm (λu hu v hv=>h u (by simp[hu]) v hv)}
structure d4 (tm fm hi : ℕ) (Pi : ℕ->ℕ->ℕ->Prop) (Xhc Xhs Yh : ℕ) : Prop where
 hxs:Xhs=a6 Xhc (a3 tm)
 hy_lt:Yh<2^GC
 hx:∀r,Xhc.testBit r=true->∃hr:r<(a5 tm).length,∃f,Pi hi ((a5 tm)[r]) f
 hy:∀ci,Yh.testBit ci=true->∃hc:ci<(a5 fm).length,∃t,Pi hi t ((a5 fm)[ci])
structure T5 (tm fm hi : ℕ) (S P : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (c : ℕ->ℕ) (Pi : ℕ->ℕ->ℕ->Prop)
  (fr d0 sHi:J XS) (Xhc Xhs Yh covSHi cov0:ℕ):Prop where
 ndF:(fr.map (λe=>e.w.tt)).Nodup
 nd0:(d0.map (λe=>e.w.tt)).Nodup
 ndH:(sHi.map (λe=>e.w.tt)).Nodup
 hfr:∀e∈fr,b9 tm fm S env e/\(c e.w.tt=0\/c e.w.tt=hi)
 hd0:∀e∈d0,b9 tm fm S env e/\c e.w.tt=0
 hsH:∀e∈sHi,b9 tm fm S env e/\c e.w.tt=hi
 f5:∀e∈fr,∀u∈d0,e.w.tt≠u.w.tt
 f6:∀e∈fr,∀u∈sHi,e.w.tt≠u.w.tt
 f7:∀x∈S,x∉P->c x=0->∃e∈d0++fr,e.w.tt=x
 f8:∀x∈S,x∉P->c x=hi->∃e∈sHi++fr,e.w.tt=x
 f9:d4 tm fm hi Pi Xhc Xhs Yh
 fe:∀e∈sHi,∀k,e.w.sp.testBit k=true->covSHi.testBit k=true
 f4:∀x∈S,(x∈P\/c x=hi)->∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
  x6 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->cov0.testBit (GS*r+ci)=true
lemma d4.or_wire{tm fm j q:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{b2:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(b1:KS tm fm S j f b2 c Pi)(c2:1≤q)(fy:(a5 fm).length≤GC){bs bh Yh:ℕ}(h:d4 tm fm q Pi bs bh Yh){e:XS}(z:b9 tm fm S b2 e)(ax:c e.w.tt=q) :
   d4 tm fm q Pi (bs|||e.x) (bh|||e.xs) (Yh|||e.y):=by
 refine ⟨by rw[t4,<- h.hxs,<- z.2],?_,λr' a2=>?_,λci' b0=>?_⟩
 · have a0:e.y<2^GC:=by
    by_contra c1;have c0:e.y/2^GC≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG c1⟩;obtain ⟨j,hj⟩:∃j,(e.y/2^GC).testBit j=true:=(by by_contra v;push Not at v;exact c0 (tE λj=>by rw[AD];cases hb:(e.y/2^GC).testBit j;rfl;exact absurd hb (v j)));rw[Nat.testBit_div_two_pow,BF] at hj;obtain ⟨t,_⟩:=z.1.hy (GC+j) hj;omega
   exact Nat.or_lt_two_pow h.hy_lt a0
 {rw[AB,AF] at a2;rcases a2 with h1|h2;{exact h.hx r' h1};{obtain ⟨a1,ci,_,m⟩:=z.1.hx r' h2;exact ⟨a1,(a5 fm)[ci],ax▸b1.s2 e.w.tt z.1.mem (by omega) _ _ m⟩}};{rw[AB,AF] at b0;rcases b0 with h1|h2;{exact h.hy ci' h1};{obtain ⟨t,r,_,m⟩:=z.1.hy ci' h2;exact ⟨t,(a5 tm)[r],ax▸b1.s2 e.w.tt z.1.mem (by omega) _ _ m⟩}}
lemma y7{tm fm w:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{b0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(z:KS tm fm S w f b0 c Pi)(m:s7 tm fm S P true w f b0 c Pi){b1 a0 Yh h:ℕ}(f9:d4 tm fm w Pi b1 a0 Yh)(f4:∀x∈S,(x∈P\/c x=w)->∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),x6 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->h.testBit (GS*r+ci)=true) :
  b3 a0 Yh h=true:=by
 by_contra hf;have c4:b3 (a6 b1 (a3 tm)) Yh h=false:=(by rw[<- f9.hxs];cases hb:b3 a0 Yh h<;>simp_all)
 obtain ⟨r,hr,ci,_,bs,bh,v⟩:=J6 f9.hy_lt c4;obtain ⟨a2,f1,c2⟩:=f9.hx r bs;obtain ⟨ax,t1,c1⟩:=f9.hy ci bh;have c0:=z.fq w _ _ _ _ c2 c1;obtain ⟨y,t,c5,b2,q⟩:=z.s3 w _ _ (m.2.1 rfl) c0;have e:y∈P\/c y=w:=(by by_cases a1:y∈P;{exact lI a1};{rcases m.2.2 y t a1 with h0|⟨_,c3⟩;omega;exact lR c3});have j:=f4 y t e r a2 ci ax (z.fp y t _ _ q);rw[v] at j;exact bN j
def Q9(cov Xh m:ℕ)(c h:J XS):J XS×J XS×O:=
 List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O)
  (λfr d0 ch=>(fr,d0,ch))
  (λe _ j fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (j fr (e::d0) true) (j (e::fr) d0 ch) (b3 (lor Xh e.xs) (lor m e.y) cov)) (j (e::fr) d0 ch) (beq e.x 0))
  c [] h false
lemma Y4(cov Xh h:ℕ)(c:J XS) : ∀fr d0 ch (k:J XS->J XS->O->O),z4 cov Xh h c fr d0 ch k =
   let r:=List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O)
    (λfr d0 ch=>(fr,d0,ch))
    (λe _ j fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (j fr (e::d0) true) (j (e::fr) d0 ch) (b3 (lor Xh e.xs) (lor h e.y) cov)) (j (e::fr) d0 ch) (beq e.x 0)) c fr d0 ch
   k r.1 r.2.1 r.2.2:=by
 induction c with
 | nil=>intro fr d0 ch k;rfl
 | cons e t j=>
  intro fr d0 ch k
  change @rec (λ_=>O)
   (@rec (λ_=>O) (z4 cov Xh h t fr (e::d0) true k) (z4 cov Xh h t (e::fr) d0 ch k) (b3 (lor Xh e.xs) (lor h e.y) cov))
   (z4 cov Xh h t (e::fr) d0 ch k) (beq e.x 0)=_
  cases m:beq e.x 0;{simp only[m];cases q:b3 (lor Xh e.xs) (lor h e.y) cov<;>simp only[q]<;>exact j _ _ _ k}
  {simp only[m];exact j _ _ _ k}
lemma T8(cov Xh e:ℕ)(c d0:J XS)(k:J XS->J XS->O->O) : z4 cov Xh e c [] d0 false k =
 let r:=Q9 cov Xh e c d0
 k r.1 r.2.1 r.2.2:=Y4 cov Xh e c [] d0 false k
lemma T7{tm fm hi:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{ax:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ef:KS tm fm S hi f ax c Pi)(c5:s7 tm fm S P true hi f ax c Pi)(fy:(a5 fm).length≤GC){a0:ℕ}(c4:∀x∈P,∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),x6 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->a0.testBit (GS*r+ci)=true){fr d0 b0:J XS}{cc a2 Yh v a1:ℕ}(m:T5 tm fm hi S P ax c Pi fr d0 b0 cc a2 Yh v a1) :
  let r:=Q9 a1 a2 Yh fr d0
  T5 tm fm hi S P ax c Pi r.1 r.2.1 b0 cc a2 Yh v (a0|||(v|||n9 r.1)):=by
 have ec:∀(l h j:J XS) (ch:O),(l.map (λe=>e.w.tt)).Nodup->(h.map (λe=>e.w.tt)).Nodup->(j.map (λe=>e.w.tt)).Nodup->(∀e∈l,∀u∈h,e.w.tt≠u.w.tt)->(∀e∈l,∀u∈j,e.w.tt≠u.w.tt)->(∀e∈h,∀u∈j,e.w.tt≠u.w.tt)->(∀e∈l,b9 tm fm S ax e/\(c e.w.tt=0\/c e.w.tt=hi))->(∀e∈h,b9 tm fm S ax e/\(c e.w.tt=0\/c e.w.tt=hi))->(∀e∈j,b9 tm fm S ax e/\c e.w.tt=0)->(∀e∈l,∀u∈b0,e.w.tt≠u.w.tt)->(∀e∈h,∀u∈b0,e.w.tt≠u.w.tt)->(∀x∈S,x∉P->c x=0->∃e∈j++h++l,e.w.tt=x)->(∀x∈S,x∉P->c x=hi->∃e∈b0++h++l,e.w.tt=x) ->
   let res:=List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O) (λfr d0 ch=>(fr,d0,ch))
     (λe _ ih fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (ih fr (e::d0) true) (ih (e::fr) d0 ch) (b3 (lor a2 e.xs) (lor Yh e.y) a1)) (ih (e::fr) d0 ch) (beq e.x 0)) l h j ch
   T5 tm fm hi S P ax c Pi res.1 res.2.1 b0 cc a2 Yh v (a0|||(v|||n9 res.1)):=by
  intro l;induction l with
  | nil=>
   intro h j _ _ ndF nd0 _ _ f5 _ hfr hd0 _ f6 f7 f8;dsimp only
   refine ⟨ndF,nd0,m.ndH,hfr,hd0,m.hsH,f5,f6,
     λx z q hcx=>by simpa using f7 x z q hcx,
     λx z q hcx=>by simpa using f8 x z q hcx,
     m.f9,m.fe,λx z eq r' bs c' c0 b1=>?_⟩
   rw[AB,AB,AF,AF];rcases eq with q|hcx;{exact lI (c4 x q r' bs c' c0 b1)}
   · by_cases q:x∈P;{exact lI (c4 x q r' bs c' c0 b1)}
     · obtain ⟨w0,e4,rfl⟩:=f8 x z q hcx;simp only[BR,BJ] at e4;have ea:0<GS:=(by norm_num [GS]);have cs:(GS*r'+c')/GS=r':=(by rw[mul_add_div ea,nDL (lTL c0 (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have cm:(GS*r'+c') %GS=c':=(by rw[BG,nML (lTL c0 (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rcases e4 with hs|hf
       · have e0:w0.w.sp.testBit (GS*r'+c')=true:=by
          rw[(m.hsH w0 hs).1.1.ws.fv fy |>.2,cs,cm];obtain ⟨e3,e2⟩:=((m.hsH w0 hs).1.1.ws.fw bs c0).1 b1;simp[bs,e3,e2]
         exact lR (lI (m.fe w0 hs _ e0))
       · have e0:w0.w.sp.testBit (GS*r'+c')=true:=by
          rw[(hfr w0 hf).1.1.ws.fv fy |>.2,cs,cm];obtain ⟨e3,e2⟩:=((hfr w0 hf).1.1.ws.fw bs c0).1 b1;simp[bs,e3,e2]
         exact lR (lR ((n0 h _).2 ⟨w0,hf,e0⟩))
  | cons e t ih=>
   intro h j ch ndL ndF nd0 b2 bh d1 hL hF h0 c3 cx f7 f8;rw[BM,BU] at ndL;obtain ⟨e1,c2⟩:=hL e (by simp)
   have cd:T5 tm fm hi S P ax c Pi (List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O) (λfr d0 ch=>(fr,d0,ch)) (λe _ ih fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (ih fr (e::d0) true) (ih (e::fr) d0 ch) (b3 (lor a2 e.xs) (lor Yh e.y) a1)) (ih (e::fr) d0 ch) (beq e.x 0)) t (e::h) j ch).1
       (List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O) (λfr d0 ch=>(fr,d0,ch))
       (λe _ ih fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (ih fr (e::d0) true) (ih (e::fr) d0 ch) (b3 (lor a2 e.xs) (lor Yh e.y) a1)) (ih (e::fr) d0 ch) (beq e.x 0)) t (e::h) j ch).2.1 b0 cc a2 Yh v
       (a0|||(v|||n9 (List.rec (motive:=λ_=>J XS->J XS->O->J XS×J XS×O) (λfr d0 ch=>(fr,d0,ch))
       (λe _ ih fr d0 ch=>@rec (λ_=>J XS×J XS×O) (@rec (λ_=>J XS×J XS×O) (ih fr (e::d0) true) (ih (e::fr) d0 ch) (b3 (lor a2 e.xs) (lor Yh e.y) a1)) (ih (e::fr) d0 ch) (beq e.x 0)) t (e::h) j ch).1)):=
     ih (e::h) j ch ndL.2
       (nodup_cons.2 ⟨λhm=>by rw[BL] at hm;obtain ⟨u,hu,d2⟩:=hm;exact b2 e (by simp) u hu d2.symm,ndF⟩) nd0
       (λa ha u hu=>by rcases mC1 hu with rfl|hu;exact λc1=>ndL.1 (c1▸mM ha);exact b2 a (by simp[ha]) u hu)
       (λa ha u hu=>bh a (by simp[ha]) u hu)
       (λa ha u hu=>by rcases mC1 ha with rfl|ha;exact bh a (by simp) u hu;exact d1 a ha u hu)
       (λa ha=>hL a (by simp[ha]))
       (λa ha=>by rcases mC1 ha with rfl|ha;exact ⟨e1,c2⟩;exact hF a ha) h0
       (λa ha u hu=>c3 a (by simp[ha]) u hu)
       (λa ha u hu=>by rcases mC1 ha with rfl|ha;exact c3 a (by simp) u hu;exact cx a ha u hu)
       (λx z q hcx=>by obtain ⟨w,hw,rfl⟩:=f7 x z q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
       (λx z q hcx=>by obtain ⟨w,hw,rfl⟩:=f8 x z q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
   dsimp only;cases es:beq e.x 0
   · simp only[es];cases cb:b3 (lor a2 e.xs) (lor Yh e.y) a1
     · simp only[cb];have eb:c e.w.tt=0:=(by rcases c2 with h0'|hhi';{exact h0'};{exfalso;have ca:=m.f9.or_wire ef (c5.2.1 rfl) fy e1 hhi';have dm:=y7 ef c5 ca m.f4;rw[no,no] at cb;rw[dm] at cb;exact bN cb})
       exact ih h (e::j) true ndL.2 ndF (nodup_cons.2 ⟨λhm=>by rw[BL] at hm;obtain ⟨u,hu,d2⟩:=hm;exact bh e (by simp) u hu d2.symm,nd0⟩) (λa ha u hu=>b2 a (by simp[ha]) u hu) (λa ha u hu=>by rcases mC1 hu with rfl|hu;exact λc1=>ndL.1 (c1▸mM ha);exact bh a (by simp[ha]) u hu) (λa ha u hu=>by rcases mC1 hu with rfl|hu;exact λc1=>b2 u (by simp) a ha c1.symm;exact d1 a ha u hu) (λa ha=>hL a (by simp[ha])) hF (λa ha=>by rcases mC1 ha with rfl|ha;exact ⟨e1,eb⟩;exact h0 a ha) (λa ha u hu=>c3 a (by simp[ha]) u hu) cx (λx z q hcx=>by obtain ⟨w,hw,rfl⟩:=f7 x z q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
         (λx z q hcx=>by
          obtain ⟨w,hw,rfl⟩:=f8 x z q hcx;simp only[BJ,BK] at hw ⊢;rcases hw with (hw|hw)|(rfl|hw);{exact ⟨w,lI (lI hw),rfl⟩};{exact ⟨w,lI (lR hw),rfl⟩}
          . have:=c5.2.1 rfl;omega
          . exact ⟨w,lR hw,rfl⟩)
     {exact cd}
   {exact cd}
 exact ec fr [] d0 false m.ndF List.nodup_nil m.nd0 (by simp) m.f5 (by simp) m.hfr (by simp) m.hd0 m.f6 (by simp) (λx z q hcx=>by simpa using m.f7 x z q hcx) (λx z q hcx=>by simpa using m.f8 x z q hcx)
def R6(e:ℕ)(c:ℕ->ℕ)(cm:H9):Prop:=
 (∀x∈cm.a,∀y∈cm.a,c x.w.tt=c y.w.tt) /\
 (∀x∈cm.b,∀y∈cm.b,c x.w.tt=c y.w.tt) /\
 (∀x∈cm.a,∀y∈cm.b,c x.w.tt≠c y.w.tt) /\
 (∀x∈cm.a,c x.w.tt=0\/c x.w.tt=e) /\
 (∀x∈cm.b,c x.w.tt=0\/c x.w.tt=e)
def z6(cm:H9):Prop:=
 (cm.b=[]->cm.a.length=1) /\
 (cm.b≠[]->(∀x∈cm.a,∃y∈cm.b,v9 x y=true)/\(∀y∈cm.b,∃x∈cm.a,v9 y x=true))
lemma ds(a b:XS):v9 a b=v9 b a:=by unfold v9;simp only[nl];rw[Nat.and_comm a.x b.x,Nat.and_comm a.y b.y]
lemma D1{α:Type*}{l:J α}{x y:α}(h:l.length=1)(e:x∈l)(c:y∈l):x=y:=by
 cases l with
 | nil=>simp at h
 | cons a t=>
  cases t with
  | nil=>simp at e c;rw[e,c]
  | cons _ _=>simp at h
lemma p7{f:XS}{m:J XS}(h:B3 f m=true):∃e∈m,v9 f e=true:=by
 induction m with
 | nil=>exact bN h
 | cons e t ih=>change @rec (λ_=>O) (B3 f t) true (v9 f e)=true at h;cases j:v9 f e;{rw[j] at h;obtain ⟨u,q,c⟩:=ih h;exact ⟨u,by simp[q],c⟩};{exact ⟨e,by simp,j⟩}
lemma bc{onOdd:O}{k:J H9->O}(e:onOdd=true->False)(f:XS)(j:J H9) :
  ∀a b r,z3 onOdd k f j a b r=true->∃cs',k cs'=true:=by
 induction j with
 | nil=>intro a b r h;exact ⟨⟨a,b⟩::r,h⟩
 | cons c t ih=>
  intro a b r h
  change @rec (λ_=>O)
   (@rec (λ_=>O) (z3 onOdd k f t a b (c::r)) (z3 onOdd k f t (g6 c.a a) (g6 c.b b) r) (B3 f c.b))
   (@rec (λ_=>O) (z3 onOdd k f t (g6 c.b a) (g6 c.a b) r) onOdd (B3 f c.b))
   (B3 f c.a)=true at h
  cases m:B3 f c.a<;>cases hb:B3 f c.b<;>simp only[m,hb] at h
  {exact ih a b (c::r) h};{exact ih (g6 c.a a) (g6 c.b b) r h};{exact ih (g6 c.b a) (g6 c.a b) r h};{exact False.elim (e h)}
def a8(c:J H9):J XS:=c.flatMap (λcm=>cm.a++cm.b)
lemma T0{tm fm hi:ℕ}{S:I ℕ}{f0:ℕ->ℕ->ℕ}{ec:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ey:KS tm fm S hi f0 ec c Pi)(h7:1≤hi)(onOdd:O)(k:J H9->O)(f:XS)(bh:D6 tm fm S ec f)(e3:c f.w.tt=0\/c f.w.tt=hi) : ∀(cs:J H9) (a b:J XS) (r:J H9),((a8 cs++a++b++a8 r).map (λe=>e.w.tt)).Nodup->(∀e∈a8 cs++a++b++a8 r,D6 tm fm S ec e)->(∀cm∈cs,R6 hi c cm/\z6 cm)->(∀cm∈r,R6 hi c cm/\z6 cm)->R6 hi c ⟨a,b⟩->z6 ⟨a,b⟩->f∈a->(∀x∈a,c x.w.tt=c f.w.tt)->(∀x∈b,c x.w.tt≠c f.w.tt)->∃b1,z3 onOdd k f cs a b r=k b1/\(a8 b1).Perm (a8 cs++a++b++a8 r) /\
     ∀cm∈b1,R6 hi c cm/\z6 cm:=by
 intro cs;induction cs with
 | nil=>intro a b r _ _ _ c2 c1 ax _ _ _;refine ⟨⟨a,b⟩::r,rfl,?_,λcm hcm=>?_⟩;{simp only[a8,CU,CA,CV,BS];exact Perm.refl _};{rcases mC1 hcm with rfl|hcm;exact ⟨c1,ax⟩;exact c2 cm hcm}
 | cons cm t ih=>
  intro a b r ft fa bs c2 c1 ax ch d0 hb_ne;obtain ⟨j,b2⟩:=bs cm (by simp);have a0:∀e∈cm.a++cm.b,e.w.tt≠f.w.tt:=λe he h=>(by have gk:e∈a8 (cm::t):=mem_flatMap.2 ⟨cm,by simp,he⟩;have f3:=ft;rw[CF,BT] at f3;have f2:=f3.1;rw[CF,BT] at f2;have f1:=f2.1;rw[CF,BT] at f1;exact f1.2.2 _ (mM gk) _ (mM ch) h);have a2:∀e∈cm.a++cm.b,D6 tm fm S ec e:=λe he=>fa e (by simp only[BJ];exact lI (lI (lI (mem_flatMap.2 ⟨cm,by simp,he⟩))))
  have v:∀(a' b':J XS) (r':J H9),(a8 t++a'++b'++a8 r').Perm (a8 (cm::t)++a++b++a8 r)->((a8 t++a'++b'++a8 r').map (λe=>e.w.tt)).Nodup/\(∀e∈a8 t++a'++b'++a8 r',D6 tm fm S ec e):=λa' b' r' hp=>
    ⟨(hp.map _).nodup_iff.2 ft,λe he=>fa e (hp.subset he)⟩
  change ∃b1,@rec (λ_=>O)
    (@rec (λ_=>O) (z3 onOdd k f t a b (cm::r)) (z3 onOdd k f t (g6 cm.a a) (g6 cm.b b) r) (B3 f cm.b))
    (@rec (λ_=>O) (z3 onOdd k f t (g6 cm.b a) (g6 cm.a b) r) onOdd (B3 f cm.b))
    (B3 f cm.a)=k b1/\_
  cases ha:B3 f cm.a<;>cases hb:B3 f cm.b
  · have c3:(a8 t++a++b++a8 (cm :: r)).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CV]
     have p1:((cm.a++cm.b)++(t.flatMap (λc=>c.a++c.b)++a++b++r.flatMap (λc=>c.a++c.b))).Perm
           (t.flatMap (λc=>c.a++c.b)++a++b++((cm.a++cm.b)++r.flatMap (λc=>c.a++c.b))):=by
       have:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (λc=>c.a++c.b)++a++b)
       simpa only[BS] using this.append_right (r.flatMap (λc=>c.a++c.b))
     simpa only[BS] using p1.symm
    obtain ⟨c4,b0⟩:=v a b (cm::r) c3
    obtain ⟨b1,cb,ca,c5⟩:=ih a b (cm::r) c4 b0
     (λx hx=>bs x (by simp[hx])) (λx hx=>by rcases mC1 hx with rfl|hx;exact ⟨j,b2⟩;exact c2 x hx)
     c1 ax ch d0 hb_ne
    exact ⟨b1,cb,ca.trans c3,c5⟩
  · obtain ⟨e0,a1,d1⟩:=p7 hb
    have z:cm.b≠[]:=λh0=>by simp[h0] at a1
    have dm:=g8 ey bh (a2 e0 (by simp[a1])) (Ne.symm (a0 e0 (by simp[a1]))) d1
    have eq:∀x∈cm.b,c x.w.tt≠c f.w.tt:=λx hx=>by rw[j.2.1 x hx e0 a1];exact dm.symm
    have ex:∀x∈cm.a,c x.w.tt=c f.w.tt:=λx hx=>(by have h1:=j.2.2.1 x hx e0 a1;have ff:=j.2.2.2.1 x hx;have d2:=j.2.2.2.2 e0 a1;omega)
    have c3:(a8 t++g6 cm.a a++g6 cm.b b++a8 r).Perm (a8 (cm::t)++a++b++a8 r):=by
     simp only[a8,CV,d5]
     have p1:(cm.a++cm.b++t.flatMap (λc=>c.a++c.b)++a++b).Perm
           (t.flatMap (λc=>c.a++c.b)++cm.a++a++cm.b++b):=by
       have q1:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (λc=>c.a++c.b));have q2:=pAC (l₁:=cm.b) (l₂:=a);have s1:=q1.append_right (a++b);have s2:=(Perm.append_left (t.flatMap (λc=>c.a++c.b)++cm.a) (q2.append_right b));simp only[BS] at s1 s2 ⊢;exact s1.trans s2
     simpa only[BS] using (p1.append_right (r.flatMap (λc=>c.a++c.b))).symm
    obtain ⟨c4,b0⟩:=v (g6 cm.a a) (g6 cm.b b) r c3;have m:∀x∈g6 cm.a a,c x.w.tt=c f.w.tt:=λx hx=>(by rw[d5,BJ] at hx;exact hx.elim (ex x) (d0 x));have q:∀x∈g6 cm.b b,c x.w.tt≠c f.w.tt:=λx hx=>(by rw[d5,BJ] at hx;exact hx.elim (eq x) (hb_ne x))
    have eb:R6 hi c ⟨g6 cm.a a,g6 cm.b b⟩:=by
     refine ⟨λx hx y hy=>(m x hx).trans (m y hy).symm,λx hx y hy=>?_,λx hx y hy fn=>q y hy (fn.symm.trans (m x hx)),
          λx hx=>by rw[m x hx];exact e3,
          λx hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.2 x) (c1.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ff:=hx.elim (j.2.2.2.2 x) (c1.2.2.2.2 x);have g0:=hy.elim (j.2.2.2.2 y) (c1.2.2.2.2 y);omega
    have cx:z6 ⟨g6 cm.a a,g6 cm.b b⟩:=by
     refine ⟨λh0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) z,λ_=>⟨λx hx=>?_,λy hy=>?_⟩⟩;{dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2;{obtain ⟨y,hy,cd⟩:=(b2.2 z).1 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cd⟩};{by_cases c0:b=[];{have fc:=D1 (ax.1 c0) h2 ch;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a1,fc▸d1⟩};{obtain ⟨y,hy,cd⟩:=(ax.2 c0).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cd⟩}}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{obtain ⟨x,hx,cc⟩:=(b2.2 z).2 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cc⟩}
       · have c0:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cc⟩:=(ax.2 c0).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cc⟩
    obtain ⟨b1,cb,ca,c5⟩:=ih (g6 cm.a a) (g6 cm.b b) r c4 b0
     (λx hx=>bs x (by simp[hx])) c2 eb cx (by rw[d5];exact mR _ ch) m q
    exact ⟨b1,cb,ca.trans c3,c5⟩
  · obtain ⟨e0,a1,d1⟩:=p7 ha
    have ea:cm.a≠[]:=λh0=>by simp[h0] at a1
    have dm:=g8 ey bh (a2 e0 (by simp[a1])) (Ne.symm (a0 e0 (by simp[a1]))) d1
    have ew:∀x∈cm.a,c x.w.tt≠c f.w.tt:=λx hx=>by rw[j.1 x hx e0 a1];exact dm.symm
    have es:∀x∈cm.b,c x.w.tt=c f.w.tt:=λx hx=>(by have h1:=j.2.2.1 e0 a1 x hx;have ff:=j.2.2.2.2 x hx;have d2:=j.2.2.2.1 e0 a1;omega)
    have c3:(a8 t++g6 cm.b a++g6 cm.a b++a8 r).Perm (a8 (cm::t)++a++b++a8 r):=by
     simp only[a8,CV,d5]
     have p1:(cm.a++cm.b++t.flatMap (λc=>c.a++c.b)++a++b).Perm
           (t.flatMap (λc=>c.a++c.b)++cm.b++a++cm.a++b):=by
       have q0:=(pAC (l₁:=cm.a) (l₂:=cm.b)).append_right (t.flatMap (λc=>c.a++c.b)++a++b);have q1:=(pAC (l₁:=cm.b++cm.a) (l₂:=t.flatMap (λc=>c.a++c.b))).append_right (a++b);have q2:=Perm.append_left (t.flatMap (λc=>c.a++c.b)++cm.b) ((pAC (l₁:=cm.a) (l₂:=a)).append_right b);simp only[BS] at q0 q1 q2 ⊢;exact (q0.trans q1).trans q2
     simpa only[BS] using (p1.append_right (r.flatMap (λc=>c.a++c.b))).symm
    obtain ⟨c4,b0⟩:=v (g6 cm.b a) (g6 cm.a b) r c3;have m:∀x∈g6 cm.b a,c x.w.tt=c f.w.tt:=λx hx=>(by rw[d5,BJ] at hx;exact hx.elim (es x) (d0 x));have q:∀x∈g6 cm.a b,c x.w.tt≠c f.w.tt:=λx hx=>(by rw[d5,BJ] at hx;exact hx.elim (ew x) (hb_ne x))
    have eb:R6 hi c ⟨g6 cm.b a,g6 cm.a b⟩:=by
     refine ⟨λx hx y hy=>(m x hx).trans (m y hy).symm,λx hx y hy=>?_,λx hx y hy fn=>q y hy (fn.symm.trans (m x hx)),
          λx hx=>by rw[m x hx];exact e3,
          λx hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.1 x) (c1.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ff:=hx.elim (j.2.2.2.1 x) (c1.2.2.2.2 x);have g0:=hy.elim (j.2.2.2.1 y) (c1.2.2.2.2 y);omega
    have cx:z6 ⟨g6 cm.b a,g6 cm.a b⟩:=by
     refine ⟨λh0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) ea,λ_=>⟨λx hx=>?_,λy hy=>?_⟩⟩
     · dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2
       · have z:cm.b≠[]:=fun h0=>by simp[h0] at h1
         obtain ⟨y,hy,cd⟩:=(b2.2 z).2 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cd⟩
       {by_cases c0:b=[];{have fc:=D1 (ax.1 c0) h2 ch;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a1,fc▸d1⟩};{obtain ⟨y,hy,cd⟩:=(ax.2 c0).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cd⟩}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{by_cases e4:cm.b=[];{have fr:=D1 (b2.1 e4) h1 a1;exact ⟨f,by dsimp only;rw[d5];exact mR _ ch,fr▸(ds e0 f).trans d1⟩};{obtain ⟨x,hx,cc⟩:=(b2.2 e4).1 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cc⟩}}
       · have c0:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cc⟩:=(ax.2 c0).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cc⟩
    obtain ⟨b1,cb,ca,c5⟩:=ih (g6 cm.b a) (g6 cm.a b) r c4 b0
     (λx hx=>bs x (by simp[hx])) c2 eb cx (by rw[d5];exact mR _ ch) m q
    exact ⟨b1,cb,ca.trans c3,c5⟩
  {exfalso;obtain ⟨e1,ef,h4⟩:=p7 ha;obtain ⟨e2,d2,gs⟩:=p7 hb;have h6:=g8 ey bh (a2 e1 (by simp[ef])) (Ne.symm (a0 e1 (by simp[ef]))) h4;have h5:=g8 ey bh (a2 e2 (by simp[d2])) (Ne.symm (a0 e2 (by simp[d2]))) gs;have gc:=j.2.2.1 e1 ef e2 d2;have h1:=j.2.2.2.1 e1 ef;have h2:=j.2.2.2.2 e2 d2;omega}
def j9(j:J H9)(free:J XS)(e:J H9):J XS×J H9:=
 List.rec (motive:=λ_=>J XS->J H9->J XS×J H9) Prod.mk
  (λc _ h free e=>List.rec (motive:=λ_=>J XS×J H9) (h (g6 c.a free) e) (λ_ _ _=>h free (c::e)) c.b) j free e
lemma J5(j:J H9):∀free e (k:J XS->J H9->O),
  s9 j free e k=k (j9 j free e).1 (j9 j free e).2:=by
 induction j with
 | nil=>intro free e k;rfl
 | cons c t ih=>
  intro free e k
  cases h:c.b with
  | nil=>change List.rec (motive:=λ_=>O) (s9 t (g6 c.a free) e k) (λ_ _ _=>s9 t free (c::e) k) c.b=_;have h1:j9 (c::t) free e=j9 t (g6 c.a free) e:=(by unfold j9;simp[h]);simp only[h,h1];exact ih _ _ k
  | cons b0 bs=>change List.rec (motive:=λ_=>O) (s9 t (g6 c.a free) e k) (λ_ _ _=>s9 t free (c::e) k) c.b=_;have h1:j9 (c::t) free e=j9 t free (c::e):=(by unfold j9;simp[h]);simp only[h,h1];exact ih _ _ k
def h9(j:J XS)(c:J XS):J XS:=
 List.rec (motive:=λ_=>J XS->J XS) (λc=>c)
  (λe _ h c=>@rec (λ_=>J XS) (h c) (h (e::c)) (beq e.x 0)) j c
lemma T9(h:J XS):∀c (k:J XS->O),w5 h c k=k (h9 h c):=by
 induction h with
 | nil=>intro c k;rfl
 | cons e t j=>intro c k;change @rec (λ_=>O) (w5 t c k) (w5 t (e::c) k) (beq e.x 0)=_;have h1:h9 (e::t) c=@rec (λ_=>J XS) (h9 t c) (h9 t (e::c)) (beq e.x 0):=rfl;rw[h1];cases beq e.x 0<;>exact j _ k
lemma L9(r:J H9):∀free e,(∀c∈e,c.b≠[]) ->
  let q:=j9 r free e
  (q.1++a8 q.2).Perm (a8 r++free++a8 e) /\
  (∀c∈q.2,c∈r\/c∈e) /\
  (∀c∈q.2,c.b≠[]):=by
 induction r with
 | nil=>intro free e h;dsimp only[j9,a8,CU,CA];exact ⟨Perm.refl _,λc hc=>lR hc,h⟩
 | cons cm t ih=>
  intro free e h
  cases j:cm.b with
  | nil=>have m:j9 (cm::t) free e=j9 t (g6 cm.a free) e:=(by unfold j9;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih (g6 cm.a free) e h;refine ⟨h1.trans ?_,λc hc=>(h2 c hc).imp (mC _) id,h3⟩;simp only[a8,CV,j,BR,d5];have p:=(pAC (l₁:=cm.a) (l₂:=t.flatMap (λc=>c.a++c.b))).append_right (free++e.flatMap (λc=>c.a++c.b));simpa only[BS] using p.symm
  | cons b0 bs=>have m:j9 (cm::t) free e=j9 t free (cm::e):=(by unfold j9;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih free (cm::e) (λc hc=>by rcases mC1 hc with rfl|hc;simp[j];exact h c hc);refine ⟨h1.trans ?_,λc hc=>?_,h3⟩;{simp only[a8,CV];have p:=(pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (λc=>c.a++c.b)++free)).append_right (e.flatMap (λc=>c.a++c.b));simpa only[BS] using p.symm};{rcases h2 c hc with v|hnt';{exact lI (mC _ v)};{rcases mC1 hnt' with rfl|hnt';exact lI (by simp);exact lR hnt'}}
lemma K7(h:J XS):∀c,
  (h9 h c++h.filter (λe=>!beq e.x 0)).Perm (h++c):=by
 induction h with
 | nil=>intro c;simp[h9]
 | cons e t j=>intro c;have h1:h9 (e::t) c=@rec (λ_=>J XS) (h9 t c) (h9 t (e::c)) (beq e.x 0):=rfl;rw[h1];cases m:beq e.x 0;{simp only[m,CE,CT,↓reduceIte];exact List.perm_middle.trans ((j c).cons e)};{simp only[m,CE,CS,AJ,↓reduceIte];exact (j (e::c)).trans pMd}
lemma R2(c:J XS) :
  (h9 c []++c.filter (λe=>!beq e.x 0)).Perm c:=by
 simpa only[BR] using K7 c []
lemma U3(F:ℕ->ℕ->O)(onOdd:O) :
  ∀l e,n7 F onOdd l e=true->onOdd=true\/∃v1 v2,F v1 v2=true:=by
 intro l;induction l with
 | nil=>
  intro e h;change s9 e [] [] (λ_ nt=>g3 nt F)=true at h;rw[J5] at h
  cases r:(j9 e [] []).2 with
  | nil=>rw[r] at h;exact lR ⟨1,1,h⟩
  | cons c m=>
   rw[r] at h;cases m with
   | nil=>
    cases j:c.a with
    | nil=>simp[g3,j] at h;exact lR ⟨0,0,h⟩
    | cons a0 as=>
     cases as with
     | nil=>
      cases hb:c.b with
      | nil=>simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs=>
       cases bs with
       | nil=>simp[g3,j,hb] at h;exact lR ⟨a0.w.tt,b0.w.tt,h⟩
       | cons _ _=>simp[g3,j,hb] at h;exact lR ⟨a0.w.tt,0,h⟩
     | cons _ _=>
      cases hb:c.b with
      | nil=>simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs=>
       cases bs with
       | nil=>simp[g3,j,hb] at h;exact lR ⟨b0.w.tt,0,h⟩
       | cons _ _=>simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
   | cons _ _=>simp[g3] at h;exact lR ⟨0,0,h⟩
 | cons f t ih=>
  intro e h;change @rec (λ_=>O) (z3 onOdd (n7 F onOdd t) f e [f] [] []) (n7 F onOdd t e) (beq f.x 0)=true at h;cases hx:beq f.x 0<;>simp only[hx] at h
  {by_cases q:onOdd=true;{exact lI q};{obtain ⟨z,v⟩:=bc (λht=>q ht) f e [f] [] [] h;exact ih z v}};{exact ih e h}
lemma r3{c e t:ℕ}(h:g1 c e t=false):t≠c:=λj=>by subst j;unfold g1 at h;rw[AS] at h;cases h1:beq t 1<;>rw[h1] at h<;>exact bN h
lemma J3{c e t:ℕ}(h:g1 c e t=false):t≠e:=λj=>by subst j;unfold g1 at h;rw[AS] at h;cases h1:beq c 1<;>cases h2:beq t c<;>rw[h1,h2] at h<;>exact bN h
lemma R3{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{hv:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(h7:KS tm fm S 1 f hv c Pi){xs:J XS}(hp:(xs.map (λe=>e.w.tt)).Nodup)(e3:∀e∈xs,D6 tm fm S hv e)(F:ℕ->ℕ->O)(onOdd:O) : ∃v1 v2,n7 F onOdd xs []=F v1 v2/\(v1=0->∀u,∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\
   (∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true):=by
 have gc:∀e∈xs,c e.w.tt=0\/c e.w.tt=1:=λe v=>by
  have:=h7.lab e.w.tt (e3 e v).mem;omega
 have h4:∀(l:J XS) (cs:J H9),((l.filter (λe=>!beq e.x 0)++a8 cs).map (λe=>e.w.tt)).Nodup->(∀e∈l,e∈xs)->(∀e∈a8 cs,e∈xs)->(∀cm∈cs,R6 1 c cm/\z6 cm)->∃c0,n7 F onOdd l cs=n7 F onOdd [] c0/\(a8 c0).Perm (l.filter (λe=>!beq e.x 0)++a8 cs) /\
     (∀cm∈c0,R6 1 c cm/\z6 cm):=by
  intro l;induction l with
  | nil=>intro cs _ _ _ f3;exact ⟨cs,rfl,Perm.refl _,f3⟩
  | cons e t ih=>
   intro cs b2 hl h5 f3
   change ∃c0,@rec (λ_=>O)
     (z3 onOdd (n7 F onOdd t) e cs [e] [] [])
     (n7 F onOdd t cs) (beq e.x 0)=_/\_
   cases hx:beq e.x 0
   · simp only[hx,CE,CT,↓reduceIte,CB] at b2 ⊢;have ew:=hl e (by simp);have ec:((a8 cs++[e]++[]++a8 []).map (fun (u:XS)=>u.w.tt)).Nodup:=(by simp only[a8,CU,BR];rw[BM,BU] at b2;have d1:(a8 cs).Sublist (t.filter (fun x=>!beq x.x 0)++a8 cs):=List.sublist_append_right _ _;have fa:=b2.2.sublist (d1.map _);have d0:e.w.tt∉(a8 cs).map (fun (u:XS)=>u.w.tt):=fun hm=>b2.1 ((d1.map _).subset hm);exact ((pAC (l₁:=a8 cs) (l₂:=[e])).map _).nodup_iff.2 (nodup_cons.2 ⟨d0,fa⟩));have h6:R6 1 c ⟨[e],[]⟩:=⟨fun x hx y hy=>by simp at hx hy;rw[hx,hy],by simp,by simp,fun x hx=>by simp at hx;rw[hx];exact gc e ew,by simp⟩;have fr:z6 ⟨[e],[]⟩:=⟨fun _=>rfl,fun h0=>absurd rfl h0⟩
     obtain ⟨h8,hz,dm,hn⟩:=T0 h7 le_rfl onOdd _ e (e3 e ew) (gc e ew) cs [e] [] [] ec
      (λu hu=>by simp only[a8,CU,BR,BJ,BW] at hu;rcases hu with h1|rfl;exact e3 u (h5 u h1);exact e3 u ew)
      f3 (by simp) h6 fr (by simp) (λx hx=>by simp at hx;rw[hx]) (by simp)
     have e0:(t.filter (λx=>!beq x.x 0)++a8 h8).Perm (e::(t.filter (λx=>!beq x.x 0)++a8 cs)):=(by have p1:(a8 h8).Perm (e::a8 cs):=(by refine dm.trans ?_;simpa only[a8,CU,BR,BX] using pAC (l₁:=a8 cs) (l₂:=[e]));exact (Perm.append_left _ p1).trans pMd)
     obtain ⟨c0,hj,f2,hk⟩:=ih h8 ((e0.map _).nodup_iff.2 b2) (λu hu=>hl u (by simp[hu]))
      (λu hu=>by have:=dm.subset hu;simp only[a8,CU,BR,BJ,BW] at this;rcases this with h1|rfl;exact h5 u h1;exact ew) hn
     exact ⟨c0,hz.trans hj,f2.trans e0,hk⟩
   {simp only[hx,CE,CS,AJ,↓reduceIte] at b2 ⊢;exact ih cs b2 (λu hu=>hl u (by simp[hu])) h5 f3}
 have eb:((xs.filter (λe=>!beq e.x 0)++a8 []).map (λe=>e.w.tt)).Nodup:=(by simp only[a8,CU,BR];exact hp.sublist (filter_sublist.map _));obtain ⟨c0,ff,c2,fc⟩:=h4 xs [] eb (λ_ h=>h) (by simp[a8]) (by simp);set pr:=j9 c0 [] [];obtain ⟨ea,c4,d2⟩:=L9 c0 [] [] (by simp);have ax:∀e∈a8 pr.2,e∈xs.filter (λx=>!beq x.x 0):=λe v=>(by obtain ⟨cm,ch,hs⟩:=mem_flatMap.1 v;have fn:cm∈c0:=(c4 cm ch).elim id (λh0=>by simp at h0);have hm:=c2.subset (mem_flatMap.2 ⟨cm,fn,hs⟩);simpa only[a8,CU,BR] using hm);have j:∀e∈a8 pr.2,e∈xs:=λe v=>(mem_filter.1 (ax e v)).1;have c5:∀e∈a8 pr.2,e.w.tt≠0:=λe v h0=>(by have hd:e.x≠0:=(by have hf:=(mem_filter.1 (ax e v)).2;intro hx0;rw[hx0] at hf;simp at hf);obtain ⟨r,hr⟩:∃r,e.x.testBit r=true:=(by by_contra gs;push Not at gs;exact hd (tE λr=>by rw[AD];cases hb:e.x.testBit r;rfl;exact absurd hb (gs r)));obtain ⟨_,ci,_,hq⟩:=(e3 e (j e v)).hx r hr;have ft:=(h7.fp e.w.tt (e3 e (j e v)).mem _ _ hq).1;rw[h0,AD] at ft;exact bN ft);have e1:((a8 pr.2).map (λe=>e.w.tt)).Nodup:=(by have eq:(pr.1++a8 pr.2).Perm (xs.filter (λe=>!beq e.x 0)):=(by refine ea.trans ?_;simpa only[a8,CU,BR] using c2);have cd:=(eq.map _).nodup_iff.2 (hp.sublist (filter_sublist.map _));rw[CF,BT] at cd;exact cd.2.1);have c1:∀cm∈pr.2,z6 cm:=λcm ch=>((c4 cm ch).elim (fc cm) (λh0=>by simp at h0)).2;rw[ff];change ∃v1 v2,s9 c0 [] [] (λ_ nt=>g3 nt F)=F v1 v2/\_;rw[J5]
 cases ca:pr.2 with
 | nil=>refine ⟨1,1,rfl,λh=>by omega,λu hu=>?_⟩;simp[g1] at hu
 | cons cm1 hc=>
  cases hc with
  | nil=>
   have hE:=c1 cm1 (by rw[ca];simp);have hb_ne:=d2 cm1 (by rw[ca];simp);have q:((cm1.a++cm1.b).map (λe=>e.w.tt)).Nodup:=(by simpa only[a8,ca,CV,CU,BR] using e1);rw[CF,BT] at q;have m:∀e∈cm1.a++cm1.b,e∈xs:=λe v=>j e (by simp[a8,ca,v]);have cx:∀e∈cm1.a++cm1.b,e.w.tt≠0:=λe v=>c5 e (by simp[a8,ca,v])
   cases ha:cm1.a with
   | nil =>
     exfalso
     cases hb:cm1.b with
     | nil=>exact hb_ne hb
     | cons b0 bs=>obtain ⟨x,hx,_⟩:=(hE.2 hb_ne).2 b0 (by simp[hb]);simp[ha] at hx
   | cons a0 as =>
     cases as with
     | nil=>
      cases hb:cm1.b with
      | nil=>exact absurd hb hb_ne
      | cons b0 bs=>
       cases bs with
       | nil=>refine ⟨a0.w.tt,b0.w.tt,by simp[g3,ha,hb],λh0=>absurd h0 (cx a0 (by simp[ha])),λu hu=>?_⟩;have e4:u≠a0.w.tt:=r3 hu;have ef:u≠b0.w.tt:=J3 hu;obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a0 (by simp[ha]);rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a0,m a0 (by simp[ha]),b0,m b0 (by simp[hb]),q.2.2 _ (by simp[ha]) _ (by simp[hb]),Ne.symm e4,Ne.symm ef,hh⟩
       | cons b1 bs'=>refine ⟨a0.w.tt,0,by simp[g3,ha,hb],λh0=>absurd h0 (cx a0 (by simp[ha])),λu hu=>?_⟩;have e4:u≠a0.w.tt:=r3 hu;have cb:=q.2.1;rw[hb,BM,BU] at cb;have ex:b0.w.tt≠b1.w.tt:=λv=>cb.1 (v▸mM (by simp));have ⟨b',z,ey⟩:∃b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],λh1=>ex (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨x,hx,hh⟩:=(hE.2 hb_ne).2 b' z;rw[ha,BW] at hx;rw[hx] at hh;exact ⟨b',m b' (by simp[z]),a0,m a0 (by simp[ha]),λv=>q.2.2 _ (by simp[ha]) _ (mM z) v.symm,ey,Ne.symm e4,hh⟩
     | cons a1 as'=>
      cases hb:cm1.b with
      | nil=>exact absurd hb hb_ne
      | cons b0 bs=>
       cases bs with
       | nil=>refine ⟨b0.w.tt,0,by simp[g3,ha,hb],λh0=>absurd h0 (cx b0 (by simp[hb])),λu hu=>?_⟩;have ef:u≠b0.w.tt:=r3 hu;have cc:=q.1;rw[ha,BM,BU] at cc;have f0:a0.w.tt≠a1.w.tt:=λv=>cc.1 (v▸mM (by simp));have ⟨a',a2,f1⟩:∃a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],λh1=>f0 (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a' a2;rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a',m a' (by simp[a2]),b0,m b0 (by simp[hb]),q.2.2 _ (mM a2) _ (by simp[hb]),f1,Ne.symm ef,hh⟩
       | cons b1 bs'=>have bh:∀u,∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=(by intro u;by_cases e4:u∈cm1.a.map (λe=>e.w.tt);{have ef:u∉cm1.b.map (λe=>e.w.tt):=λj1=>q.2.2 u e4 u j1 rfl;have cc:=q.1;rw[ha,BM,BU] at cc;have f0:a0.w.tt≠a1.w.tt:=λv=>cc.1 (v▸mM (by simp));have ⟨a',a2,f1⟩:∃a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],λh1=>f0 (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨b',z,hh⟩:=(hE.2 hb_ne).1 a' a2;exact ⟨a',m a' (by simp[a2]),b',m b' (by simp[z]),q.2.2 _ (mM a2) _ (mM z),f1,λv=>ef (v▸mM z),hh⟩};{have cb:=q.2.1;rw[hb,BM,BU] at cb;have ex:b0.w.tt≠b1.w.tt:=λv=>cb.1 (v▸mM (by simp));have ⟨b',z,ey⟩:∃b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],λh1=>ex (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨a',a2,hh⟩:=(hE.2 hb_ne).2 b' z;exact ⟨b',m b' (by simp[z]),a',m a' (by simp[a2]),λv=>q.2.2 _ (mM a2) _ (mM z) v.symm,ey,λv=>e4 (v▸mM a2),hh⟩});exact ⟨0,0,by simp[g3,ha,hb],λ_=>bh,λu _=>bh u⟩
  | cons cm2 rest'=>
   have bh:∀u,∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=by
     intro u;have c3:(((cm1.a++cm1.b)++(cm2.a++cm2.b)).map (λe=>e.w.tt)).Nodup:=(by have d1:((cm1.a++cm1.b)++(cm2.a++cm2.b)).Sublist (a8 pr.2):=(by simp only[a8,ca,CV];simpa only[BS] using List.sublist_append_left ((cm1.a++cm1.b)++(cm2.a++cm2.b)) (rest'.flatMap (λc=>c.a++c.b)));exact e1.sublist (d1.map _));rw[CF,BT] at c3
     have es:∀(cm:H9),cm∈pr.2->((cm.a++cm.b).map (λe=>e.w.tt)).Nodup->u∉(cm.a++cm.b).map (λe=>e.w.tt) ->
       ∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=by
      intro cm ch g0 hu;have gk:=d2 cm ch;have j2:=c1 cm ch;rw[CF,BT] at g0
      cases hb:cm.b with
      | nil=>exact absurd hb gk
      | cons b0 bs=>obtain ⟨a0,ht,hh⟩:=(j2.2 gk).2 b0 (by simp[hb]);have e2:a0∈cm.a++cm.b:=mL _ ht;have hb_mem:b0∈cm.a++cm.b:=mR _ (by simp[hb]);exact ⟨b0,j b0 (mem_flatMap.2 ⟨cm,ch,hb_mem⟩),a0,j a0 (mem_flatMap.2 ⟨cm,ch,e2⟩),λv=>g0.2.2 _ (mM ht) _ (by simp[hb]) v.symm,λv=>hu (v▸mM hb_mem),λv=>hu (v▸mM e2),hh⟩
     by_cases hg:u∈(cm1.a++cm1.b).map (λe=>e.w.tt);{exact es cm2 (by simp[ca]) c3.2.1 (λhw=>c3.2.2 u hg u hw rfl)};{exact es cm1 (by simp[ca]) c3.1 hg}
   exact ⟨0,0,by simp[g3],λ_=>bh,λu _=>bh u⟩
lemma X1(f:XS)(m:J XS):∀(k:J XS->O),G7 f m k=k (m.filter (v9 f)):=by
 induction m with
 | nil=>intro k;rfl
 | cons e t ih=>intro k;change @rec (λ_=>O) (G7 f t k) (G7 f t (λr=>k (e::r))) (v9 f e)=_;cases h:v9 f e;{simp only[h,CE,AJ,↓reduceIte];exact ih k};{simp only[h,CE,↓reduceIte];exact ih (λr=>k (e::r))}
lemma bq{m:J XS}(c:(m.map (λe=>e.w.tt)).Nodup)(h:dz m=true) :
  ∃a∈m,∃b∈m,a.w.tt≠b.w.tt/\v9 a b=true:=by
 induction m with
 | nil=>exact bN h
 | cons f t ih=>
  rw[BM,BU] at c
  cases t with
  | nil=>exact bN h
  | cons u t1=>change @rec (λ_=>O) (dz (u::t1)) true (B3 f (u::t1))=true at h;cases r:B3 f (u::t1);{rw[r] at h;obtain ⟨a,x,b,hb,j,q⟩:=ih c.2 h;exact ⟨a,mC _ x,b,mC _ hb,j,q⟩};{obtain ⟨b,hb,q⟩:=p7 r;exact ⟨f,by simp,b,mC _ hb,λv=>c.1 (v▸mM hb),q⟩}
lemma aa{m:J XS}(j:(m.map (λe=>e.w.tt)).Nodup)(h:bg m=true) : ∃a∈m,∃b∈m,∃c∈m,a.w.tt≠b.w.tt/\a.w.tt≠c.w.tt/\b.w.tt≠c.w.tt /\
   v9 a b=true/\v9 a c=true/\v9 b c=true:=by
 induction m with
 | nil=>exact bN h
 | cons f t ih=>
  rw[BM,BU] at j
  cases t with
  | nil=>exact bN h
  | cons z t1=>
   cases t1 with
   | nil=>exact bN h
   | cons u2 t2=>change @rec (λ_=>O) (bg (z::u2::t2)) true (G7 f (z::u2::t2) dz)=true at h;rw[X1] at h;cases hf:dz ((z::u2::t2).filter (v9 f));{rw[hf] at h;obtain ⟨a,ha,b,hb,c,hc,h1,h2,h3,e1,e2,e3⟩:=ih j.2 h;exact ⟨a,mC _ ha,b,mC _ hb,c,mC _ hc,h1,h2,h3,e1,e2,e3⟩};{have q:=j.2.sublist ((filter_sublist (p:=v9 f)).map _);obtain ⟨b,hb,c,hc,a2,r⟩:=bq q hf;obtain ⟨x,a1⟩:=mem_filter.1 hb;obtain ⟨v,a0⟩:=mem_filter.1 hc;exact ⟨f,by simp,b,mC _ x,c,mC _ v,λhe=>j.1 (he▸mM x),λhe=>j.1 (he▸mM v),a2,a1,a0,r⟩}
lemma Z9{m:J XS}(j:(m.map (λe=>e.w.tt)).Nodup)(h:bf m=true) : ∃a∈m,∃b∈m,∃c∈m,∃d∈m,a.w.tt≠b.w.tt/\a.w.tt≠c.w.tt/\a.w.tt≠d.w.tt/\b.w.tt≠c.w.tt/\b.w.tt≠d.w.tt/\c.w.tt≠d.w.tt /\
   v9 a b=true/\v9 a c=true/\v9 a d=true/\v9 b c=true/\v9 b d=true/\v9 c d=true:=by
 induction m with
 | nil=>exact bN h
 | cons f t ih=>
  rw[BM,BU] at j
  cases t with
  | nil=>exact bN h
  | cons u1 t1=>
   cases t1 with
   | nil=>exact bN h
   | cons u2 t2=>
    cases t2 with
    | nil=>exact bN h
    | cons u3 t3=>change @rec (λ_=>O) (bf (u1::u2::u3::t3)) true (G7 f (u1::u2::u3::t3) bg)=true at h;rw[X1] at h;cases hf:bg ((u1::u2::u3::t3).filter (v9 f));{rw[hf] at h;obtain ⟨a,ha,b,hb,c,hc,d,hd,r⟩:=ih j.2 h;exact ⟨a,mC _ ha,b,mC _ hb,c,mC _ hc,d,mC _ hd,r⟩};{have q:=j.2.sublist ((filter_sublist (p:=v9 f)).map _);obtain ⟨b,hb,c,hc,d,hd,b2,b1,b0,ebc,ebd,ecd⟩:=aa q hf;obtain ⟨a0,ax⟩:=mem_filter.1 hb;obtain ⟨z,a2⟩:=mem_filter.1 hc;obtain ⟨x,a1⟩:=mem_filter.1 hd;exact ⟨f,by simp,b,mC _ a0,c,mC _ z,d,mC _ x,λv=>j.1 (v▸mM a0),λv=>j.1 (v▸mM z),λv=>j.1 (v▸mM x),b2,b1,b0,ax,a2,a1,ebc,ebd,ecd⟩}
lemma be {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {q:ℕ->ℕ->ℕ->Prop} {b2:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (m:KS tm fm S 2 f q b2 Pi) {x:J XS} (z:(x.map (λe=>e.w.tt)).Nodup)
  (j:∀e∈x,D6 tm fm S q e) (h:bf x=true):False:=by
 obtain ⟨a,v,b,hb,c,t,d,r,b1,b0,ax,a2,a1,a0,eab,eac,ead,ebc,ebd,ecd⟩:=Z9 z h;have la:=m.lab a.w.tt (j a v).mem;have lb:=m.lab b.w.tt (j b hb).mem;have lc:=m.lab c.w.tt (j c t).mem;have ld:=m.lab d.w.tt (j d r).mem;have nab:=g8 m (j a v) (j b hb) b1 eab;have nac:=g8 m (j a v) (j c t) b0 eac;have gt:=g8 m (j a v) (j d r) ax ead;have nbc:=g8 m (j b hb) (j c t) a2 ebc;have nbd:=g8 m (j b hb) (j d r) a1 ebd;have ncd:=g8 m (j c t) (j d r) a0 ecd;omega
lemma H8(all m:J XS) : ∀k:J XS->J XS->O,
    ∃js c,m9 all m k=k js c/\(js++c).Perm m:=by
 induction m with
 | nil=>intro k;exact ⟨[],[],rfl,Perm.refl _⟩
 | cons e t ih=>
  intro k
  change ∃js c,@rec (λ_=>O)
    (@rec (λ_=>O) (m9 all t (λjs fr=>k js (e::fr))) (m9 all t (λjs fr=>k (e::js) fr)) (e7 e all))
    (m9 all t (λjs fr=>k js (e::fr))) (beq e.x 0)=k js c/\_
  cases q:beq e.x 0
  · simp only[q];cases r:e7 e all<;>simp only[r]
    {obtain ⟨js,fr,h,j⟩:=ih (λjs fr=>k js (e::fr));exact ⟨js,e::fr,h,List.perm_middle.trans (j.cons e)⟩};{obtain ⟨js,fr,h,j⟩:=ih (λjs fr=>k (e::js) fr);exact ⟨e::js,fr,h,j.cons e⟩}
  {simp only[q];obtain ⟨js,fr,h,j⟩:=ih (λjs fr=>k js (e::fr));exact ⟨js,e::fr,h,List.perm_middle.trans (j.cons e)⟩}
def cq(c:ℕ):J (XS×ℕ)->Prop
  | []=>True
  | (_,cR)::t=>(∀k,cR.testBit k=true↔c.testBit k=true\/(n9 (t.map fst)).testBit k=true)/\cq c t
lemma U6(c:ℕ)(js:J XS) : ∀k:J (XS×ℕ)->ℕ->O,∃e s,N7 c js k=k e s/\e.map fst=js/\(∀b,s.testBit b=true↔c.testBit b=true\/(n9 js).testBit b=true) /\
  cq c e:=by
 induction js with
 | nil=>intro k;exact ⟨[],c,rfl,rfl,λb=>by simp[n9],trivial⟩
 | cons a t ih=>intro k;obtain ⟨e,s,q,h,j,m⟩:=ih (λe s=>st (lor s a.w.sp) λs'=>k ((a,s)::e) s');refine ⟨(a,s)::e,lor s a.w.sp,by change N7 c t _=_;rw[q,b8],by simp[h],λb=>?_,⟨λb=>by rw[h];exact j b,m⟩⟩;change (lor s a.w.sp).testBit b=true↔c.testBit b=true\/(lor a.w.sp (n9 t)).testBit b=true;rw[no,no,AB,AB,AF,AF,j b];tauto
lemma d8{tm fm j e:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{c0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(q:KS tm fm S j f c0 c Pi)(a2:1≤e){xc xs y cov:ℕ}(f9:d4 tm fm e Pi xc xs y)(a1:∀z∈S,1≤c z->c z≤e->∀r (hr:r<(a5 tm).length),∀t (hc:t<(a5 fm).length),x6 z ((a5 tm)[r]'hr) ((a5 fm)[t]'hc)->cov.testBit (GS*r+t)=true) :
  b3 xs y cov=true:=by
 cases w:b3 xs y cov;{exfalso;rw[f9.hxs] at w;obtain ⟨r,_,t,_,b1,b0,h⟩:=J6 f9.hy_lt w;obtain ⟨hr,f1,bs⟩:=f9.hx r b1;obtain ⟨hc,t1,bh⟩:=f9.hy t b0;have b2:=q.fq e _ _ _ _ bs bh;obtain ⟨z,v,a0,x,m⟩:=q.s3 e _ _ a2 b2;have ax:=a1 z v a0 x r hr t hc (q.fp z v _ _ m);rw[ax] at h;exact bN h};{rfl}
lemma b6{tm fm:ℕ}(fy:(a5 fm).length≤GC){e:XS}(v:n3 tm fm e.w){r c:ℕ}(x:r<(a5 tm).length)(t:c<(a5 fm).length)(h:x6 e.w.tt ((a5 tm)[r]) ((a5 fm)[c])) :
  e.w.sp.testBit (GS*r+c)=true:=by
 have j:0<GS:=(by norm_num [GS]);have q:(GS*r+c)/GS=r:=(by rw[mul_add_div j,nDL (lTL t (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have m:(GS*r+c) %GS=c:=(by rw[BG,nML (lTL t (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rw[(v.fv fy).2,q,m];obtain ⟨h1,h2⟩:=(v.fw x t).1 h;simp[x,h1,h2]
lemma d4.zero(tm fm c:ℕ)(Pi:ℕ->ℕ->ℕ->Prop):d4 tm fm c Pi 0 0 0:=⟨(p4 _).symm,two_pow_pos GC,by simp,by simp⟩
structure gg (tm fm : ℕ) (S : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (c : ℕ->ℕ) (Pi : ℕ->ℕ->ℕ->Prop)
  (freeM:J XS) (covFr:ℕ) (c0 c1:J XS) (x1c x1s y1 covC1:ℕ) (c2:J XS) (x2c x2s y2 covC2:ℕ):Prop where
 hnd:((freeM++c0++c1++c2).map (λe=>e.w.tt)).Nodup
 hfr:∀e∈freeM,b9 tm fm S env e
 hc0:∀e∈c0,b9 tm fm S env e/\c e.w.tt=0
 hc1:∀e∈c1,b9 tm fm S env e/\c e.w.tt=1
 hc2:∀e∈c2,b9 tm fm S env e/\c e.w.tt=2
 fe:∀x∈S,∃e∈freeM++c0++c1++c2,e.w.tt=x
 fb:d4 tm fm 1 Pi x1c x1s y1
 fd:d4 tm fm 2 Pi x2c x2s y2
 fg:∀e∈freeM,∀k,e.w.sp.testBit k=true->covFr.testBit k=true
 hcov1:∀e∈c1,∀k,e.w.sp.testBit k=true->covC1.testBit k=true
 hcov2:∀e∈c2,∀k,e.w.sp.testBit k=true->covC2.testBit k=true
structure F4 where
 d0:J XS
 f1:J XS
 f2:J XS
 nfr:J XS
def N6(z w m y1 j y2:ℕ)(c1 c2 h c0:J XS):F4:=
 List.rec (motive:=λ_=>J XS->J XS->J XS->J XS->F4)
  F4.mk
  (λe _ ih d0 f1 f2 c=>@rec (λ_=>F4)
   (let r:=@rec (λ_=>O) false
     (@rec (λ_=>O) (b3 (lor m e.xs) (lor y1 e.y) z) true (beq m 0))
     (Bool.not (e7 e c1))
    let q:=@rec (λ_=>O) false
     (@rec (λ_=>O) (b3 (lor j e.xs) (lor y2 e.y) w) true (beq j 0))
     (Bool.not (e7 e c2))
    let v:=@rec (λ_=>J XS) f1 (e::f1) r;let t:=@rec (λ_=>J XS) f2 (e::f2) q
    @rec (λ_=>F4)
     (ih (e::d0) v t c)
     (ih d0 v t (e::c))
     (Bool.or r q))
   (ih d0 (e::f1) (e::f2) (e::c)) (beq e.x 0))
  h c0 [] [] []
lemma W8(q m j y1 h y2:ℕ)(c1 c2 c:J XS) : ∀d0 f1 f2 nfr (k:J XS->J XS->J XS->J XS->O),E2 q m j y1 h y2 c1 c2 c d0 f1 f2 nfr k =
    let r:=List.rec (motive:=λ_=>J XS->J XS->J XS->J XS->F4) F4.mk
     (λe _ v d0 f1 f2 nfr=>@rec (λ_=>F4)
      (let z:=@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor j e.xs) (lor y1 e.y) q) true (beq j 0)) (Bool.not (e7 e c1))
       let w:=@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor h e.xs) (lor y2 e.y) m) true (beq h 0)) (Bool.not (e7 e c2));let a1:=@rec (λ_=>J XS) f1 (e::f1) z;let a0:=@rec (λ_=>J XS) f2 (e::f2) w
       @rec (λ_=>F4) (v (e::d0) a1 a0 nfr) (v d0 a1 a0 (e::nfr)) (Bool.or z w))
      (v d0 (e::f1) (e::f2) (e::nfr)) (beq e.x 0)) c d0 f1 f2 nfr
    k r.d0 r.f1 r.f2 r.nfr:=by
 induction c with
 | nil=>intro d0 f1 f2 nfr k;rfl
 | cons e t v=>
  intro d0 f1 f2 nfr k;dsimp only[E2];cases hx:beq e.x 0
  · simp only[hx]
    cases h1:@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor j e.xs) (lor y1 e.y) q) true (beq j 0)) (Bool.not (e7 e c1)) <;>
    cases h2:@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor h e.xs) (lor y2 e.y) m) true (beq h 0)) (Bool.not (e7 e c2)) <;>
    simp only[h1,h2,Bool.or_false,AL,AK]<;>exact v _ _ _ _ k
  {simp only[hx];exact v _ _ _ _ k}
lemma R1(h e m t j q:ℕ)(w v c x:J XS)(k:J XS->J XS->J XS->J XS->O) : E2 h e m t j q w v c x [] [] [] k =
 let r:=N6 h e m t j q w v c x
 k r.d0 r.f1 r.f2 r.nfr:=W8 h e m t j q w v c x [] [] [] k
lemma R0{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{ea:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(cm:KS tm fm S 2 f ea c Pi)(fy:(a5 fm).length≤GC){m:J XS}{covFr:ℕ}{c0 c1:J XS}{ff c5 y1 q:ℕ}{c2:J XS}{fc c4 y2 covC2:ℕ}(j:gg tm fm S ea c Pi m covFr c0 c1 ff c5 y1 q c2 fc c4 y2 covC2) :
   let r:=N6 (lor q covFr) (lor (lor q covFr) covC2) c5 y1 c4 y2 c1 c2 m c0
   (r.nfr++r.d0).Perm (m++c0) /\
   (∀e∈r.d0,b9 tm fm S ea e/\c e.w.tt=0) /\
   (∀e∈r.nfr,e∈m)/\(∀e∈r.f1,e∈m)/\(∀e∈r.f2,e∈m) /\
   (∀x∈S,c x=0->∃e∈r.d0++r.nfr,e.w.tt=x) /\
   (∀x∈S,c x=1->∃e∈c1++r.f1,e.w.tt=x) /\
   (∀x∈S,c x=2->∃e∈c2++r.f2,e.w.tt=x):=by
 have ec:∀e∈m,∀u∈c1,e.w.tt≠u.w.tt:=λe he u hu=>(by have hnd:=j.hnd;rw[CF,BT] at hnd;have eq:=hnd.1;rw[CF,BT] at eq;exact eq.2.2 _ (mM (mL _ he)) _ (mM hu));have eb:∀e∈m,∀u∈c2,e.w.tt≠u.w.tt:=λe he u hu=>(by have hnd:=j.hnd;rw[CF,BT] at hnd;exact hnd.2.2 _ (mM (mL _ (mL _ he))) _ (mM hu))
 have ch:∀z∈S,1≤c z->c z≤1->∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
     x6 z ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->(q|||covFr).testBit (GS*r+ci)=true:=by
   intro z es hc1 hc2 r hr ci hc bh;obtain ⟨e,he,rfl⟩:=j.fe z es;rw[AB,AF];simp only[BJ] at he;rcases he with ((hf|h0)|h1)|h2;{exact lR (j.fg e hf _ (b6 fy (j.hfr e hf).1.ws hr hc bh))}
   . have:=(j.hc0 e h0).2;omega
   {exact lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc bh))}
   . have:=(j.hc2 e h2).2;omega
 have cd:∀z∈S,1≤c z->c z≤2->∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
     x6 z ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->((q|||covFr)|||covC2).testBit (GS*r+ci)=true:=by
   intro z es hc1 hc2 r hr ci hc bh;obtain ⟨e,he,rfl⟩:=j.fe z es;rw[AB,AB,AF,AF];simp only[BJ] at he;rcases he with ((hf|h0)|h1)|h2;{exact lI (lR (j.fg e hf _ (b6 fy (j.hfr e hf).1.ws hr hc bh)))}
   . have:=(j.hc0 e h0).2;omega
   {exact lI (lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc bh)))};{exact lR (j.hcov2 e h2 _ (b6 fy (j.hc2 e h2).1.1.ws hr hc bh))}
 have b2:∀e∈m,c e.w.tt=1->(@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor c5 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c5 0))
       (Bool.not (e7 e c1)))=true:=by
   intro e he e4;have ex:e7 e c1=false:=s0 cm (j.hfr e he).1 e4 (λu hu=>⟨(j.hc1 u hu).1.1,(j.hc1 u hu).2⟩);rw[ex];simp only[CT];cases ew:beq c5 0;{simp only[ew,no];exact d8 cm le_rfl (j.fb.or_wire cm le_rfl fy (j.hfr e he) e4) ch};{rfl}
 have b1:∀e∈m,c e.w.tt=2->(@rec (λ_=>O) false (@rec (λ_=>O) (b3 (lor c4 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c4 0))
       (Bool.not (e7 e c2)))=true:=by
   intro e he e4;have ex:e7 e c2=false:=s0 cm (j.hfr e he).1 e4 (λu hu=>⟨(j.hc2 u hu).1.1,(j.hc2 u hu).2⟩);rw[ex];simp only[CT];cases ew:beq c4 0;{simp only[ew,no];exact d8 cm (by omega) (j.fd.or_wire cm (by omega) fy (j.hfr e he) e4) cd};{rfl}
 have ey:∀(l d0 f1 f2 nfr:J XS),(∀e∈l,e∈m)->(∀e∈d0,b9 tm fm S ea e/\c e.w.tt=0)->(∀e∈nfr,e∈m)->(∀e∈f1,e∈m)->(∀e∈f2,e∈m)->(∀e∈l,c e.w.tt=1->e∈l) ->
     let r:=List.rec (motive:=λ_=>J XS->J XS->J XS->J XS->F4) F4.mk
       (λe _ ih d0 f1 f2 nfr=>@rec (λ_=>F4)
          (let a0:=@rec (λ_=>O) false
             (@rec (λ_=>O) (b3 (lor c5 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c5 0))
             (Bool.not (e7 e c1))
           let b0:=@rec (λ_=>O) false
             (@rec (λ_=>O) (b3 (lor c4 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c4 0))
             (Bool.not (e7 e c2))
           let ax:=@rec (λ_=>J XS) f1 (e::f1) a0;let a2:=@rec (λ_=>J XS) f2 (e::f2) b0
           @rec (λ_=>F4) (ih (e::d0) ax a2 nfr) (ih d0 ax a2 (e::nfr)) (Bool.or a0 b0))
          (ih d0 (e::f1) (e::f2) (e::nfr)) (beq e.x 0)) l d0 f1 f2 nfr
     (r.nfr++r.d0).Perm (l++nfr++d0) /\
     (∀e∈r.d0,b9 tm fm S ea e/\c e.w.tt=0) /\
     (∀e∈r.nfr,e∈m)/\(∀e∈r.f1,e∈m)/\(∀e∈r.f2,e∈m) /\
     (∀e∈f1,e∈r.f1)/\(∀e∈f2,e∈r.f2) /\
     (∀e∈l,c e.w.tt=1->e∈r.f1)/\(∀e∈l,c e.w.tt=2->e∈r.f2):=by
   intro l;induction l with
   | nil=>intro d0 f1 f2 nfr _ e3 ca e2 e1 _;exact ⟨Perm.refl _,e3,ca,e2,e1,λ_ h=>h,λ_ h=>h,by simp,by simp⟩
   | cons e t ih =>
     intro d0 f1 f2 nfr hl e3 ca e2 e1 _;have a1:=hl e (by simp);dsimp only;cases hx:beq e.x 0
     · simp only[hx]
       set a0:=@rec (λ_=>O) false
         (@rec (λ_=>O) (b3 (lor c5 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c5 0))
         (Bool.not (e7 e c1))
       set b0:=@rec (λ_=>O) false
         (@rec (λ_=>O) (b3 (lor c4 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c4 0))
         (Bool.not (e7 e c2))
       set ax:=@rec (λ_=>J XS) f1 (e::f1) a0;set a2:=@rec (λ_=>J XS) f2 (e::f2) b0;have c3:∀u∈ax,u∈m:=λu hu=>(by cases h1:a0;{simp only[ax,h1] at hu;exact e2 u hu};{simp only[ax,h1] at hu;rcases mC1 hu with rfl|hu;exact a1;exact e2 u hu});have bs:∀u∈a2,u∈m:=λu hu=>(by cases h2:b0;{simp only[a2,h2] at hu;exact e1 u hu};{simp only[a2,h2] at hu;rcases mC1 hu with rfl|hu;exact a1;exact e1 u hu});have cc:∀u∈f1,u∈ax:=λu hu=>(by cases h1:a0;{simp only[ax,h1];exact hu};{simp only[ax,h1];exact mC _ hu});have cb:∀u∈f2,u∈a2:=λu hu=>(by cases h2:b0;{simp only[a2,h2];exact hu};{simp only[a2,h2];exact mC _ hu});cases dm:Bool.or a0 b0
       · simp only[dm];have fa:a0=false:=(by cases h1:a0;rfl;rw[h1] at dm;exact bN dm);have f3:b0=false:=(by cases h2:b0;rfl;rw[h2] at dm;cases a0<;>simp at dm)
         have f0:c e.w.tt=0:=by
          have ft:=cm.lab e.w.tt (j.hfr e a1).1.mem
          have fr:c e.w.tt≠1:=λh1=>by have:=b2 e a1 h1;dsimp only[a0] at fa;rw[fa] at this;exact bN this
          have fn:c e.w.tt≠2:=λh2=>by have:=b1 e a1 h2;dsimp only[b0] at f3;rw[f3] at this;exact bN this
          omega
         obtain ⟨hp,hd,hn,h1,h2,d2,cx,d1,cs⟩:=ih (e::d0) ax a2 nfr
          (λu hu=>hl u (by simp[hu]))
          (λu hu=>by rcases mC1 hu with rfl|hu;exact ⟨j.hfr u a1,f0⟩;exact e3 u hu)
          ca c3 bs (λ_ h _=>h)
         refine ⟨hp.trans (by simp only[CB];exact pMd),hd,hn,h1,h2,λu hu=>d2 u (cc u hu),λu hu=>cx u (cb u hu),
          λu hu v=>by rcases mC1 hu with rfl|hu;omega;exact d1 u hu v,
          λu hu v=>by rcases mC1 hu with rfl|hu;omega;exact cs u hu v⟩
       · simp only[dm]
         obtain ⟨hp,hd,hn,h1,h2,d2,cx,d1,cs⟩:=ih d0 ax a2 (e::nfr)
          (λu hu=>hl u (by simp[hu])) e3
          (λu hu=>by rcases mC1 hu with rfl|hu;exact a1;exact ca u hu)
          c3 bs (λ_ h _=>h)
         refine ⟨hp.trans (by simp only[CB];exact Perm.append_right d0 pMd),hd,hn,h1,h2,λu hu=>d2 u (cc u hu),λu hu=>cx u (cb u hu),
          λu hu v=>by
            rcases mC1 hu with rfl|hu;{exact d2 u (by dsimp only[ax,a0];rw[b2 u a1 v];exact List.mem_cons_self)}
            . exact d1 u hu v,
          λu hu v=>by
            rcases mC1 hu with rfl|hu;{exact cx u (by dsimp only[a2,b0];rw[b1 u a1 v];exact List.mem_cons_self)}
            . exact cs u hu v⟩
     · simp only[hx]
       obtain ⟨hp,hd,hn,h1,h2,d2,cx,d1,cs⟩:=ih d0 (e::f1) (e::f2) (e::nfr)
         (λu hu=>hl u (by simp[hu])) e3
         (λu hu=>by rcases mC1 hu with rfl|hu;exact a1;exact ca u hu)
         (λu hu=>by rcases mC1 hu with rfl|hu;exact a1;exact e2 u hu)
         (λu hu=>by rcases mC1 hu with rfl|hu;exact a1;exact e1 u hu)
         (λ_ h _=>h)
       refine ⟨hp.trans (by simp only[CB];exact Perm.append_right d0 pMd),hd,hn,h1,h2,λu hu=>d2 u (mC _ hu),λu hu=>cx u (mC _ hu),
         λu hu v=>by rcases mC1 hu with rfl|hu;exact d2 u (by simp);exact d1 u hu v,
         λu hu v=>by rcases mC1 hu with rfl|hu;exact cx u (by simp);exact cs u hu v⟩
 obtain ⟨hp,hd,hn,h1,h2,_,_,d1,cs⟩:=ey m c0 [] [] [] (λ_ h=>h) j.hc0 (by simp) (by simp) (by simp) (λ_ h _=>h);simp only[BR] at hp;refine ⟨hp,hd,hn,h1,h2,λx e0 ef=>?_,λx e0 ef=>?_,λx e0 ef=>?_⟩
 · obtain ⟨e,he,rfl⟩:=j.fe x e0;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{have hm:=hp.symm.subset (mL _ hf);rw[BJ] at hm;exact ⟨e,by rw[BJ];exact hm.symm,rfl⟩};{have hm:=hp.symm.subset (mR _ h0);rw[BJ] at hm;exact ⟨e,by rw[BJ];exact hm.symm,rfl⟩}
   . have:=(j.hc1 e h1').2;omega
   . have:=(j.hc2 e h2').2;omega
 · obtain ⟨e,he,rfl⟩:=j.fe x e0;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{exact ⟨e,mR _ (d1 e hf ef),rfl⟩}
   . have:=(j.hc0 e h0).2;omega
   {exact ⟨e,mL _ h1',rfl⟩}
   . have:=(j.hc2 e h2').2;omega
 · obtain ⟨e,he,rfl⟩:=j.fe x e0;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{exact ⟨e,mR _ (cs e hf ef),rfl⟩}
   . have:=(j.hc0 e h0).2;omega
   . have:=(j.hc1 e h1').2;omega
   {exact ⟨e,mL _ h2',rfl⟩}
lemma E4(n:ℕ)(f:ℕ->ℕ):ag n f=f n:=by cases n<;>rfl
lemma ee:GAllX=a6 ((1<<<24)-1) (List.replicate 24 0):=by decide
lemma Y6{fY:ℕ}(x:fY<2^GC){r e:ℕ}(z:r<24)(hc:e<GC) :
  (GAllX*fY).testBit (GS*r+e)=fY.testBit e:=by
 rw[ee];have h:=(c9 ((1<<<24)-1) fY (List.replicate 24 0) x).2 (GS*r+e);have m:0<GS:=(by norm_num [GS]);have c:e<GS:=lt_trans hc (by norm_num [GC,GS]);have t:(GS*r+e)/GS=r:=(by rw[mul_add_div m,nDL c,BA]);have q:(GS*r+e) %GS=e:=(by rw[BG,nML c]);rw[h,t,q,List.length_replicate];have v:((1<<<24)-1).testBit r=true:=(by have w:∀j:Fin 24,((1<<<24)-1).testBit j.val=true:=(by decide);exact w ⟨r,z⟩);rw[v];simp[z]
lemma b9.y_lt {tm fm:ℕ} {S:I ℕ} {q:ℕ->ℕ->ℕ->Prop} (fy:(a5 fm).length≤GC)
  {e:XS} (v:D6 tm fm S q e):e.y<2^GC:=by
 by_contra m;have h:e.y/2^GC≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG m⟩;obtain ⟨j,r⟩:∃j,(e.y/2^GC).testBit j=true:=(by by_contra c;push Not at c;exact h (tE λj=>by rw[AD];cases hb:(e.y/2^GC).testBit j;rfl;exact absurd hb (c j)));rw[Nat.testBit_div_two_pow,BF] at r;obtain ⟨t,_⟩:=v.hy (GC+j) r;omega
lemma A6{tm fm:ℕ}(fy:(a5 fm).length≤GC)(k:ℕ) : (fM tm fm).testBit k =
  (decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=by
 have c:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have e:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) c).2 k;rw[e,j7,j7] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp
lemma B6{tm fm u:ℕ}(fy:(a5 fm).length≤GC)(h:∀k,u.testBit k=true->(fM tm fm).testBit k=true) : u<2^(GS*(a5 tm).length)/\(∀r<(a5 tm).length,u.testBit (GS*r+GC)=false) /\
  (∀k,u.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length):=by
 have c:∀k,u.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length:=λk z=>(by have h1:=h k z;rw[A6 fy k,AE,CL,CL] at h1;exact h1);refine ⟨?_,?_,c⟩;{by_contra w;have v:u/2^(GS*(a5 tm).length)≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG w⟩;obtain ⟨j,x⟩:∃j,(u/2^(GS*(a5 tm).length)).testBit j=true:=(by by_contra e;push Not at e;exact v (tE λj=>by rw[AD];cases hb:(u/2^(GS*(a5 tm).length)).testBit j;rfl;exact absurd hb (e j)));rw[Nat.testBit_div_two_pow] at x;have h1:(GS*(a5 tm).length+j)/GS<(a5 tm).length:=(by rw[BF];exact (c _ x).1);have m:0<GS:=(by norm_num [GS]);have t:(GS*(a5 tm).length+j)/GS=(a5 tm).length+j/GS:=mul_add_div m _ _;rw[t] at h1;exact Nat.not_lt.2 (Nat.le_add_right _ _) h1};{intro r _;cases hb:u.testBit (GS*r+GC);{rfl};{exfalso;have h1:=(c _ hb).2;have q:(GS*r+GC) %GS=GC:=(by rw[BG,nML (by norm_num [GC,GS]:GC<GS)]);rw[q] at h1;omega}}
lemma S7(ett etc ef ex ey c:ℕ)(h:J XS) :
  ∀fB fX fY k,(c6 ett etc ef ex ey c h fB fX fY).testBit k=true->c.testBit k=true:=by
 induction h with
 | nil=>
  intro fB fX fY k e;unfold c6 at e;dsimp only at e;simp only[E4] at e;set m:=@rec (λ_=>ℕ) (lor fB (mul fX ef)) fB (beq fX 0);set q:=@rec (λ_=>ℕ) (lor m (mul GAllX fY)) m (beq fY 0);cases z:beq q 0<;>simp only[z] at e
  {rw[nx,nl,AC,AA] at e;cases r:c.testBit k;{rw[r] at e;simp at e};{rfl}};{exact e}
 | cons u t ih=>
  intro fB fX fY k e;change (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) 0 (c6 ett etc ef ex ey c t fB fX (lor fY u.y)) (beq (land u.y ey) 0)) (@rec (λ_=>ℕ) (c6 ett etc ef ex ey c t fB (lor fX u.xs) fY) (c6 ett etc ef ex ey c t (lor fB (mul u.xs u.y)) fX fY) (beq (land u.y ey) 0)) (beq (land u.x ex) 0)) (c6 ett etc ef ex ey c t fB fX fY) (beq u.w.tt ett)) (c6 ett etc ef ex ey c t fB fX fY) (beq (land u.y ef) 0)) (c6 ett etc ef ex ey c t fB fX fY) (beq (land u.x etc) 0)).testBit k=true at e;cases h1:beq (land u.x etc) 0<;>simp only[h1] at e
  · cases h2:beq (land u.y ef) 0<;>simp only[h2] at e
    · cases h3:beq u.w.tt ett<;>simp only[h3] at e
      · cases v:beq (land u.x ex) 0<;>simp only[v] at e
        · cases j:beq (land u.y ey) 0<;>simp only[j] at e
          {simp at e};{exact ih _ _ _ k e}
        · cases j:beq (land u.y ey) 0<;>simp only[j] at e
          {exact ih _ _ _ k e};{exact ih _ _ _ k e}
      {exact ih _ _ _ k e}
    {exact ih _ _ _ k e}
  {exact ih _ _ _ k e}
lemma P1{tm fm hi e0:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{cb:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(v:KS tm fm S hi f cb c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){e:XS}(he:D6 tm fm S cb e)(ea:c e.w.tt=e0){r z:ℕ}(hr:r<(a5 tm).length)(hc:z<(a5 fm).length)(bs:cb e.w.tt ((a5 tm)[r]'hr) ((a5 fm)[z]'hc)){q:ℕ}(c0:q.testBit (GS*r+z)=true)(c3:J XS)(ch:∀u∈c3,b9 tm fm S cb u/\c u.w.tt=e0) : ∀fB fX fXc fY,fB.testBit (GS*r+z)=false->fX=a6 fXc (a3 tm)->fXc.testBit r=false->fY<2^GC->fY.testBit z=false ->
    (c6 e.w.tt e.w.tc e.w.f e.x e.y q c3 fB fX fY).testBit (GS*r+z)=true:=by
 have d2:0<GS:=(by norm_num [GS]);have cm:z<GS:=lt_trans (lTL hc fy) (by norm_num [GC,GS]);have cd:(GS*r+z)/GS=r:=(by rw[mul_add_div d2,nDL cm,BA]);have cc:(GS*r+z) %GS=z:=(by rw[BG,nML cm]);have ca:e.w.f<2^GC:=(by rw[he.ws.hf,b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy))
 induction c3 with
 | nil=>
  intro fB fX fXc fY a0 a2 m j a1;unfold c6;dsimp only;simp only[E4]
  have bh:(@rec (λ_=>ℕ) (lor fB (mul fX e.w.f)) fB (beq fX 0)).testBit (GS*r+z)=false:=by
    cases h0:beq fX 0<;>simp only[h0]
    {rw[no,AB,a0,AK,a2];change (a6 fXc (a3 tm)*e.w.f).testBit (GS*r+z)=false;rw[(c9 fXc e.w.f (a3 tm) ca).2,cd,cc,m];simp};{exact a0}
  set k1:=@rec (λ_=>ℕ) (lor fB (mul fX e.w.f)) fB (beq fX 0)
  have d0:(@rec (λ_=>ℕ) (lor k1 (mul GAllX fY)) k1 (beq fY 0)).testBit (GS*r+z)=false:=by
    cases h0:beq fY 0<;>simp only[h0]
    {rw[no,AB,bh,AK];change (GAllX*fY).testBit (GS*r+z)=false;rw[Y6 j (lTL hr fx) (lTL hc fy),a1]};{exact bh}
  set k2:=@rec (λ_=>ℕ) (lor k1 (mul GAllX fY)) k1 (beq fY 0);cases h0:beq k2 0<;>simp only[h0]
  {rw[nx,nl,AC,AA,c0,d0];rfl};{exact c0}
 | cons u t ih=>
  intro fB fX fXc fY a0 a2 m j a1;obtain ⟨h,e4⟩:=ch u (by simp);have iht:=ih (λx hx=>ch x (by simp[hx]));change (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) 0 (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX (lor fY u.y)) (beq (land u.y e.y) 0)) (@rec (λ_=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB (lor fX u.xs) fY) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t (lor fB (mul u.xs u.y)) fX fY) (beq (land u.y e.y) 0)) (beq (land u.x e.x) 0)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq u.w.tt e.w.tt)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq (land u.y e.w.f) 0)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq (land u.x e.w.tc) 0)).testBit (GS*r+z)=true;cases h1:beq (land u.x e.w.tc) 0
  · simp only[h1];cases h2:beq (land u.y e.w.f) 0
    · simp only[h2];cases h3:beq u.w.tt e.w.tt
      · simp only[h3]
        have c4:u.w.tt≠e.w.tt:=λe3=>by rw[e3,AS] at h3;exact bN h3
        have b1:c u.w.tt=c e.w.tt:=e4.trans ea.symm;have b2:u.y<2^GC:=b9.y_lt fy h.1;cases h4:beq (land u.x e.x) 0;{simp only[h4];obtain ⟨r',d1,dm⟩:=j6 h4;obtain ⟨ec,c1,_,eu1⟩:=h.1.hx r' d1;obtain ⟨_,c2,_,ee1⟩:=he.hx r' dm;cases h5:beq (land u.y e.y) 0;{exfalso;obtain ⟨ci',ax,b0⟩:=j6 h5;obtain ⟨eb,r1,_,eu2⟩:=h.1.hy ci' ax;obtain ⟨_,r2,_,ee2⟩:=he.hy ci' b0;exact v.s1 u.w.tt h.1.mem e.w.tt he.mem c4 b1 _ _ (v.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (v.fk e.w.tt he.mem _ _ _ _ ee1 ee2)};{simp only[h5];have cs:u.y.testBit z=false:=(by cases hb:u.y.testBit z;{rfl};{exfalso;obtain ⟨_,r1,_,eu2⟩:=h.1.hy z hb;exact v.s1 u.w.tt h.1.mem e.w.tt he.mem c4 b1 _ _ (v.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (v.fk e.w.tt he.mem _ _ _ _ ee1 bs)});exact iht fB fX fXc (fY|||u.y) a0 a2 m (Nat.or_lt_two_pow j b2) (by rw[AB,a1,cs];rfl)}};{simp only[h4];cases h5:beq (land u.y e.y) 0;{simp only[h5];obtain ⟨ci',ax,b0⟩:=j6 h5;obtain ⟨eb,r1,_,eu2⟩:=h.1.hy ci' ax;obtain ⟨_,r2,_,ee2⟩:=he.hy ci' b0;have cx:u.x.testBit r=false:=(by cases hb:u.x.testBit r;{rfl};{exfalso;obtain ⟨_,c1,_,eu1⟩:=h.1.hx r hb;exact v.s1 u.w.tt h.1.mem e.w.tt he.mem c4 b1 _ _ (v.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (v.fk e.w.tt he.mem _ _ _ _ bs ee2)});exact iht fB (fX|||u.xs) (fXc|||u.x) fY a0 (by rw[a2,h.2,t4]) (by rw[AB,m,cx];rfl) j a1};{simp only[h5];have c5:(u.xs*u.y).testBit (GS*r+z)=false:=(by rw[h.2,(c9 u.x u.y (a3 tm) b2).2,cd,cc];cases e2:u.x.testBit r;{simp};{cases e1:u.y.testBit z;{simp};{exfalso;obtain ⟨_,c1,_,eu1⟩:=h.1.hx r e2;obtain ⟨_,r1,_,eu2⟩:=h.1.hy z e1;exact v.s1 u.w.tt h.1.mem e.w.tt he.mem c4 b1 _ _ (v.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) bs}});exact iht (fB|||(u.xs*u.y)) fX fXc fY (by rw[AB,a0,c5];rfl) a2 m j a1}}
      {exact iht fB fX fXc fY a0 a2 m j a1}
    {exact iht fB fX fXc fY a0 a2 m j a1}
  {exact iht fB fX fXc fY a0 a2 m j a1}
def k7(h c:J XS):J XS:=
 List.rec (motive:=λ_=>J XS->J XS) (λc=>c)
  (λu _ e c=>@rec (λ_=>J XS) (e (u::c)) (e c) (beq u.x 0)) h c
lemma P3(e:J XS):∀c k,az e c k=k (k7 e c):=by
 induction e with
 | nil=>intro c k;rfl
 | cons u t h=>intro c k;change @rec (λ_=>O) (az t (u::c) k) (az t c k) (beq u.x 0)=_;have h1:k7 (u::t) c=@rec (λ_=>J XS) (k7 t (u::c)) (k7 t c) (beq u.x 0):=rfl;rw[h1];cases beq u.x 0<;>exact h _ k
lemma n4(j:J XS):∀c u,u∈k7 j c->u∈j\/u∈c:=by
 induction j with
 | nil=>intro c u e;exact lR e
 | cons a t m=>
  intro c u e;change u∈@rec (λ_=>J XS) (k7 t (a::c)) (k7 t c) (beq a.x 0) at e;cases h:beq a.x 0<;>rw[h] at e
  {rcases m _ u e with q|ha;{exact lI (mC _ q)};{rcases mC1 ha with rfl|ha';exact lI (by simp);exact lR ha'}};{exact (m _ u e).imp (mC _) id}
lemma W3(ett etc ef c:ℕ)(e:J XS) :
  ∀fB,g4 ett etc ef c e fB=c6 ett etc ef 0 0 c e fB 0 0:=by
 induction e with
 | nil=>intro fB;simp[g4,c6,E4]
 | cons u t m=>
  intro fB
  change @rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (g4 ett etc ef c t (lor fB (mul u.xs u.y))) (g4 ett etc ef c t fB) (beq u.w.tt ett)) (g4 ett etc ef c t fB) (beq (land u.y ef) 0)) (g4 ett etc ef c t fB) (beq (land u.x etc) 0) =
   @rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) (@rec (λ_=>ℕ) 0 (c6 ett etc ef 0 0 c t fB 0 (lor 0 u.y)) (beq (land u.y 0) 0)) (@rec (λ_=>ℕ) (c6 ett etc ef 0 0 c t fB (lor 0 u.xs) 0) (c6 ett etc ef 0 0 c t (lor fB (mul u.xs u.y)) 0 0) (beq (land u.y 0) 0)) (beq (land u.x 0) 0)) (c6 ett etc ef 0 0 c t fB 0 0) (beq u.w.tt ett))
   (c6 ett etc ef 0 0 c t fB 0 0) (beq (land u.y ef) 0)) (c6 ett etc ef 0 0 c t fB 0 0) (beq (land u.x etc) 0)
  have j:beq (land u.x 0) 0=true:=(by rw[nl,Nat.and_zero];rfl);have h:beq (land u.y 0) 0=true:=(by rw[nl,Nat.and_zero];rfl);simp only[j,h];cases beq (land u.x etc) 0<;>cases beq (land u.y ef) 0<;>cases beq u.w.tt ett<;>exact m _
lemma v6(ett etc ef ex ey e:ℕ)(c:J XS) : @rec (λ_=>ℕ) (c6 ett etc ef ex ey e c 0 0 0) (g4 ett etc ef e c 0) (Bool.and (beq ex 0) (beq ey 0)) =
  c6 ett etc ef ex ey e c 0 0 0:=by
 cases j:beq ex 0<;>cases h:beq ey 0<;>simp only[j,h,AM,AP,CP]
 rw[qE j,qE h,W3]
lemma c7(c j:J XS) :
  ∀r k,(b5 c j r).testBit k=true->r.testBit k=true:=by
 induction j with
 | nil=>intro r k q;exact q
 | cons e t ih=>
  intro r k q;change (@rec (λ_=>ℕ) (ag (land r e.w.sp) λm=>@rec (λ_=>ℕ) (ag (@rec (λ_=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y m c 0 0 0) (g4 e.w.tt e.w.tc e.w.f m c 0) (Bool.and (beq e.x 0) (beq e.y 0))) λa0=>ag (xor r a0) λr'=>b5 c t r') (b5 c t r) (beq m 0)) 0 (beq r 0)).testBit k=true at q;cases a1:beq r 0<;>simp only[a1,E4,v6] at q
  · cases a2:beq (land r e.w.sp) 0<;>simp only[a2,E4] at q
    · have h1:=ih _ k q;rw[nx,AC] at h1;cases v:r.testBit k
      · have z:(c6 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0).testBit k=false:=by
         cases h':(c6 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0).testBit k;{rfl}
         · have:=S7 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0 k h'
           rw[nl,AA,v] at this;simp at this
        rw[v,z] at h1;exact bN h1
      {rfl}
    {exact ih r k q}
  {simp at q}
lemma d7{tm fm hi bs:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{a2:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(bh:KS tm fm S hi f a2 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){j:J XS}(b1:∀u∈j,b9 tm fm S a2 u/\c u.w.tt=bs)(v:J XS) : ∀r (rr:ℕ) (hr:rr<(a5 tm).length) (ci:ℕ) (hc:ci<(a5 fm).length),(b5 j v r).testBit (GS*rr+ci)=true ->
    ∀e∈v,D6 tm fm S a2 e->c e.w.tt=bs->¬a2 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=by
 induction v with
 | nil=>intro _ _ _ _ _ _ e he;simp at he
 | cons a t ih=>
  intro r rr hr ci hc h e he m ax a0;have q:r.testBit (GS*rr+ci)=true:=c7 j (a::t) r (GS*rr+ci) h
  have b0:beq r 0=false:=y3 λh0=>by rw[h0,AD] at q;exact bN q
  change (@rec (λ_=>ℕ) (ag (land r a.w.sp) λa1=>@rec (λ_=>ℕ) (ag (@rec (λ_=>ℕ) (c6 a.w.tt a.w.tc a.w.f a.x a.y a1 j 0 0 0) (g4 a.w.tt a.w.tc a.w.f a1 j 0) (Bool.and (beq a.x 0) (beq a.y 0))) λc0=>ag (xor r c0) λr'=>b5 j t r') (b5 j t r) (beq a1 0)) 0 (beq r 0)).testBit (GS*rr+ci)=true at h;simp only[b0,E4,v6] at h;rcases mC1 he with rfl|het
  · have c1:e.w.sp.testBit (GS*rr+ci)=true:=b6 fy m.ws hr hc (bh.fp e.w.tt m.mem _ _ a0);have z:(r&&&e.w.sp).testBit (GS*rr+ci)=true:=(by rw[AA,q,c1];rfl)
    have b2:beq (land r e.w.sp) 0=false:=y3 λh0=>by rw[<- nl,h0,AD] at z;exact bN z
    rw[b2] at h;dsimp only at h;have c2:=P1 bh fx fy m ax hr hc a0 z j b1 0 0 0 0 (by simp) (p4 _).symm (by simp) (by positivity) (by simp);have h1:=c7 j t _ (GS*rr+ci) h;simp only[nx,nl,AC,q,c2] at h1;exact bN h1
  · cases c3:beq (land r a.w.sp) 0<;>simp only[c3,E4] at h
    {exact ih _ rr hr ci hc h e het m ax a0};{exact ih r rr hr ci hc h e het m ax a0}
lemma E7(h:J XS):∀r,s8 h r=b5 [] h r:=by
 induction h with
 | nil=>intro r;rfl
 | cons e t ih=>
  intro r
  change @rec (λ_=>ℕ) (ag (xor r (land r e.w.sp)) λq=>s8 t q) 0 (beq r 0) =
   @rec (λ_=>ℕ) (ag (land r e.w.sp) λj=>@rec (λ_=>ℕ) (ag (@rec (λ_=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y j [] 0 0 0) (g4 e.w.tt e.w.tc e.w.f j [] 0) (Bool.and (beq e.x 0) (beq e.y 0))) λv=>ag (xor r v) λq=>b5 [] t q) (b5 [] t r) (beq j 0)) 0 (beq r 0)
  simp only[E4,v6]
  have m:∀c,c6 e.w.tt e.w.tc e.w.f e.x e.y c [] 0 0 0=c:=λc=>by simp[c6,E4]
  cases hr:beq r 0<;>simp only[hr,m]
  cases z:beq (land r e.w.sp) 0<;>simp only[z]
  {exact ih _};{have h0:=qE z;rw[h0,nx,Nat.xor_zero];exact ih r}
lemma V4(e c:J XS)(r:ℕ)(k:ℕ->O) :
  D7 e c r k=k (b5 (k7 e []) c r):=by
 unfold D7;rw[P3];cases h:k7 e []<;>simp only[b8,E7]
lemma r4(c poss1 poss2:J XS)(r:ℕ)(k:ℕ->O) :
  j0 c poss1 poss2 r k=k (b5 (k7 c []) poss2 (b5 (k7 c []) poss1 r)):=by
 unfold j0;rw[P3];cases h:k7 c []<;>simp only[b8,E7]
lemma K9(h:ℕ)(m:J XS)(k:ℕ->ℕ->J (XS×ℕ)->O) :
  ∀q z j,p5 h m k q z j=g5 [] h m k q z j:=by
 induction m with
 | nil=>intro q z j;rfl
 | cons e t ih=>
  intro q z j
  change (st (land h e.w.sp) λc=>@rec (λ_=>O) (st (lor z (land q c)) λa0=>st (lor q c) λa1=>p5 h t k a1 a0 ((e,c)::j)) (p5 h t k q z ((e,0)::j)) (beq c 0)) =
   (st (land h e.w.sp) λc=>@rec (λ_=>O) (st (@rec (λ_=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y c [] 0 0 0) (g4 e.w.tt e.w.tc e.w.f c [] 0) (Bool.and (beq e.x 0) (beq e.y 0))) λr=>@rec (λ_=>O) (st (lor z (land q r)) λa0=>st (lor q r) λa1=>g5 [] h t k a1 a0 ((e,r)::j)) (g5 [] h t k q z ((e,0)::j)) (beq r 0)) (g5 [] h t k q z ((e,0)::j)) (beq c 0))
  simp only[b8,v6];have v:c6 e.w.tt e.w.tc e.w.f e.x e.y (land h e.w.sp) [] 0 0 0=land h e.w.sp:=(by simp[c6,E4]);rw[v];cases hc:beq (land h e.w.sp) 0<;>simp only[hc]<;>exact ih _ _ _
lemma x1{tm fm hi e0:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{c5:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ew:KS tm fm S hi f c5 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){q:J XS}(ea:∀u∈q,b9 tm fm S c5 u/\c u.w.tt=e0)(v:ℕ)(ca:J XS) : ∀c1 c2 (a0:J (XS×ℕ)) (k:ℕ->ℕ->J (XS×ℕ)->O),(∀b,c1.testBit b=true->v.testBit b=true)->(∀b,c2.testBit b=true->c1.testBit b=true)->∃b2 b1 m,g5 q v ca k c1 c2 a0=k b2 b1 (m++a0)/\m.map fst=ca.reverse/\(∀p∈m,∀b,p.2.testBit b=true->v.testBit b=true)/\(∀p∈m,∀rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),v.testBit (GS*rr+ci)=true->D6 tm fm S c5 p.1->c p.1.w.tt=e0->c5 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->p.2.testBit (GS*rr+ci)=true)/\(∀b,b2.testBit b=(c1.testBit b||decide (∃p∈m,p.2.testBit b=true)))/\(∀b,b1.testBit b=true↔c2.testBit b=true\/(c1.testBit b=true/\∃p∈m,p.2.testBit b=true) \/
        ∃(i j:ℕ) (hi:i<m.length) (hj:j<m.length),i≠j/\(m[i]'hi).2.testBit b=true/\(m[j]'hj).2.testBit b=true):=by
 induction ca with
 | nil=>intro c1 c2 a0 k _ _;refine ⟨c1,c2,[],rfl,rfl,by simp,by simp,λb=>by simp,λb=>by simp⟩
 | cons e t ih=>
  intro c1 c2 a0 k f2 f1
  change ∃b2 b1 m,
    (st (land v e.w.sp) λz=>@rec (λ_=>O) (st (@rec (λ_=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y z q 0 0 0) (g4 e.w.tt e.w.tc e.w.f z q 0) (Bool.and (beq e.x 0) (beq e.y 0))) λokf=>@rec (λ_=>O) (st (lor c2 (land c1 okf)) λb1=>st (lor c1 okf) λb2=>g5 q v t k b2 b1 ((e,okf)::a0)) (g5 q v t k c1 c2 ((e,0)::a0)) (beq okf 0)) (g5 q v t k c1 c2 ((e,0)::a0)) (beq z 0))=k b2 b1 (m++a0)/\_
  simp only[b8,v6];set z:=v&&&e.w.sp;set okf:=if beq z 0 then 0 else c6 e.w.tt e.w.tc e.w.f e.x e.y z q 0 0 0
  have a1:∀b,okf.testBit b=true->v.testBit b=true:=λb hb=>by
    dsimp only[okf] at hb;split_ifs at hb with h0;{simp at hb}
    · have:=S7 e.w.tt e.w.tc e.w.f e.x e.y z q 0 0 0 b hb
      rw[AA,AE] at this;exact this.1
  have c4:∀rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),v.testBit (GS*rr+ci)=true->D6 tm fm S c5 e->c e.w.tt=e0 ->
      c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->okf.testBit (GS*rr+ci)=true:=λrr hr ci hc c0 bh f0 a2=>by
    have ex:=b6 fy bh.ws hr hc (ew.fp e.w.tt bh.mem _ _ a2);have bs:z.testBit (GS*rr+ci)=true:=(by rw[AA,c0,ex];rfl)
    have ef:beq z 0=false:=y3 λh0=>by rw[h0,AD] at bs;exact bN bs
    dsimp only[okf];rw[ef];simp only[AJ,↓reduceIte];exact P1 ew fx fy bh f0 hr hc a2 bs q ea 0 0 0 0 (by simp) (p4 _).symm (by simp) (by positivity) (by simp)
  have c3 : @rec (λ_=>O) (@rec (λ_=>O) (g5 q v t k (c1.lor (c6 e.w.tt e.w.tc e.w.f e.x e.y (v&&&e.w.sp) q 0 0 0)) (c2.lor (c1&&&c6 e.w.tt e.w.tc e.w.f e.x e.y (v&&&e.w.sp) q 0 0 0)) ((e,c6 e.w.tt e.w.tc e.w.f e.x e.y (v&&&e.w.sp) q 0 0 0)::a0)) (g5 q v t k c1 c2 ((e,0)::a0)) ((c6 e.w.tt e.w.tc e.w.f e.x e.y (v&&&e.w.sp) q 0 0 0).beq 0)) (g5 q v t k c1 c2 ((e,0)::a0)) ((v&&&e.w.sp).beq 0) =
      g5 q v t k (c1|||okf) (c2|||(c1&&&okf)) ((e,okf)::a0):=by
    cases d1:beq (v&&&e.w.sp) 0<;>simp only[d1]
    · dsimp only[okf,z];rw[d1];simp only[AJ,↓reduceIte];cases e3:beq (c6 e.w.tt e.w.tc e.w.f e.x e.y (v&&&e.w.sp) q 0 0 0) 0<;>simp only[e3]
      {rfl};{have ey:=qE e3;rw[ey];simp}
    {dsimp only[okf,z];rw[d1];simp}
  simp only[nl];rw[c3];have es:∀b,(c1|||okf).testBit b=true->v.testBit b=true:=λb hb=>(by rw[AB,AF] at hb;exact hb.elim (f2 b) (a1 b));have eq:∀b,(c2|||(c1&&&okf)).testBit b=true->(c1|||okf).testBit b=true:=λb hb=>(by simp only[AB,AA,AF,AE] at hb ⊢;rcases hb with h|⟨h,_⟩;exact lI (f1 b h);exact lI h);obtain ⟨b2,b1,r,d0,e4,e1,ec,dm,d2⟩:=ih (c1|||okf) (c2|||(c1&&&okf)) ((e,okf)::a0) k es eq;refine ⟨b2,b1,r++[(e,okf)],?_,?_,?_,?_,?_,?_⟩;{simpa only[BS,BX] using d0};{simp[e4]};{intro p hp b hb;rw[BJ,BW] at hp;rcases hp with hp|rfl;exact e1 p hp b hb;exact a1 b hb};{intro p hp rr hr ci hc c0 cc eb a2;rw[BJ,BW] at hp;rcases hp with hp|rfl;exact ec p hp rr hr ci hc c0 cc eb a2;exact c4 rr hr ci hc c0 cc eb a2};{intro b;rw[dm b,AB];cases c1.testBit b<;>cases e2:okf.testBit b<;>simp[e2]}
  · intro b;rw[d2 b];simp only[AB,AA,AF,AE];constructor;{rintro ((h2|⟨h1,hok⟩)|⟨h1|hok,p,hp,cb⟩|⟨i,j,cd,cm,cs,b0,ax⟩);{exact lI h2};{exact lR (lI ⟨h1,(e,okf),by simp,hok⟩)};{exact lR (lI ⟨h1,p,by simp[hp],cb⟩)};{obtain ⟨i,cd,rfl⟩:=getElem_of_mem hp;refine lR (lR ⟨i,r.length,by simp;omega,by simp,by omega,?_,?_⟩);{simp[List.getElem_append_left cd,cb]};{simp[hok]}};{refine lR (lR ⟨i,j,by simp;omega,by simp;omega,cs,?_,?_⟩);{simp only[List.getElem_append_left cd];exact b0};{simp only[List.getElem_append_left cm];exact ax}}}
    · rintro (h2|⟨h1,p,hp,cb⟩|⟨i,j,cd,cm,cs,b0,ax⟩);{exact lI (lI h2)};{rw[BJ,BW] at hp;rcases hp with hp|rfl;{exact lR (lI ⟨lI h1,p,hp,cb⟩)};{exact lI (lR ⟨h1,cb⟩)}}
      · simp only[List.length_append,List.length_singleton] at cd cm;by_cases hil:i<r.length
        · by_cases hjl:j<r.length;{refine lR (lR ⟨i,j,hil,hjl,cs,?_,?_⟩);{simp only[List.getElem_append_left hil] at b0;exact b0};{simp only[List.getElem_append_left hjl] at ax;exact ax}}
          · have ch:j=r.length:=by omega
            subst ch;simp only[List.getElem_append_left hil,List.getElem_append_right (le_refl _),Nat.sub_self,CX] at b0 ax;exact lR (lI ⟨lR ax,r[i]'hil,gM hil,b0⟩)
        · have cx:i=r.length:=by omega
          subst cx;have hjl:j<r.length:=(by omega);simp only[List.getElem_append_left hjl,List.getElem_append_right (le_refl _),Nat.sub_self,CX] at b0 ax;exact lR (lI ⟨lR b0,r[j]'hjl,gM hjl,ax⟩)
lemma bn(c:J XS)(j:ℕ)(e:J XS)(k:ℕ->ℕ->J (XS×ℕ)->O)(r q:ℕ)(m:J (XS×ℕ)) :
  dx c j e k r q m=g5 (k7 c []) j e k r q m:=by
 unfold dx;rw[P3];cases h:k7 c []<;>simp only[K9]
lemma dj{tm fm hi z:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{v:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ax:KS tm fm S hi f v c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){m:J XS}(a0:∀u∈m,b9 tm fm S v u/\c u.w.tt=z)(q:ℕ)(r:J XS) : ∀c1 c2 (x:J (XS×ℕ)) (k:ℕ->ℕ->J (XS×ℕ)->O),(∀b,c1.testBit b=true->q.testBit b=true)->(∀b,c2.testBit b=true->c1.testBit b=true)->∃c1' c2' e,dx m q r k c1 c2 x=k c1' c2' (e++x)/\e.map fst=r.reverse/\(∀p∈e,∀b,p.2.testBit b=true->q.testBit b=true)/\(∀p∈e,∀rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),q.testBit (GS*rr+ci)=true->D6 tm fm S v p.1->c p.1.w.tt=z->v p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->p.2.testBit (GS*rr+ci)=true)/\(∀b,c1'.testBit b=(c1.testBit b||decide (∃p∈e,p.2.testBit b=true)))/\(∀b,c2'.testBit b=true↔c2.testBit b=true\/(c1.testBit b=true/\∃p∈e,p.2.testBit b=true) \/
  ∃(i j:ℕ) (hi:i<e.length) (hj:j<e.length),i≠j/\(e[i]'hi).2.testBit b=true/\(e[j]'hj).2.testBit b=true):=by
 intro c1 c2 x k a2 a1;have t:∀u∈k7 m [],b9 tm fm S v u/\c u.w.tt=z:=λu hu=>a0 u ((n4 m [] u hu).elim id (λh=>by simp at h));simpa only[bn] using x1 ax fx fy t q r c1 c2 x k a2 a1
lemma x0{c:J (XS×ℕ)}{c1 x:ℕ}(a2:∀b,c1.testBit b=decide (∃p∈c,p.2.testBit b=true))(a1:∀b,x.testBit b=true↔∃(i j:ℕ) (hi:i<c.length) (hj:j<c.length),i≠j/\(c[i]'hi).2.testBit b=true/\(c[j]'hj).2.testBit b=true)(ax:((c.map fst).map (λe=>e.w.tt)).Nodup){b:ℕ}(z:(c1^^^x).testBit b=true){p q:XS×ℕ}(hp:p∈c)(hq:q∈c)(m:p.2.testBit b=true)(a0:q.2.testBit b=true) :
   p.1.w.tt=q.1.w.tt:=by
 have v:c1.testBit b=true:=(by rw[a2 b];exact dT ⟨p,hp,m⟩);have t:x.testBit b=false:=(by rw[AC,v] at z;cases h:x.testBit b<;>simp_all)
 obtain ⟨i,hi,rfl⟩:=getElem_of_mem hp;obtain ⟨j,hj,rfl⟩:=getElem_of_mem hq;by_cases r:i=j;{subst r;rfl}
 · exfalso
   have:=(a1 b).2 ⟨i,j,hi,hj,r,m,a0⟩
   rw[t] at this;exact bN this
lemma b9.growMask{tm fm:ℕ}{S:I ℕ}{bh:ℕ->ℕ->ℕ->Prop}(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){e:XS}(he:b9 tm fm S bh e){u:ℕ}(a2:∀k,u.testBit k=true->(fM tm fm).testBit k=true)(t:∀r (hr:r<(a5 tm).length) q (hc:q<(a5 fm).length),u.testBit (GS*r+q)=true->bh e.w.tt ((a5 tm)[r]'hr) ((a5 fm)[q]'hc)) :
   b9 tm fm S bh ⟨e.w,e.x|||(a9 u %GAllY),e.y|||e5 u,e.xs|||a9 u⟩:=by
 obtain ⟨a0,bs,v⟩:=B6 fy a2;have m:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have b0:=F9 (u:=u) (bits:=a3 tm) (by rw[m];exact fx) (by rw[m];exact a0) (by rw[m];exact bs);refine ⟨⟨he.1.mem,he.1.ws,λr c0=>?_,λq c1=>?_⟩,?_⟩
 · rw[AB,AF] at c0;rcases c0 with h1|h2;{exact he.1.hx r h1}
   · have c:r<(a5 tm).length:=by
      by_contra b1
      have ax:a9 u %GAllY<2^(a5 tm).length:=by
       have:=m5 (a9 u %GAllY) (a3 tm) (by rw[m];exact fx)
       rw[<- b0.1,m] at this;rw[this];exact mod_lt _ (two_pow_pos _)
      have h0:=nLT (lTL ax (nPL (by omega) (nNG b1)));rw[h2] at h0;exact bN h0
     have h3:=b0.2 r (by rw[m];exact c);rw[h2] at h3;obtain ⟨q,h,z⟩:=of_decide_eq_true h3.symm;have j:q<(a5 fm).length:=(by have hb:=(v (GS*r+q) z).2;have a1:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans h (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨c,q,j,t r c q j z⟩
 · rw[AB,AF] at c1;rcases c1 with h1|h2;{exact he.1.hy q h1}
   · have h:q<GC:=by
      by_contra b1;have b2:e5 u<2^GC:=(by unfold e5;simp only[y5,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));have h0:=nLT (lTL b2 (nPL (by omega) (nNG b1)));rw[h2] at h0;exact bN h0
     rw[L6 fx a0 h] at h2;obtain ⟨r,c,z⟩:=of_decide_eq_true h2;have j:q<(a5 fm).length:=(by have hb:=(v (GS*r+q) z).2;have a1:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans h (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨j,r,c,t r c q j z⟩
 {rw[t4,<- he.2,<- b0.1]}
lemma d4.or_mask{tm fm hi:ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){c0 bs Yh u:ℕ}(h:d4 tm fm hi Pi c0 bs Yh)(a1:∀k,u.testBit k=true->(fM tm fm).testBit k=true)(w:∀r (hr:r<(a5 tm).length) q (hc:q<(a5 fm).length),u.testBit (GS*r+q)=true->Pi hi ((a5 tm)[r]'hr) ((a5 fm)[q]'hc)) :
   d4 tm fm hi Pi (c0|||(a9 u %GAllY)) (bs|||a9 u) (Yh|||e5 u):=by
 obtain ⟨x,b1,t⟩:=B6 fy a1;have j:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have ax:=F9 (u:=u) (bits:=a3 tm) (by rw[j];exact fx) (by rw[j];exact x) (by rw[j];exact b1);have a0:e5 u<2^GC:=(by unfold e5;simp only[y5,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));refine ⟨by rw[t4,<- h.hxs,<- ax.1],Nat.or_lt_two_pow h.hy_lt a0,λr b2=>?_,λq bh=>?_⟩
 · rw[AB,AF] at b2;rcases b2 with h1|h2;{exact h.hx r h1}
   · have c:r<(a5 tm).length:=by
      by_contra b0
      have a2:a9 u %GAllY<2^(a5 tm).length:=by
       have:=m5 (a9 u %GAllY) (a3 tm) (by rw[j];exact fx)
       rw[<- ax.1,j] at this;rw[this];exact mod_lt _ (two_pow_pos _)
      have h0:=nLT (lTL a2 (nPL (by omega) (nNG b0)));rw[h2] at h0;exact bN h0
     have h3:=ax.2 r (by rw[j];exact c);rw[h2] at h3;obtain ⟨q,e,v⟩:=of_decide_eq_true h3.symm;have m:q<(a5 fm).length:=(by have hb:=(t (GS*r+q) v).2;have z:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans e (by norm_num [GC,GS]:GC<GS))]);rwa[z] at hb);exact ⟨c,(a5 fm)[q],w r c q m v⟩
 · rw[AB,AF] at bh;rcases bh with h1|h2;{exact h.hy q h1}
   · have e:q<GC:=by
      by_contra b0;have h0:=nLT (lTL a0 (nPL (by omega) (nNG b0)));rw[h2] at h0;exact bN h0
     rw[L6 fx x e] at h2;obtain ⟨r,c,v⟩:=of_decide_eq_true h2;have m:q<(a5 fm).length:=(by have hb:=(t (GS*r+q) v).2;have z:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans e (by norm_num [GC,GS]:GC<GS))]);rwa[z] at hb);exact ⟨m,(a5 tm)[r],w r c q m v⟩
lemma R8 {tm fm:ℕ} {S:I ℕ} {m:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {a0:ℕ} (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {uq:ℕ} (r:∀ k,uq.testBit k=true->(fM tm fm).testBit k=true) (es:J (XS×ℕ)) (b1:∀ p∈es,b9 tm fm S m p.1/\c p.1.w.tt=a0 /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&uq).testBit (GS*rr+ci)=true->m p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) : ∀ (k:J XS->O->O) (h:J XS) (ch:O), (∀ e∈h,b9 tm fm S m e/\c e.w.tt=a0) -> ∃ res ch',F6 uq es k h ch=k res ch' /\ res.map (fun e=>e.w.tt)=(es.map (fun p=>p.1.w.tt)).reverse++h.map (fun e=>e.w.tt) /\
      ∀e∈res,b9 tm fm S m e/\c e.w.tt=a0:=by
 induction es with
 | nil=>intro k h ch z;exact ⟨h,ch,rfl,by simp,z⟩
 | cons p t ih=>
  intro k h ch z;obtain ⟨ax,a1,a2⟩:=b1 p (by simp);change ∃res ch',(st (land p.2 uq) λu=>@rec (λ_=>O) (st (a9 u) λrm=>st (lor p.1.x (Nat.mod rm GAllY)) λnx=>st (lor p.1.y (e5 u)) λny=>@rec (λ_=>O) (st (lor p.1.xs rm) λnxs=>F6 uq t k (⟨p.1.w,nx,ny,nxs⟩::h) true) (@rec (λ_=>O) (st (lor p.1.xs rm) λnxs=>F6 uq t k (⟨p.1.w,nx,ny,nxs⟩::h) true) (F6 uq t k (p.1::h) ch) (beq ny p.1.y)) (beq nx p.1.x)) (F6 uq t k (p.1::h) ch) (beq u 0))=k res ch'/\_;simp only[b8];have v:b9 tm fm S m ⟨p.1.w,p.1.x|||(a9 (p.2&&&uq) %GAllY),p.1.y|||e5 (p.2&&&uq),p.1.xs|||a9 (p.2&&&uq)⟩:=ax.growMask fx fy (λb hb=>r b (by rw[AA,AE] at hb;exact hb.2)) a2
  have j:∀ (e':XS) (b0:O),e'.w.tt=p.1.w.tt->b9 tm fm S m e'->c e'.w.tt=a0 -> ∃ res ch',F6 uq t k (e' :: h) b0=k res ch' /\ res.map (fun e=>e.w.tt)=((p :: t).map (fun q=>q.1.w.tt)).reverse++h.map (fun e=>e.w.tt) /\
       ∀e∈res,b9 tm fm S m e/\c e.w.tt=a0:=λe' b0 bh c1 b2=>by
    obtain ⟨res,ch',h1,h2,h3⟩:=ih (λq hq=>b1 q (by simp[hq])) k (e'::h) b0 (λe he=>by rcases mC1 he with rfl|he;exact ⟨c1,b2⟩;exact z e he);refine ⟨res,ch',h1,?_,h3⟩;simp[h2,bh]
  cases hu:beq (land p.2 uq) 0<;>simp only[hu]
  · cases c0:beq (lor p.1.x (Nat.mod (a9 (land p.2 uq)) GAllY)) p.1.x<;>simp only[c0,b8]
    {exact j _ true rfl v a1}
    · cases bs:beq (lor p.1.y (e5 (land p.2 uq))) p.1.y<;>simp only[bs,b8]
      {exact j _ true rfl v a1};{exact j p.1 ch rfl ax a1}
  {exact j p.1 ch rfl ax a1}
lemma J1{tm fm hi:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{b2:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(cb:KS tm fm S hi f b2 c Pi)(hj:s7 tm fm S P false hi f b2 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){m:ℕ}(fc:∀x∈P,∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),x6 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->m.testBit (GS*r+ci)=true) :
  let v:=fM tm fm
  ∀ e4 (j:J XS),
    (j.map (λe=>e.w.tt)).Nodup ->
    (∀e∈j,b9 tm fm S b2 e/\c e.w.tt=0) ->
    (∀x∈S,x∉P->∃e∈j,e.w.tt=x) ->
    z9 v m e4 j=true->False:=by
 intro v e4
 have a1:∀ (j:J XS),(∀ e∈j,b9 tm fm S b2 e/\c e.w.tt=0) -> (∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) -> ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (v^^^(v&&&m)).testBit (GS*rr+ci)=true ->
      ∃e∈j,b2 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=by
  intro j _ ax rr hr ci hc f0;have h6:TF tm fm ((a5 tm)[rr]) ((a5 fm)[ci]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨gc,d0⟩:=cb.own _ _ h6;have eb:f ((a5 tm)[rr]) ((a5 fm)[ci])∉P:=λha=>(by have hd:=fc _ ha rr hr ci hc (cb.fp _ gc _ _ d0);rw[AC,AA,hd,CP,Bool.xor_self] at f0;exact bN f0);obtain ⟨e,he,h5⟩:=ax _ gc eb;exact ⟨e,he,h5▸d0⟩
 have a0:∀b,(v^^^(v&&&m)).testBit b=true->v.testBit b=true:=λb hb=>by
  rw[AC,AA] at hb
  cases hf:v.testBit b with
  | false=>rw[hf] at hb;simp at hb
  | true=>rfl
 induction e4 with
 | zero=>
  intro j _ t ax h
  change @rec (λ_=>O)
    (st (xor v (land v m)) λz=>@rec (λ_=>O) (D7 j j z λu=>Bool.not (beq u 0)) false (beq z 0))
    true (B2 j [])=true at h
  rw[r8 cb (λu hu=>⟨(t u hu).1.1,(t u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8,nx,nl] at h;set z:=v^^^(v&&&m);cases bh:beq z 0<;>simp only[bh] at h
  · rw[V4] at h;set d:=k7 j [];have ew:∀ u∈d,b9 tm fm S b2 u/\c u.w.tt=0:=fun u hu=>t u ((n4 j [] u hu).elim id (fun h=>by simp at h));have ft:beq (b5 d j z) 0=false:=(by cases hb:beq (b5 d j z) 0<;>simp_all)
    have d1:∃k,(b5 d j z).testBit k=true:=by
      by_contra f1;push Not at f1
      have h0:b5 d j z=0:=tE λk=>by rw[AD];cases hb:(b5 d j z).testBit k;rfl;exact absurd hb (f1 k)
      rw[h0] at ft;exact bN ft
    obtain ⟨k,hk⟩:=d1;have cs:=a0 k (c7 d j z k hk);rw[A6 fy k,AE,CL,CL] at cs;have cx:GS*(k/GS)+k %GS=k:=nDM k GS;obtain ⟨e,he,dm⟩:=a1 j t ax (k/GS) cs.1 (k %GS) cs.2 (by rw[cx];exact c7 d j z k hk);exact d7 cb fx fy ew j z (k/GS) cs.1 (k %GS) cs.2 (by rwa[cx]) e he (t e he).1.1 (t e he).2 dm
  {exact bN h}
 | succ n ih=>
  intro j g0 t ax h
  change @rec (λ_=>O)
    (st (xor v (land v m)) λz=>@rec (λ_=>O) (dx j z j (λc1 c2 es=>@rec (λ_=>O) true (st (xor c1 c2) λuq=>@rec (λ_=>O) (F6 uq es (λndef ch=>@rec (λ_=>O) false (z9 v m n ndef) ch) [] false) false (beq uq 0)) (beq c1 z)) 0 0 []) false (beq z 0))
    true (B2 j [])=true at h
  rw[r8 cb (λu hu=>⟨(t u hu).1.1,(t u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8,nx,nl] at h;set z:=v^^^(v&&&m);cases bh:beq z 0<;>simp only[bh] at h
  · obtain ⟨c1,c2,es,e2,b0,ey,e1,b1,bs⟩:=
      dj cb fx fy t z j 0 0 [] _ (λ_ hb=>by simp at hb) (λ_ hb=>by simp at hb)
    simp only[BR,AD,AK,AP,AJ,false_and,CM] at e2 b1 bs;rw[e2] at h
    have a2:c1=z:=by
      apply tE;intro b;rw[b1 b];cases fr:z.testBit b
      · simp only[decide_eq_false_iff_not];rintro ⟨p,hp,h8⟩
        have:=ey p hp b h8;rw[fr] at this;exact bN this
      {have e3:=a0 b fr;rw[A6 fy b,AE,CL,CL] at e3;have hb_eq:GS*(b/GS)+b %GS=b:=nDM b GS;obtain ⟨e,he,dm⟩:=a1 j t ax (b/GS) e3.1 (b %GS) e3.2 (by rwa[hb_eq]);have ef:e∈es.map fst:=(by rw[b0,BQ];exact he);obtain ⟨p,hp,rfl⟩:=mP1 ef;have cd:=e1 p hp (b/GS) e3.1 (b %GS) e3.2 (by rwa[hb_eq]) (t p.1 he).1.1 (t p.1 he).2 dm;rw[hb_eq] at cd;have d1:∃x∈es,x.2.testBit b=true:=⟨p,hp,cd⟩;exact dT d1}
    rw[a2,AS] at h;dsimp only at h;rw[b8,nx] at h;cases ff:beq (z^^^c2) 0<;>simp only[ff] at h
    · have ea:((es.map fst).map (fun e=>e.w.tt)).Nodup:=by
        rw[b0,BP,BV];exact g0
      have cc:∀b,(z^^^c2).testBit b=true->v.testBit b=true:=λb hb=>by
        have gk:c1.testBit b=true:=by
         cases h1:c1.testBit b
         · exfalso
           have h2:c2.testBit b=false:=by
            cases hh:c2.testBit b;rfl;obtain ⟨i,_,hi,_,_,hg,_⟩:=(bs b).1 hh
            have:=b1 b;rw[h1] at this
            have d1:∃p∈es,p.2.testBit b=true:=⟨es[i]'hi,gM hi,hg⟩;exact absurd (dT d1) (by rw[<- this];decide)
           rw[<- a2,AC,h1,h2] at hb;exact bN hb
         {rfl}
        exact a0 b (a2▸gk)
      have ec:∀ p∈es,b9 tm fm S b2 p.1/\c p.1.w.tt=0 /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),
           (p.2&&&(z^^^c2)).testBit (GS*rr+ci)=true->b2 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=λp hp=>by
        have cm:p.1∈j:=by
         have:p.1∈es.map fst:=mM hp
         rwa[b0,BQ] at this
        refine ⟨(t p.1 cm).1,(t p.1 cm).2,λrr hr ci hc c5=>?_⟩;rw[AA,AE] at c5;have c0:=ey p hp _ c5.1;obtain ⟨e0,fa,d2⟩:=a1 j t ax rr hr ci hc c0;have eq:e0∈es.map fst:=(by rw[b0,BQ];exact fa);obtain ⟨q,hq,c3⟩:=mP1 eq;have h7:=e1 q hq rr hr ci hc c0 (c3▸(t e0 fa).1.1) (c3▸(t e0 fa).2) (c3▸d2);have f2:=x0 b1 bs ea (a2.symm▸c5.2) hp hq c5.1 h7;rw[f2,c3];exact d2
      obtain ⟨ndef,ch',fn,c4,ca⟩:=R8 fx fy cc es ec _ [] false (by simp);rw[fn] at h;cases ch';{dsimp only at h;exact bN h}
      · dsimp only at h;have f3:(ndef.map (fun e=>e.w.tt)).Nodup:=(by rw[c4,BN,BR,BV];have h1:es.map (fun p=>p.1.w.tt)=(es.map fst).map (fun e=>e.w.tt):=(by rw[BZ];rfl);rw[h1,b0,BP,BV];exact g0)
        have ex:∀x∈S,x∉P->∃e∈ndef,e.w.tt=x:=λx gs h4=>by
         obtain ⟨e,he,rfl⟩:=ax x gs h4
         have:e.w.tt∈ndef.map (λu=>u.w.tt):=(by rw[c4,BN,BR,BQ];have h1:es.map (λp=>p.1.w.tt)=(es.map fst).map (λe=>e.w.tt):=(by rw[BZ];rfl);rw[h1,b0,BP,BQ];exact mM he)
         exact mP1 this
        exact ih ndef f3 ca ex h
    {exact bN h}
  {exact bN h}
lemma ae {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a2:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (d1:KS tm fm S hi f a2 c Pi) (e2:1≤hi) (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {uq:ℕ} (bs:∀ k,uq.testBit k=true->(fM tm fm).testBit k=true) (es:J (XS×ℕ)) (cd:∀ p∈es,b9 tm fm S a2 p.1/\c p.1.w.tt=hi /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&uq).testBit (GS*rr+ci)=true->a2 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) : ∀ (k:J XS->ℕ->ℕ->O->O) (j:J XS) (b0 v Yh:ℕ) (ch:O), (∀ e∈j,b9 tm fm S a2 e/\c e.w.tt=hi) -> d4 tm fm hi Pi b0 v Yh -> ∃ res z h m ch',M8 uq es k j v Yh ch=k res h m ch' /\ res.map (fun e=>e.w.tt)=(es.map (fun p=>p.1.w.tt)).reverse++j.map (fun e=>e.w.tt) /\ (∀ e∈res,b9 tm fm S a2 e/\c e.w.tt=hi) /\ (∀ e∈res,∃ e0,(e0∈es.map fst\/e0∈j)/\e.w.sp=e0.w.sp) /\
      d4 tm fm hi Pi z h m:=by
 induction es with
 | nil=>intro k j b0 v Yh ch c2 f9;exact ⟨j,b0,v,Yh,ch,rfl,by simp,c2,λe he=>⟨e,lR he,rfl⟩,f9⟩
 | cons p t ih=>
  intro k j b0 v Yh ch c2 f9;obtain ⟨ax,bh,c0⟩:=cd p (by simp);change ∃res z h m ch',(st (land p.2 uq) λu=>@rec (λ_=>O) (st (a9 u) λrm=>st (lor p.1.x (Nat.mod rm GAllY)) λnx=>st (lor p.1.y (e5 u)) λny=>@rec (λ_=>O) (st (lor p.1.xs rm) λnxs=>st (lor v rm) λh=>st (lor Yh ny) λm=>M8 uq t k (⟨p.1.w,nx,ny,nxs⟩::j) h m true) (@rec (λ_=>O) (st (lor p.1.xs rm) λnxs=>st (lor v rm) λh=>st (lor Yh ny) λm=>M8 uq t k (⟨p.1.w,nx,ny,nxs⟩::j) h m true) (M8 uq t k (p.1::j) v Yh ch) (beq ny p.1.y)) (beq nx p.1.x)) (M8 uq t k (p.1::j) v Yh ch) (beq u 0))=k res h m ch'/\_;simp only[b8];have b1:∀b,(p.2&&&uq).testBit b=true->(fM tm fm).testBit b=true:=λb hb=>bs b (by rw[AA,AE] at hb;exact hb.2);have c1:b9 tm fm S a2 ⟨p.1.w,p.1.x|||(a9 (p.2&&&uq) %GAllY),p.1.y|||e5 (p.2&&&uq),p.1.xs|||a9 (p.2&&&uq)⟩:=ax.growMask fx fy b1 c0;have a1:d4 tm fm hi Pi (b0|||(a9 (p.2&&&uq) %GAllY)) (v|||a9 (p.2&&&uq)) (Yh|||(p.1.y|||e5 (p.2&&&uq))):=(by have h1:=f9.or_mask fx fy b1 (λrr hr ci hc hb=>bh▸d1.s2 p.1.w.tt ax.1.mem (by omega) _ _ (c0 rr hr ci hc hb));have c4:=b9.y_lt fy ax.1;have c5:e5 (p.2&&&uq)<2^GC:=(by unfold e5;simp only[y5,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));refine ⟨h1.hxs,Nat.or_lt_two_pow f9.hy_lt (Nat.or_lt_two_pow c4 c5),h1.hx,λci cx=>?_⟩;rw[AB,AF] at cx;rcases cx with h0|h2;{exact f9.hy ci h0};{rw[AB,AF] at h2;rcases h2 with hpy|hfy;{obtain ⟨cs,r,_,cm⟩:=ax.1.hy ci hpy;exact ⟨cs,(a5 tm)[r],bh▸d1.s2 p.1.w.tt ax.1.mem (by omega) _ _ cm⟩};{exact h1.hy ci (by rw[AB,hfy,AL])}})
  have a0:∀ (e':XS) (c3 b2 ca:ℕ) (cc:O),e'.w=p.1.w->b9 tm fm S a2 e'->c e'.w.tt=hi -> d4 tm fm hi Pi c3 b2 ca -> ∃ res z h m ch',M8 uq t k (e' :: j) b2 ca cc=k res h m ch' /\ res.map (fun e=>e.w.tt)=((p :: t).map (fun q=>q.1.w.tt)).reverse++j.map (fun e=>e.w.tt) /\ (∀ e∈res,b9 tm fm S a2 e/\c e.w.tt=hi) /\ (∀ e∈res,∃ e0,(e0∈(p :: t).map fst\/e0∈j)/\e.w.sp=e0.w.sp) /\
       d4 tm fm hi Pi z h m:=λe' c3 b2 ca cc hw e1 d0 fb=>by
    obtain ⟨res,z,h,m,ch',h1,h2,h3,h4,h5⟩:=ih (λq hq=>cd q (by simp[hq])) k (e'::j) c3 b2 ca cc
      (λe he=>by rcases mC1 he with rfl|he;exact ⟨e1,d0⟩;exact c2 e he) fb
    refine ⟨res,z,h,m,ch',h1,by simp[h2,hw],h3,λe he=>?_,h5⟩;obtain ⟨e0,he0|he0,cb⟩:=h4 e he;{exact ⟨e0,lI (mC _ he0),cb⟩};{rcases mC1 he0 with rfl|he0;{exact ⟨p.1,lI (by simp),cb.trans (congrArg WS.sp hw)⟩};{exact ⟨e0,lR he0,cb⟩}}
  cases hu:beq (land p.2 uq) 0<;>simp only[hu]
  · cases dm:beq (lor p.1.x (Nat.mod (a9 (land p.2 uq)) GAllY)) p.1.x<;>simp only[dm,b8]
    {exact a0 _ _ _ _ true rfl c1 bh a1}
    · cases d2:beq (lor p.1.y (e5 (land p.2 uq))) p.1.y<;>simp only[d2,b8]
      {exact a0 _ _ _ _ true rfl c1 bh a1};{exact a0 p.1 b0 v Yh ch rfl ax bh f9}
  {exact a0 p.1 b0 v Yh ch rfl ax bh f9}
lemma X8{tm fm hi:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{bs:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ey:KS tm fm S hi f bs c Pi)(ew:1≤hi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){c1 bh:ℕ}(cm:∀k,c1.testBit k=true->(fM tm fm).testBit k=true)(cd:∀k,bh.testBit k=true->(fM tm fm).testBit k=true)(es0:J (XS×ℕ)) : ∀(esH:J (XS×ℕ)) (k:J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) (fr d0 t:J XS) (cs c0 Yh j:ℕ) (ch:O),es0.map fst=esH.map fst->(∀p∈es0,b9 tm fm S bs p.1/\(c p.1.w.tt=0\/c p.1.w.tt=hi)/\∀rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),(p.2&&&c1).testBit (GS*rr+ci)=true->c p.1.w.tt=0/\bs p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc))->(∀p∈esH,∀rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),(p.2&&&bh).testBit (GS*rr+ci)=true->c p.1.w.tt=hi/\bs p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc))->(∀e∈fr,b9 tm fm S bs e/\(c e.w.tt=0\/c e.w.tt=hi))->(∀e∈d0,b9 tm fm S bs e/\c e.w.tt=0)->(∀e∈t,b9 tm fm S bs e/\c e.w.tt=hi)->d4 tm fm hi Pi cs c0 Yh->(∀e∈t,∀b,e.w.sp.testBit b=true->j.testBit b=true)->∃a2 ax z v m a0 h ch',J4 c1 bh es0 k esH fr d0 t c0 Yh j ch=k a2 ax z m a0 h ch'/\(a2.map (λe=>e.w.tt)++ax.map (λe=>e.w.tt)++z.map (λe=>e.w.tt)).Perm (es0.map (λp=>p.1.w.tt)++fr.map (λe=>e.w.tt)++d0.map (λe=>e.w.tt)++t.map (λe=>e.w.tt))/\(∀e∈a2,b9 tm fm S bs e/\(c e.w.tt=0\/c e.w.tt=hi))/\(∀e∈ax,b9 tm fm S bs e/\c e.w.tt=0)/\(∀e∈z,b9 tm fm S bs e/\c e.w.tt=hi)/\d4 tm fm hi Pi v m a0 /\
     (∀e∈z,∀b,e.w.sp.testBit b=true->h.testBit b=true):=by
 induction es0 with
 | nil=>intro esH k fr d0 t cs c0 Yh j ch _ _ _ dm e0 d1 f9 fe;exact ⟨fr,d0,t,cs,c0,Yh,j,ch,rfl,by simp,dm,e0,d1,f9,fe⟩
 | cons p0 t0 ih=>
  intro esH k fr d0 t cs c0 Yh j ch d2 cc cb dm e0 d1 f9 fe
  cases esH with
  | nil=>simp at d2
  | cons pH tH=>
   simp only[BM,List.cons.injEq] at d2;obtain ⟨eb,c3⟩:=d2;obtain ⟨ec,ea,c5⟩:=cc p0 (by simp);have a1:=cb pH (by simp);rw[<- eb] at a1
   change ∃a2 ax z v m a0 h ch',
     (st (land p0.2 c1) λu0=>st (land pH.2 bh) λuH=>@rec (λ_=>O) (@rec (λ_=>O) true (st (a9 u0) λrm=>st (lor p0.1.x (Nat.mod rm GAllY)) λnx=>st (lor p0.1.y (e5 u0)) λny=>st (lor p0.1.xs rm) λnxs=>J4 c1 bh t0 k tH fr (⟨p0.1.w,nx,ny,nxs⟩::d0) t c0 Yh j true) (beq uH 0)) (@rec (λ_=>O) (st (a9 uH) λrm=>st (lor p0.1.x (Nat.mod rm GAllY)) λnx=>st (lor p0.1.y (e5 uH)) λny=>st (lor p0.1.xs rm) λnxs=>st (lor c0 nxs) λm=>st (lor Yh ny) λa0=>st (lor j p0.1.w.sp) λh=>J4 c1 bh t0 k tH fr d0 (⟨p0.1.w,nx,ny,nxs⟩::t) m a0 h true) (J4 c1 bh t0 k tH (p0.1::fr) d0 t c0 Yh j ch) (beq uH 0)) (beq u0 0))=k a2 ax z m a0 h ch'/\_
   simp only[b8]
   have r:∀(a:ℕ),beq a 0=false->∃b,a.testBit b=true:=λa ha=>by
     by_contra e4;push Not at e4
     have h0:a=0:=tE λb=>by rw[AD];cases hb:a.testBit b;rfl;exact absurd hb (e4 b)
     rw[h0] at ha;exact bN ha
   have c2:∀b,(p0.2&&&c1).testBit b=true->(fM tm fm).testBit b=true:=λb hb=>cm b (by rw[AA,AE] at hb;exact hb.2);have b1:∀b,(pH.2&&&bh).testBit b=true->(fM tm fm).testBit b=true:=λb hb=>cd b (by rw[AA,AE] at hb;exact hb.2);cases es:beq (land p0.2 c1) 0<;>simp only[es]
   · obtain ⟨b0,ex⟩:=r _ es;have e1:=c2 b0 ex;rw[A6 fy b0,AE,CL,CL] at e1;have ef:c p0.1.w.tt=0:=(c5 (b0/GS) e1.1 (b0 %GS) e1.2 (by rwa[BH])).1;cases cx:beq (land pH.2 bh) 0<;>simp only[cx,b8]
     {exfalso;obtain ⟨bH,eq⟩:=r _ cx;have b2:=b1 bH eq;rw[A6 fy bH,AE,CL,CL] at b2;have c4:c p0.1.w.tt=hi:=(a1 (bH/GS) b2.1 (bH %GS) b2.2 (by rwa[BH])).1;omega}
     · have e3:=ec.growMask fx fy c2 (fun rr hr ci hc hb=>(c5 rr hr ci hc hb).2)
       obtain ⟨a2,ax,z,v,m,a0,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k fr (_::d0) t cs c0 Yh j true c3 (λq hq=>cc q (by simp[hq])) (λq hq=>cb q (by simp[hq]))
         dm (λe he=>by rcases mC1 he with rfl|he;exact ⟨e3,ef⟩;exact e0 e he) d1 f9 fe
       refine ⟨a2,ax,z,v,m,a0,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (λq=>q.1.w.tt)++fr.map (λe=>e.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (d0.map (λe=>e.w.tt)++t.map (λe=>e.w.tt)))
   · cases cx:beq (land pH.2 bh) 0<;>simp only[cx,b8]
     · obtain ⟨bH,eq⟩:=r _ cx;have b2:=b1 bH eq;rw[A6 fy bH,AE,CL,CL] at b2;have c4:c p0.1.w.tt=hi:=(a1 (bH/GS) b2.1 (bH %GS) b2.2 (by rwa[BH])).1;have ca:=ec.growMask fx fy b1 (fun rr hr ci hc hb=>(a1 rr hr ci hc hb).2);have e2:=f9.or_wire ey ew fy ca c4
       obtain ⟨a2,ax,z,v,m,a0,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k fr d0 (_::t) _ _ _ (j|||p0.1.w.sp) true c3 (λq hq=>cc q (by simp[hq])) (λq hq=>cb q (by simp[hq]))
         dm e0 (λe he=>by rcases mC1 he with rfl|he;exact ⟨ca,c4⟩;exact d1 e he) e2
         (λe he b hb=>by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fe e he b hb))
       refine ⟨a2,ax,z,v,m,a0,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (λq=>q.1.w.tt)++fr.map (λe=>e.w.tt)++d0.map (λe=>e.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (t.map (λe=>e.w.tt)))
     · obtain ⟨a2,ax,z,v,m,a0,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k (p0.1::fr) d0 t cs c0 Yh j ch c3 (λq hq=>cc q (by simp[hq])) (λq hq=>cb q (by simp[hq]))
         (λe he=>by rcases mC1 he with rfl|he;exact ⟨ec,ea⟩;exact dm e he) e0 d1 f9 fe
       refine ⟨a2,ax,z,v,m,a0,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (λq=>q.1.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (fr.map (λe=>e.w.tt)++d0.map (λe=>e.w.tt)++t.map (λe=>e.w.tt)))
lemma V1{tm fm hi:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{ca:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(c2:KS tm fm S hi f ca c Pi)(j3:s7 tm fm S P true hi f ca c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){a0:ℕ}(gs:∀x∈P,∀r (hr:r<(a5 tm).length),∀v (hc:v<(a5 fm).length),x6 x ((a5 tm)[r]'hr) ((a5 fm)[v]'hc)->a0.testBit (GS*r+v)=true) :
  let c5:=fM tm fm
  ∀ mw (fr d0 ax:J XS) (k0 c0 Yh z:ℕ),
    T5 tm fm hi S P ca c Pi fr d0 ax k0 c0 Yh z (a0|||(z|||n9 fr)) ->
    V2 c5 a0 mw fr d0 ax c0 Yh z=true->False:=by
 intro c5 mw;have pe:1≤hi:=j3.2.1 rfl
 have fa:∀b,(c5^^^(c5&&&a0)).testBit b=true->c5.testBit b=true:=λb hb=>by
  rw[AC,AA] at hb
  cases hf:c5.testBit b with
  | false=>rw[hf] at hb;simp at hb
  | true=>rfl
 have eq:∀ (ey:O) (go:J XS->J XS->J XS->ℕ->ℕ->ℕ->O), (∀ pn ps nj py nt pt cb, T5 tm fm hi S P ca c Pi pn ps nj py nt pt cb (a0|||(cb|||n9 pn)) -> go pn ps nj nt pt cb=true->False) -> ∀ (fr d0 ax:J XS) (k0 c0 Yh z:ℕ), T5 tm fm hi S P ca c Pi fr d0 ax k0 c0 Yh z (a0|||(z|||n9 fr)) ->
      B9 c5 a0 go fr d0 ax c0 Yh z ey=true->False:=by
  intro ey go pf fr d0 ax k0 c0 Yh z gk h;unfold B9 at h;rw[r8 c2 (λu hu=>⟨(gk.hd0 u hu).1.1,(gk.hd0 u hu).2⟩) [] (by simp)] at h;rw[r8 c2 (λu hu=>⟨(gk.hsH u hu).1.1,(gk.hsH u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8] at h;simp only[no] at h;rw[y7 c2 j3 gk.f9 gk.f4] at h;dsimp only at h;rw[T8] at h;dsimp only at h;have m:=T7 c2 j3 fy gs gk;set r:=Q9 (a0|||(z|||n9 fr)) c0 Yh fr d0;set a2:=r.1;set bs:=r.2.1;set qa:=r.2.2;set t:=c5^^^(c5&&&a0)
  have dm:∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),t.testBit (GS*rr+v)=true->(∃e∈bs++a2,c e.w.tt=0/\ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc)) \/
      (∃e∈ax++a2,c e.w.tt=hi/\ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc)):=by
    intro rr hr v hc np;have q3:TF tm fm ((a5 tm)[rr]) ((a5 fm)[v]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨nd,kc⟩:=c2.own _ _ q3;have jd:f ((a5 tm)[rr]) ((a5 fm)[v])∉P:=λq7=>(by have ne:=gs _ q7 rr hr v hc (c2.fp _ nd _ _ kc);rw[AC,AA,ne,CP,Bool.xor_self] at np;exact bN np);rcases j3.2.2 _ nd jd with ew|⟨_,nr⟩;{obtain ⟨e,he,jq⟩:=m.f7 _ nd jd ew;exact lI ⟨e,he,jq▸ew,jq▸kc⟩};{obtain ⟨e,he,jq⟩:=m.f8 _ nd jd nr;exact lR ⟨e,he,jq▸nr,jq▸kc⟩}
  have hw:∀(u0 uH:ℕ),(∀b,u0.testBit b=true->t.testBit b=true)->(∀b,uH.testBit b=true->t.testBit b=true)->(∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),u0.testBit (GS*rr+v)=true->∀e∈bs++a2,c e.w.tt=0->¬ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc))->(∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),uH.testBit (GS*rr+v)=true->∀e∈ax++a2,c e.w.tt=hi->¬ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc))->(u0&&&uH)=0/\d4 tm fm hi Pi (k0|||(a9 u0 %GAllY)) (c0|||a9 u0) (Yh|||e5 u0) /\
      ((c0|||a9 u0)*(Yh|||e5 u0))&&&uH=0:=by
    intro u0 uH mf pq jt js;have jp:∀b,u0.testBit b=true->c5.testBit b=true:=λb hb=>fa b (mf b hb)
    have kd:(u0&&&uH)=0:=by
      apply tE;intro b;rw[AA,AD]
      cases h1:u0.testBit b;· simp
      cases h2:uH.testBit b;· simp
      exfalso;have kg:=jp b h1;rw[A6 fy b,AE,CL,CL] at kg;have j2:GS*(b/GS)+b %GS=b:=nDM b GS;rcases dm (b/GS) kg.1 (b %GS) kg.2 (by rw[j2];exact mf b h1) with ⟨e0,he0,ew,ch⟩|⟨eH,je,h4,cd⟩;{exact jt (b/GS) kg.1 (b %GS) kg.2 (by rwa[j2]) e0 he0 ew ch};{exact js (b/GS) kg.1 (b %GS) kg.2 (by rwa[j2]) eH je h4 cd}
    have f9:d4 tm fm hi Pi (k0|||(a9 u0 %GAllY)) (c0|||a9 u0) (Yh|||e5 u0):=
      m.f9.or_mask fx fy jp λrr hr v hc hb=>by
        rcases dm rr hr v hc (mf _ hb) with ⟨e0,he0,ew,ch⟩|⟨eH,je,h4,cd⟩;{exact absurd ch (jt rr hr v hc hb e0 he0 ew)}
        · have pc:eH.w.tt∈S:=by rw[BJ] at je;exact je.elim (fun x=>(m.hsH eH x).1.1.mem) (fun x=>(m.hfr eH x).1.1.mem)
          exact h4▸c2.s2 eH.w.tt pc (by omega) _ _ cd
    have k1:((c0|||a9 u0)*(Yh|||e5 u0))&&&uH=0:=by
      apply tE;intro b;rw[AA,AD]
      cases h2:uH.testBit b;· simp
      cases h1:((c0|||a9 u0)*(Yh|||e5 u0)).testBit b;· simp
      exfalso;rw[f9.hxs,(c9 _ _ (a3 tm) f9.hy_lt).2] at h1;simp only[AE,CL] at h1;obtain ⟨⟨_,q1⟩,pz⟩:=h1;obtain ⟨nn,f1,q6⟩:=f9.hx (b/GS) q1;obtain ⟨nq,t1,q5⟩:=f9.hy (b %GS) pz;obtain ⟨y,nv,qg,_,md⟩:=c2.s3 hi _ _ pe (c2.fq hi _ _ _ _ q6 q5);have j2:GS*(b/GS)+b %GS=b:=nDM b GS;have kq:t.testBit b=true:=pq b h2;have kn:y∉P:=λq0=>(by have ne:=gs y q0 (b/GS) nn (b %GS) nq (c2.fp y nv _ _ md);rw[j2] at ne;rw[AC,AA,ne,CP,Bool.xor_self] at kq;exact bN kq);have pr:c y=hi:=(by rcases j3.2.2 y nv kn with h0|⟨_,hh⟩;omega;exact hh);obtain ⟨e,he,jq⟩:=m.f8 y nv kn pr;exact js (b/GS) nn (b %GS) nq (by rwa[j2]) e he (jq▸pr) (jq▸md)
    exact ⟨kd,f9,k1⟩
  have ef : (j0 bs bs a2 t λu0=>j0 ax ax a2 t λuH=>@rec (λ_=>O) true (@rec (λ_=>O) (Bool.not (beq ((mul (c0|||a9 u0) (Yh|||e5 u0))&&&uH) 0)) false (beq (c0|||a9 u0) 0))
           (beq (u0&&&uH) 0))=true->False:=by
    intro hu;rw[r4,r4] at hu;set f0:=k7 bs [];set e3:=k7 ax [];have jv:∀u∈f0,b9 tm fm S ca u/\c u.w.tt=0:=λu hu=>m.hd0 u ((n4 bs [] u hu).elim id (λh=>by simp at h));have jr:∀u∈e3,b9 tm fm S ca u/\c u.w.tt=hi:=λu hu=>m.hsH u ((n4 ax [] u hu).elim id (λh=>by simp at h));set u0:=b5 f0 a2 (b5 f0 bs t);set uH:=b5 e3 a2 (b5 e3 ax t)
    obtain ⟨kd,_,k1⟩:=hw u0 uH
      (λb hb=>c7 f0 bs t b (c7 f0 a2 _ b hb))
      (λb hb=>c7 e3 ax t b (c7 e3 a2 _ b hb))
      (λrr hr v hc hb e he ew d2=>by
        rw[BJ] at he;rcases he with hd|hf;{exact d7 c2 fx fy jv bs t rr hr v hc (c7 f0 a2 _ _ hb) e hd (m.hd0 e hd).1.1 ew d2}
        . exact d7 c2 fx fy jv a2 _ rr hr v hc hb e hf (m.hfr e hf).1.1 ew d2)
      (λrr hr v hc hb e he h4 d2=>by
        rw[BJ] at he;rcases he with hs|hf;{exact d7 c2 fx fy jr ax t rr hr v hc (c7 e3 a2 _ _ hb) e hs (m.hsH e hs).1.1 h4 d2}
        . exact d7 c2 fx fy jr a2 _ rr hr v hc hb e hf (m.hfr e hf).1.1 h4 d2)
    have q8:beq (u0&&&uH) 0=true:=(by rw[kd];rfl);rw[q8] at hu;dsimp only at hu;cases nw:beq (c0|||a9 u0) 0<;>rw[nw] at hu<;>dsimp only at hu
    {change Bool.not (beq (((c0|||a9 u0)*(Yh|||e5 u0))&&&uH) 0)=true at hu;rw[k1] at hu;exact bN hu};{exact bN hu}
  cases ns:qa
  · simp only[ns,b8,nx,nl] at h;cases kb:beq t 0<;>rw[kb] at h<;>dsimp only at h
    · cases ey;{dsimp only at h;exact ef h}
      · dsimp only at h;rw[P3,P3] at h;set f0:=k7 bs [];set e3:=k7 ax [];have jv:∀ u∈f0,b9 tm fm S ca u/\c u.w.tt=0:=fun u hu=>m.hd0 u ((n4 bs [] u hu).elim id (fun h=>by simp at h));have jr:∀ u∈e3,b9 tm fm S ca u/\c u.w.tt=hi:=fun u hu=>m.hsH u ((n4 ax [] u hu).elim id (fun h=>by simp at h))
        have p2:∀(k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O),List.rec (motive:=λ_=>O) (p5 t bs (λg0 hg b1=>p5 t a2 (λd1 f3 a1=>k d1 f3 b1 a1) g0 hg []) 0 0 []) (λ_ _ _=>g5 f0 t bs (λg0 hg b1=>g5 f0 t a2 (λd1 f3 a1=>k d1 f3 b1 a1) g0 hg []) 0 0 []) f0 =
            g5 f0 t bs (λg0 hg b1=>g5 f0 t a2 (λd1 f3 a1=>k d1 f3 b1 a1) g0 hg []) 0 0 []:=λk=>by
          cases hd:f0 with
          | nil=>simp only[K9]
          | cons _ _=>rfl
        have p1:∀(k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O),List.rec (motive:=λ_=>O) (p5 t ax (λft h8 b0=>p5 t a2 (λcx f2 b2=>k cx f2 b0 b2) ft h8 []) 0 0 []) (λ_ _ _=>g5 e3 t ax (λft h8 b0=>g5 e3 t a2 (λcx f2 b2=>k cx f2 b0 b2) ft h8 []) 0 0 []) e3 =
            g5 e3 t ax (λft h8 b0=>g5 e3 t a2 (λcx f2 b2=>k cx f2 b0 b2) ft h8 []) 0 0 []:=λk=>by
          cases hs:e3 with
          | nil=>simp only[K9]
          | cons _ _=>rfl
        rw[p2] at h;obtain ⟨g0,hg,b1,jz,ec,nb,kw,cs,kj⟩:=x1 c2 fx fy jv t bs 0 0 [] _ (λ_ hb=>by simp at hb) (λ_ hb=>by simp at hb);simp only[BR,AD,AK,AP,AJ,false_and,CM] at jz cs kj;rw[jz] at h;have j1:∀b,g0.testBit b=true->t.testBit b=true:=λb hb=>(by rw[cs b,CL] at hb;obtain ⟨p,hp,c1⟩:=hb;exact nb p hp b c1);have mc:∀b,hg.testBit b=true->g0.testBit b=true:=λb hb=>(by obtain ⟨i,_,hi',_,_,pj,_⟩:=(kj b).1 hb;rw[cs b];exact dT ⟨b1[i]'hi',gM hi',pj⟩);obtain ⟨d1,f3,a1,jy,eb,na,kv,km,jg⟩:=x1 c2 fx fy jv t a2 g0 hg [] _ j1 mc;simp only[BR] at jy;rw[jy,p1] at h;obtain ⟨ft,h8,b0,jx,e1,n2,kt,cm,kh⟩:=x1 c2 fx fy jr t ax 0 0 [] _ (λ_ hb=>by simp at hb) (λ_ hb=>by simp at hb);simp only[BR,AD,AK,AP,AJ,false_and,CM] at jx cm kh;rw[jx] at h;have hz:∀b,ft.testBit b=true->t.testBit b=true:=λb hb=>(by rw[cm b,CL] at hb;obtain ⟨p,hp,c1⟩:=hb;exact n2 p hp b c1);have mb:∀b,h8.testBit b=true->ft.testBit b=true:=λb hb=>(by obtain ⟨i,_,hi',_,_,pj,_⟩:=(kh b).1 hb;rw[cm b];exact dT ⟨b0[i]'hi',gM hi',pj⟩);obtain ⟨cx,f2,b2,jw,j4,n1,ks,kk,jf⟩:=x1 c2 fx fy jr t a2 ft h8 [] _ hz mb;simp only[BR] at jw;rw[jw] at h;set u0:=t^^^d1;set uH:=t^^^cx;have kf:∀b,d1.testBit b=true->t.testBit b=true:=λb hb=>(by rw[km b,AF] at hb;rcases hb with h1|h2;{exact j1 b h1};{rw[CL] at h2;obtain ⟨p,hp,c1⟩:=h2;exact na p hp b c1});have ke:∀b,cx.testBit b=true->t.testBit b=true:=λb hb=>(by rw[kk b,AF] at hb;rcases hb with h1|h2;{exact hz b h1};{rw[CL] at h2;obtain ⟨p,hp,c1⟩:=h2;exact n1 p hp b c1})
        have ea:∀b,u0.testBit b=true↔t.testBit b=true/\d1.testBit b=false:=λb=>by
          rw[AC];cases h1:t.testBit b<;>cases h2:d1.testBit b<;>simp
          exact absurd (kf b h2) (by rw[h1];decide)
        have e4:∀b,uH.testBit b=true↔t.testBit b=true/\cx.testBit b=false:=λb=>by
          rw[AC];cases h1:t.testBit b<;>cases h2:cx.testBit b<;>simp
          exact absurd (ke b h2) (by rw[h1];decide)
        have jt:∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),
            u0.testBit (GS*rr+v)=true->∀e∈bs++a2,c e.w.tt=0->¬ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=by
          intro rr hr v hc hb e he ew d2;obtain ⟨bh,h5⟩:=(ea _).1 hb;rw[km,cs,CQ,decide_eq_false_iff_not,decide_eq_false_iff_not] at h5;rw[BJ] at he;rcases he with hd|hf;{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[ec,BQ];exact hd);exact h5.1 ⟨p,hp,kw p hp rr hr v hc bh (m.hd0 p.1 hd).1.1 ew d2⟩};{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[eb,BQ];exact hf);exact h5.2 ⟨p,hp,kv p hp rr hr v hc bh (m.hfr p.1 hf).1.1 ew d2⟩}
        have js:∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),
            uH.testBit (GS*rr+v)=true->∀e∈ax++a2,c e.w.tt=hi->¬ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=by
          intro rr hr v hc hb e he h4 d2;obtain ⟨bh,h5⟩:=(e4 _).1 hb;rw[kk,cm,CQ,decide_eq_false_iff_not,decide_eq_false_iff_not] at h5;rw[BJ] at he;rcases he with hs|hf;{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[e1,BQ];exact hs);exact h5.1 ⟨p,hp,kt p hp rr hr v hc bh (m.hsH p.1 hs).1.1 h4 d2⟩};{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[j4,BQ];exact hf);exact h5.2 ⟨p,hp,ks p hp rr hr v hc bh (m.hfr p.1 hf).1.1 h4 d2⟩}
        obtain ⟨mq,ht,gc⟩:=hw u0 uH (λb hb=>((ea b).1 hb).1) (λb hb=>((e4 b).1 hb).1) jt js;have mr:beq (u0&&&uH) 0=true:=(by rw[mq];rfl);rw[mr] at h;dsimp only at h
        have nh:@rec (λ_=>O) (Bool.not (beq ((mul (c0|||a9 u0) (Yh|||e5 u0))&&&uH) 0)) false (beq (c0|||a9 u0) 0)=false:=by
          cases nw:beq (c0|||a9 u0) 0<;>simp only[nw]
          change Bool.not (beq (((c0|||a9 u0)*(Yh|||e5 u0))&&&uH) 0)=false;rw[gc];rfl
        rw[nh] at h;dsimp only at h;set my:=uH&&&(d1^^^f3);set mx:=u0&&&(cx^^^f2);have mn:T5 tm fm hi S P ca c Pi a2 bs ax (k0|||(a9 u0 %GAllY)) (c0|||a9 u0) (Yh|||e5 u0) z (a0|||(z|||n9 a2)):=⟨m.ndF,m.nd0,m.ndH,m.hfr,m.hd0,m.hsH,m.f5,m.f6,m.f7,m.f8,ht,m.fe,m.f4⟩;cases ng:Bool.and (beq my 0) (beq mx 0)<;>simp only[ng] at h
        · have hn:∀ b,my.testBit b=true->c5.testBit b=true:=fun b hb=>by
            rw[AA,AE] at hb;exact fa b ((e4 b).1 hb.1).1
          have hk:∀b,mx.testBit b=true->c5.testBit b=true:=λb hb=>(by rw[AA,AE] at hb;exact fa b ((ea b).1 hb.1).1)
          have k3:∀(p q:XS×ℕ) (b:ℕ),my.testBit b=true->(p∈b1\/p∈a1)->(q∈b1\/q∈a1) ->
              p.2.testBit b=true->q.2.testBit b=true->p.1.w.tt=q.1.w.tt:=by
            intro p q b jn hp hq c1 fc;rw[AA,AE] at jn;have mv:d1.testBit b=true:=(by rw[km b,cs b,AF];rcases hp with h1|h2;{exact lI (dT ⟨p,h1,c1⟩)};{exact lR (dT ⟨p,h2,c1⟩)});have es:f3.testBit b=false:=(by have h2:=jn.2;rw[AC,mv] at h2;cases pm:f3.testBit b;rfl;rw[pm] at h2;exact bN h2);have pb:((b1.map fst).map (λe=>e.w.tt)).Nodup:=(by rw[ec,BP,BV];exact m.nd0);rcases hp with hp|hp<;>rcases hq with hq|hq
            · have ph:hg.testBit b=false:=by cases h2:hg.testBit b;rfl;have:=(jg b).2 (lI h2);rw[es] at this;exact bN this
              have h7:g0.testBit b=true:=(by rw[cs b];exact dT ⟨p,hp,c1⟩);exact x0 cs kj pb (by rw[AC,h7,ph];rfl) hp hq c1 fc
            · exfalso;have h7:g0.testBit b=true:=(by rw[cs b];exact dT ⟨p,hp,c1⟩)
              have:=(jg b).2 (lR (lI ⟨h7,q,hq,fc⟩));rw[es] at this;exact bN this
            · exfalso;have h7:g0.testBit b=true:=(by rw[cs b];exact dT ⟨q,hq,fc⟩)
              have:=(jg b).2 (lR (lI ⟨h7,p,hp,c1⟩));rw[es] at this;exact bN this
            · obtain ⟨i,hi',rfl⟩:=getElem_of_mem hp;obtain ⟨j,pd,rfl⟩:=getElem_of_mem hq
              by_cases mp:i=j;· subst mp;rfl
              · exfalso
                have:=(jg b).2 (lR (lR ⟨i,j,hi',pd,mp,c1,fc⟩))
                rw[es] at this;exact bN this
          have k2:∀(p q:XS×ℕ) (b:ℕ),mx.testBit b=true->(p∈b0\/p∈b2)->(q∈b0\/q∈b2) ->
              p.2.testBit b=true->q.2.testBit b=true->p.1.w.tt=q.1.w.tt:=by
            intro p q b jn hp hq c1 fc;rw[AA,AE] at jn;have mv:cx.testBit b=true:=(by rw[kk b,cm b,AF];rcases hp with h1|h2;{exact lI (dT ⟨p,h1,c1⟩)};{exact lR (dT ⟨p,h2,c1⟩)});have es:f2.testBit b=false:=(by have h2:=jn.2;rw[AC,mv] at h2;cases pm:f2.testBit b;rfl;rw[pm] at h2;exact bN h2);have pa:((b0.map fst).map (λe=>e.w.tt)).Nodup:=(by rw[e1,BP,BV];exact m.ndH);rcases hp with hp|hp<;>rcases hq with hq|hq
            · have pg:h8.testBit b=false:=by cases h2:h8.testBit b;rfl;have:=(jf b).2 (lI h2);rw[es] at this;exact bN this
              have h6:ft.testBit b=true:=(by rw[cm b];exact dT ⟨p,hp,c1⟩);exact x0 cm kh pa (by rw[AC,h6,pg];rfl) hp hq c1 fc
            · exfalso;have h6:ft.testBit b=true:=(by rw[cm b];exact dT ⟨p,hp,c1⟩)
              have:=(jf b).2 (lR (lI ⟨h6,q,hq,fc⟩));rw[es] at this;exact bN this
            · exfalso;have h6:ft.testBit b=true:=(by rw[cm b];exact dT ⟨q,hq,fc⟩)
              have:=(jf b).2 (lR (lI ⟨h6,p,hp,c1⟩));rw[es] at this;exact bN this
            · obtain ⟨i,hi',rfl⟩:=getElem_of_mem hp;obtain ⟨j,pd,rfl⟩:=getElem_of_mem hq
              by_cases mp:i=j;· subst mp;rfl
              · exfalso
                have:=(jf b).2 (lR (lR ⟨i,j,hi',pd,mp,c1,fc⟩))
                rw[es] at this;exact bN this
          have ky:∀p,(p∈b1\/p∈a1)->∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),
                (p.2&&&my).testBit (GS*rr+v)=true->c p.1.w.tt=0/\ca p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=λp hp rr hr v hc ex=>by
            rw[AA,AE] at ex;have nk:uH.testBit (GS*rr+v)=true:=(by have h2:=ex.2;rw[AA,AE] at h2;exact h2.1);have bh:=((e4 _).1 nk).1;obtain ⟨e0,he0,mu,ch⟩:∃e∈bs++a2,c e.w.tt=0/\ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=(by rcases dm rr hr v hc bh with h0|⟨eH,je,h4,cd⟩;{exact h0};{exact absurd cd (js rr hr v hc nk eH je h4)});rw[BJ] at he0;have ⟨q,hq,p3,fc⟩:∃q,(q∈b1\/q∈a1)/\q.1=e0/\q.2.testBit (GS*rr+v)=true:=(by rcases he0 with hd|hf;{obtain ⟨q,hq,cc⟩:=mP1 (by rw[ec,BQ];exact hd);exact ⟨q,lI hq,cc,kw q hq rr hr v hc bh (cc▸(m.hd0 e0 hd).1.1) (cc▸mu) (cc▸ch)⟩};{obtain ⟨q,hq,cc⟩:=mP1 (by rw[eb,BQ];exact hf);exact ⟨q,lR hq,cc,kv q hq rr hr v hc bh (cc▸(m.hfr e0 hf).1.1) (cc▸mu) (cc▸ch)⟩});have ka:=k3 p q (GS*rr+v) ex.2 hp hq ex.1 fc;rw[ka,p3];exact ⟨mu,ch⟩
          have kx:∀p,(p∈b0\/p∈b2)->∀rr (hr:rr<(a5 tm).length) v (hc:v<(a5 fm).length),
                (p.2&&&mx).testBit (GS*rr+v)=true->c p.1.w.tt=hi/\ca p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=λp hp rr hr v hc ex=>by
            rw[AA,AE] at ex;have nm:u0.testBit (GS*rr+v)=true:=(by have h2:=ex.2;rw[AA,AE] at h2;exact h2.1);have bh:=((ea _).1 nm).1;obtain ⟨eH,je,mt,cd⟩:∃e∈ax++a2,c e.w.tt=hi/\ca e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc):=(by rcases dm rr hr v hc bh with ⟨e0,he0,ew,ch⟩|hH;{exact absurd ch (jt rr hr v hc nm e0 he0 ew)};{exact hH});rw[BJ] at je;have ⟨q,hq,p3,fc⟩:∃q,(q∈b0\/q∈b2)/\q.1=eH/\q.2.testBit (GS*rr+v)=true:=(by rcases je with hs|hf;{obtain ⟨q,hq,cc⟩:=mP1 (by rw[e1,BQ];exact hs);exact ⟨q,lI hq,cc,kt q hq rr hr v hc bh (cc▸(m.hsH eH hs).1.1) (cc▸mt) (cc▸cd)⟩};{obtain ⟨q,hq,cc⟩:=mP1 (by rw[j4,BQ];exact hf);exact ⟨q,lR hq,cc,ks q hq rr hr v hc bh (cc▸(m.hfr eH hf).1.1) (cc▸mt) (cc▸cd)⟩});have ka:=k2 p q (GS*rr+v) ex.2 hp hq ex.1 fc;rw[ka,p3];exact ⟨mt,cd⟩
          obtain ⟨nd0,qd,p0,mm,mj⟩:=R8 fx fy hn b1
            (λp hp=>by
              have c3:p.1∈bs:=(by rw[<- BQ,<- ec];exact mM hp)
              exact ⟨(m.hd0 p.1 c3).1,(m.hd0 p.1 c3).2,λrr hr v hc hb=>(ky p (lI hp) rr hr v hc hb).2⟩)
            _ [] _ (by simp)
          rw[p0] at h
          obtain ⟨nu,px,pv,qf,qc,ny,mk,mh,mg,fb⟩:=ae c2 pe fx fy hk b0
            (λp hp=>by
              have c3:p.1∈ax:=(by rw[<- BQ,<- e1];exact mM hp)
              exact ⟨(m.hsH p.1 c3).1,(m.hsH p.1 c3).2,λrr hr v hc hb=>(kx p (lI hp) rr hr v hc hb).2⟩)
            _ [] _ _ _ qd (by simp) ht
          rw[ny] at h
          have ms:∀e∈nu,∀b,e.w.sp.testBit b=true->z.testBit b=true:=λe he b hb=>by
            obtain ⟨e0,he0|he0,q4⟩:=mg e he
            · have hm:e0∈ax:=by rwa[e1,BQ] at he0
              exact m.fe e0 hm b (q4▸hb)
            {simp at he0}
          obtain ⟨jj,jk,jh,pw,pu,qe,cb,qb,nz,nc,ju,hv,ff,fd,kr⟩:=
            X8 c2 pe fx fy hn hk a1 b2 _ [] nd0 nu px pv qf z qc
              (by rw[eb,j4])
              (λp hp=>by
                have c3:p.1∈a2:=(by rw[<- BQ,<- eb];exact mM hp)
                exact ⟨(m.hfr p.1 c3).1,(m.hfr p.1 c3).2,ky p (lR hp)⟩)
              (λp hp=>kx p (lR hp)) (by simp) mj mh fb ms
          rw[nz] at h;cases qb;{dsimp only at h;exact bN h}
          · dsimp only at h;have m2:nd0.map (fun e=>e.w.tt)=bs.map (fun e=>e.w.tt):=(by rw[mm,BN,BR];rw[show b1.map (fun p=>p.1.w.tt)=(b1.map fst).map (fun e=>e.w.tt) by simp[BZ]];rw[ec,BP,List.reverse_reverse]);have m1:nu.map (fun e=>e.w.tt)=ax.map (fun e=>e.w.tt):=(by rw[mk,BN,BR];rw[show b0.map (fun p=>p.1.w.tt)=(b0.map fst).map (fun e=>e.w.tt) by simp[BZ]];rw[e1,BP,List.reverse_reverse])
            have e2:(jj.map (λe=>e.w.tt)++jk.map (λe=>e.w.tt)++jh.map (λe=>e.w.tt)).Perm
                (a2.map (λe=>e.w.tt)++bs.map (λe=>e.w.tt)++ax.map (λe=>e.w.tt)):=by
              refine nc.trans ?_;simp only[BN,BR,m2,m1];have hr:(a1.map (λp=>p.1.w.tt)).Perm (a2.map (λe=>e.w.tt)):=(by rw[show a1.map (λp=>p.1.w.tt)=(a1.map fst).map (λe=>e.w.tt) by simp[BZ]];rw[eb,BP];exact List.reverse_perm _);exact (hr.append_right _).append_right _
            have kz:(a2.map (λe=>e.w.tt)++bs.map (λe=>e.w.tt)++ax.map (λe=>e.w.tt)).Nodup:=by
              rw[BT,BT]
              refine ⟨⟨m.ndF,m.nd0,λa ha b hb=>by
                obtain ⟨e,he,rfl⟩:=mP1 ha;obtain ⟨u,hu,rfl⟩:=mP1 hb;exact m.f5 e he u hu⟩,m.ndH,?_⟩
              intro a ha b hb;rw[BJ] at ha;obtain ⟨u,hu,rfl⟩:=mP1 hb;rcases ha with hf|hd;{obtain ⟨e,he,rfl⟩:=mP1 hf;exact m.f6 e he u hu};{obtain ⟨e,he,rfl⟩:=mP1 hd;intro fn;have h1:=(m.hd0 e he).2;have h2:=(m.hsH u hu).2;rw[fn] at h1;omega}
            have c4:=e2.nodup_iff.2 kz;rw[BT,BT] at c4
            have nf:∀x∈S,x∉P->c x=0->∃e∈jk++jj,e.w.tt=x:=λx me jm hcx=>by
              obtain ⟨e,he,rfl⟩:=m.f7 x me jm hcx;have c3:e.w.tt∈jj.map (λu=>u.w.tt)++jk.map (λu=>u.w.tt)++jh.map (λu=>u.w.tt):=(by rw[e2.mem_iff];simp only[BJ] at he ⊢;rcases he with hd|hf;exact lI (lR (mM hd));exact lI (lI (mM hf)));simp only[BJ,BL] at c3;rcases c3 with (⟨u,hu,fn⟩|⟨u,hu,fn⟩)|⟨u,hu,fn⟩;{exact ⟨u,mR _ hu,fn⟩};{exact ⟨u,mL _ hu,fn⟩}
              . have:=(ff u hu).2;rw[fn] at this;omega
            have ku:∀x∈S,x∉P->c x=hi->∃e∈jh++jj,e.w.tt=x:=λx me jm hcx=>by
              obtain ⟨e,he,rfl⟩:=m.f8 x me jm hcx;have c3:e.w.tt∈jj.map (λu=>u.w.tt)++jk.map (λu=>u.w.tt)++jh.map (λu=>u.w.tt):=(by rw[e2.mem_iff];simp only[BJ] at he ⊢;rcases he with hs|hf;exact lR (mM hs);exact lI (lI (mM hf)));simp only[BJ,BL] at c3;rcases c3 with (⟨u,hu,fn⟩|⟨u,hu,fn⟩)|⟨u,hu,fn⟩;{exact ⟨u,mR _ hu,fn⟩}
              . have:=(hv u hu).2;rw[fn] at this;omega
              {exact ⟨u,mL _ hu,fn⟩}
            have ma:∀x∈S,(x∈P\/c x=hi)->∀rr (hr:rr<(a5 tm).length),∀v (hc:v<(a5 fm).length),
                x6 x ((a5 tm)[rr]'hr) ((a5 fm)[v]'hc)->(a0|||(cb|||n9 jj)).testBit (GS*rr+v)=true:=by
              intro x me q2 rr hr v hc kp;rw[AB,AB,AF,AF];rcases q2 with jm|hcx;{exact lI (gs x jm rr hr v hc kp)};{by_cases jm:x∈P;{exact lI (gs x jm rr hr v hc kp)};{obtain ⟨w0,pp,rfl⟩:=ku x me jm hcx;rw[BJ] at pp;rcases pp with hs|hf;{exact lR (lI (kr w0 hs _ (b6 fy (ff w0 hs).1.1.ws hr hc kp)))};{exact lR (lR ((n0 jj _).2 ⟨w0,hf,b6 fy (ju w0 hf).1.1.ws hr hc kp⟩))}}}
            exact pf jj jk jh pw pu qe cb ⟨c4.1.1,c4.1.2.1,c4.2.1,ju,hv,ff,λe he u hu=>c4.1.2.2 _ (mM he) _ (mM hu),λe he u hu=>c4.2.2 _ (mL _ (mM he)) _ (mM hu),nf,ku,fd,kr,ma⟩ h
        · cases q9:Bool.or (Bool.not (beq (c0|||a9 u0) c0)) (Bool.not (beq (Yh|||e5 u0) Yh))<;>rw[q9] at h<;>dsimp only at h
          {exact bN h};{exact pf a2 bs ax _ _ _ z mn h}
    {exact bN h}
  · simp only[ns] at h;rw[r8 c2 (fun u hu=>⟨(m.hd0 u hu).1.1,(m.hd0 u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8] at h;rw[y7 c2 j3 m.f9 m.f4] at h;dsimp only at h;cases ey
    · dsimp only at h;simp only[b8,nx,nl,no] at h;cases kb:beq t 0<;>rw[kb] at h<;>dsimp only at h
      {exact ef h};{exact bN h}
    {exact pf a2 bs ax k0 c0 Yh z m h}
 induction mw with
 | zero=>exact eq false (λ_ _ _ _ _ _=>false) (λ_ _ _ _ _ _ _ _ hf=>bN hf)
 | succ n ih=>exact eq true (V2 c5 a0 n) ih
lemma Q5{tm fm hi:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{c5:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ea:KS tm fm S hi f c5 c Pi)(ch:s7 tm fm S P true hi f c5 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){z c2:ℕ}{j:J XS}(c3:∀x∈P,∀r (hr:r<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),x6 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->z.testBit (GS*r+ci)=true)(nt:J H9) :
  let c1:=fM tm fm
  ∀ xc1 xs1 y1 sp1 m d0,
    ((j++d0++m++a8 nt).map (λe=>e.w.tt)).Nodup ->
    (∀e∈j,b9 tm fm S c5 e/\(c e.w.tt=0\/c e.w.tt=hi)) ->
    (∀e∈d0,b9 tm fm S c5 e/\c e.w.tt=0) ->
    (∀e∈m,b9 tm fm S c5 e/\c e.w.tt=hi) ->
    (∀e∈a8 nt,b9 tm fm S c5 e) ->
    (∀cm∈nt,R6 hi c cm) ->
    (∀x∈S,x∉P->∃e∈j++d0++m++a8 nt,e.w.tt=x) ->
    d4 tm fm hi Pi xc1 xs1 y1 ->
    (∀e∈m,∀k,e.w.sp.testBit k=true->sp1.testBit k=true) ->
    y4 c1 z c2 j nt xs1 y1 sp1 m d0=true->False:=by
 intro c1;have ec:1≤hi:=ch.2.1 rfl
 induction nt with
 | nil=>
  intro xc1 xs1 y1 sp1 m d0 a1 cc cd cb _ _ b1 f9 bh h;simp only[a8,CU,BR] at a1 b1;have cx:(j.map (λe=>e.w.tt)).Nodup:=(by rw[CF,BT] at a1;rw[CF,BT] at a1;exact a1.1.1);have d2:(d0.map (λe=>e.w.tt)).Nodup:=(by rw[CF,BT] at a1;rw[CF,BT] at a1;exact a1.1.2.1);have d1:(m.map (λe=>e.w.tt)).Nodup:=(by rw[CF,BT] at a1;exact a1.2.1);have f5:∀e∈j,∀u∈d0,e.w.tt≠u.w.tt:=λe v u hu=>(by rw[CF,BT] at a1;rw[CF,BT] at a1;exact a1.1.2.2 _ (mM v) _ (mM hu));have f6:∀e∈j,∀u∈m,e.w.tt≠u.w.tt:=λe v u hu=>(by rw[CF,BT] at a1;exact a1.2.2 _ (mM (mL _ v)) _ (mM hu))
  have f7:∀x∈S,x∉P->c x=0->∃e∈d0++j,e.w.tt=x:=λx b2 a2 hcx=>by
    obtain ⟨e,v,rfl⟩:=b1 x b2 a2;simp only[BJ] at v ⊢;rcases v with (hf|h0)|hs;{exact ⟨e,lR hf,rfl⟩};{exact ⟨e,lI h0,rfl⟩}
    . have:=(cb e hs).2;omega
  have f8:∀x∈S,x∉P->c x=hi->∃e∈m++j,e.w.tt=x:=λx b2 a2 hcx=>by
    obtain ⟨e,v,rfl⟩:=b1 x b2 a2;simp only[BJ] at v ⊢;rcases v with (hf|h0)|hs;{exact ⟨e,lR hf,rfl⟩}
    . have:=(cd e h0).2;omega
    {exact ⟨e,lI hs,rfl⟩}
  have f4:∀x∈S,(x∈P\/c x=hi)->∀rr (hr:rr<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
      x6 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->(z|||(sp1|||n9 j)).testBit (GS*rr+ci)=true:=by
    intro x b2 eb rr hr ci hc ca;rw[AB,AB,AF,AF];rcases eb with a2|hcx;{exact lI (c3 x a2 rr hr ci hc ca)};{by_cases a2:x∈P;{exact lI (c3 x a2 rr hr ci hc ca)};{obtain ⟨w0,e0,rfl⟩:=f8 x b2 a2 hcx;rw[BJ] at e0;rcases e0 with hs|hf;{exact lR (lI (bh w0 hs _ (b6 fy (cb w0 hs).1.1.ws hr hc ca)))};{exact lR (lR ((n0 j _).2 ⟨w0,hf,b6 fy (cc w0 hf).1.1.ws hr hc ca⟩))}}}
  exact V1 ea ch fx fy c3 c2 j d0 m xc1 xs1 y1 sp1 ⟨cx,d2,d1,cc,cd,cb,f5,f6,f7,f8,f9,bh,f4⟩ h
 | cons cm t ih=>
  intro xc1 xs1 y1 sp1 m d0 a1 cc cd cb q c4 b1 f9 bh h;have ax:=c4 cm (by simp)
  have c0:∀L:J XS,(∀e∈L,b9 tm fm S c5 e/\c e.w.tt=hi) ->
      d4 tm fm hi Pi (xc1|||Z6 L) (xs1|||P0 L) (y1|||cv L):=λL hL=>by
    induction L with
    | nil=>simpa[Z6,P0,cv] using f9
    | cons e ls ihL=>have h1:=ihL (λx hx=>hL x (by simp[hx]));have h2:=h1.or_wire ea ec fy (hL e (by simp)).1 (hL e (by simp)).2;have e3:(xc1|||Z6 ls)|||e.x=xc1|||Z6 (e::ls):=(by change (xc1|||Z6 ls)|||e.x=xc1|||(e.x|||Z6 ls);rw[AW,Nat.or_comm (Z6 ls) e.x]);have e2:(xs1|||P0 ls)|||e.xs=xs1|||P0 (e::ls):=(by change (xs1|||P0 ls)|||e.xs=xs1|||(e.xs|||P0 ls);rw[AW,Nat.or_comm (P0 ls) e.xs]);have eq:(y1|||cv ls)|||e.y=y1|||cv (e::ls):=(by change (y1|||cv ls)|||e.y=y1|||(e.y|||cv ls);rw[AW,Nat.or_comm (cv ls) e.y]);rw[e3,e2,eq] at h2;exact h2
  have cs:(∀x∈cm.a,c x.w.tt=hi)/\(∀y∈cm.b,c y.w.tt=0) \/
        (∀x∈cm.a,c x.w.tt=0)/\(∀y∈cm.b,c y.w.tt=hi):=by
    cases ha:cm.a with
    | nil =>
      cases hb:cm.b with
      | nil=>exact lI ⟨by simp,by simp⟩
      | cons b0 bs=>rcases ax.2.2.2.2 b0 (by simp[hb]) with h0|hhi';{exact lI ⟨by simp,λy hy=>by rw[ax.2.1 y (hb.symm▸hy) b0 (by simp[hb]),h0]⟩};{exact lR ⟨by simp,λy hy=>by rw[ax.2.1 y (hb.symm▸hy) b0 (by simp[hb]),hhi']⟩}
    | cons a0 as=>rcases ax.2.2.2.1 a0 (by simp[ha]) with h0|hhi';{refine lR ⟨λx hx=>by rw[ax.1 x (ha.symm▸hx) a0 (by simp[ha]),h0],λy hy=>?_⟩;have h1:=ax.2.2.1 a0 (by simp[ha]) y hy;have h2:=ax.2.2.2.2 y hy;omega};{refine lI ⟨λx hx=>by rw[ax.1 x (ha.symm▸hx) a0 (by simp[ha]),hhi'],λy hy=>?_⟩;have h1:=ax.2.2.1 a0 (by simp[ha]) y hy;have h2:=ax.2.2.2.2 y hy;omega}
  change @rec (λ_=>O) false
    (st (lor xs1 (P0 cm.b)) λxs1B=>st (lor y1 (cv cm.b)) λy1B=>st (lor sp1 (n9 cm.b)) λsp1B=>y4 c1 z c2 j t xs1B y1B sp1B (g6 cm.b m) (g6 cm.a d0))
    (st (lor xs1 (P0 cm.a)) λxs1A=>st (lor y1 (cv cm.a)) λy1A=>st (lor sp1 (n9 cm.a)) λsp1A=>y4 c1 z c2 j t xs1A y1A sp1A (g6 cm.a m) (g6 cm.b d0))=true at h
  cases hA:y4 c1 z c2 j t (xs1|||P0 cm.a) (y1|||cv cm.a) (sp1|||n9 cm.a) (g6 cm.a m) (g6 cm.b d0);{simp only[b8,no,hA] at h;exact bN h}
  · simp only[b8,no,hA] at h;rcases cs with ⟨e4,ef⟩|⟨es,e1⟩
    · have hp:(j++g6 cm.b d0++g6 cm.a m++a8 t).Perm (j++d0++m++a8 (cm :: t)):=by
       simp only[a8,CV,d5];have p1:((cm.a++cm.b)++(d0++m)).Perm ((cm.b++d0)++(cm.a++m)):=(by have q1:=(pAC (l₁:=cm.a) (l₂:=cm.b)).append_right (d0++m);have q2:=Perm.append_left cm.b ((pAC (l₁:=cm.a) (l₂:=d0)).append_right m);simp only[BS] at q1 q2 ⊢;exact q1.trans q2);have p2:=Perm.append_left j ((pAC (l₁:=d0++m) (l₂:=cm.a++cm.b)).trans p1);simpa only[BS] using (p2.append_right (t.flatMap (λc=>c.a++c.b))).symm
      exact ih (xc1|||Z6 cm.a) (xs1|||P0 cm.a) (y1|||cv cm.a) (sp1|||n9 cm.a) (g6 cm.a m) (g6 cm.b d0) ((hp.map _).nodup_iff.2 a1) cc (λe v=>by rw[d5,BJ] at v;rcases v with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR h1)⟩),ef e h1⟩;exact cd e h2) (λe v=>by rw[d5,BJ] at v;rcases v with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI h1)⟩),e4 e h1⟩;exact cb e h2) (λe v=>q e (by obtain ⟨c,hc,dm⟩:=mem_flatMap.1 v;exact mem_flatMap.2 ⟨c,mC _ hc,dm⟩)) (λc hc=>c4 c (by simp[hc])) (λx b2 a2=>by obtain ⟨e,v,rfl⟩:=b1 x b2 a2;exact ⟨e,hp.mem_iff.2 v,rfl⟩) (c0 cm.a (λe v=>⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI v)⟩),e4 e v⟩)) (λe v b hb=>by rw[AB,AF];rw[d5,BJ] at v;rcases v with h1|h2;exact lR ((n0 cm.a _).2 ⟨e,h1,hb⟩);exact lI (bh e h2 b hb)) hA
    · have hp:(j++g6 cm.a d0++g6 cm.b m++a8 t).Perm (j++d0++m++a8 (cm :: t)):=by
       simp only[a8,CV,d5];have p1:((cm.a++cm.b)++(d0++m)).Perm ((cm.a++d0)++(cm.b++m)):=(by have q2:=Perm.append_left cm.a ((pAC (l₁:=cm.b) (l₂:=d0)).append_right m);simpa only[BS] using q2);have p2:=Perm.append_left j ((pAC (l₁:=d0++m) (l₂:=cm.a++cm.b)).trans p1);simpa only[BS] using (p2.append_right (t.flatMap (λc=>c.a++c.b))).symm
      exact ih (xc1|||Z6 cm.b) (xs1|||P0 cm.b) (y1|||cv cm.b) (sp1|||n9 cm.b) (g6 cm.b m) (g6 cm.a d0) ((hp.map _).nodup_iff.2 a1) cc (λe v=>by rw[d5,BJ] at v;rcases v with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI h1)⟩),es e h1⟩;exact cd e h2) (λe v=>by rw[d5,BJ] at v;rcases v with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR h1)⟩),e1 e h1⟩;exact cb e h2) (λe v=>q e (by obtain ⟨c,hc,dm⟩:=mem_flatMap.1 v;exact mem_flatMap.2 ⟨c,mC _ hc,dm⟩)) (λc hc=>c4 c (by simp[hc])) (λx b2 a2=>by obtain ⟨e,v,rfl⟩:=b1 x b2 a2;exact ⟨e,hp.mem_iff.2 v,rfl⟩) (c0 cm.b (λe v=>⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR v)⟩),e1 e v⟩)) (λe v b hb=>by rw[AB,AF];rw[d5,BJ] at v;rcases v with h1|h2;exact lR ((n0 cm.b _).2 ⟨e,h1,hb⟩);exact lI (bh e h2 b hb)) h
lemma J2{tm fm hi:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{e3:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ey:KS tm fm S hi f e3 c Pi)(d0:s7 tm fm S P true hi f e3 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){a1:ℕ}{prom m:J XS}(c3:∀e∈prom,n3 tm fm e.w)(c4:∀x∈P,∃e∈prom,e.w.tt=x)(eq:(m.map (λe=>e.w.tt)).Nodup)(ax:∀e∈m,b9 tm fm S e3 e/\(c e.w.tt=0\/c e.w.tt=hi))(ex:∀x∈S,x∉P->∃e∈m,e.w.tt=x) :
  let v:=fM tm fm
  A1 v a1 prom m=true->False:=by
 intro v h;unfold A1 at h;rw[b8] at h;set j:=n9 prom
 have d2:∀(l:J XS) (cs:J H9),((l.filter (λe=>!beq e.x 0)++a8 cs).map (λe=>e.w.tt)).Nodup->(∀e∈l,e∈m)->(∀e∈a8 cs,e∈m)->(∀cm∈cs,R6 hi c cm/\z6 cm)->∃z,A0 v j a1 m l cs=A0 v j a1 m [] z/\(a8 z).Perm (l.filter (λe=>!beq e.x 0)++a8 cs) /\
     (∀cm∈z,R6 hi c cm/\z6 cm):=by
  intro l;induction l with
  | nil=>intro cs _ _ _ ca;exact ⟨cs,rfl,Perm.refl _,ca⟩
  | cons e t ih=>
   intro cs r hl dm ca
   change ∃z,@rec (λ_=>O)
     (z3 true (A0 v j a1 m t) e cs [e] [] [])
     (A0 v j a1 m t cs) (beq e.x 0)=_/\_
   cases hx:beq e.x 0
   · simp only[hx,CE,CT,↓reduceIte,CB] at r ⊢;have ew:=hl e (by simp);obtain ⟨es,c1⟩:=ax e ew;have bs:((a8 cs++[e]++[]++a8 []).map (fun (u:XS)=>u.w.tt)).Nodup:=(by simp only[a8,CU,BR];rw[BM,BU] at r;have cx:(a8 cs).Sublist (t.filter (fun x=>!beq x.x 0)++a8 cs):=List.sublist_append_right _ _;have cb:=r.2.sublist (cx.map _);have a2:e.w.tt∉(a8 cs).map (fun (u:XS)=>u.w.tt):=fun hm=>r.1 ((cx.map _).subset hm);exact ((pAC (l₁:=a8 cs) (l₂:=[e])).map _).nodup_iff.2 (nodup_cons.2 ⟨a2,cb⟩));have e1:R6 hi c ⟨[e],[]⟩:=⟨fun x hx y hy=>by simp at hx hy;rw[hx,hy],by simp,by simp,fun x hx=>by simp at hx;rw[hx];exact c1,by simp⟩;have ch:z6 ⟨[e],[]⟩:=⟨fun _=>rfl,fun h0=>absurd rfl h0⟩
     obtain ⟨e4,f1,b0,ef⟩:=T0 ey (d0.2.1 rfl) true _ e es.1 c1 cs [e] [] [] bs
      (λu hu=>by simp only[a8,CU,BR,BJ,BW] at hu;rcases hu with h1|rfl;exact (ax u (dm u h1)).1.1;exact es.1)
      ca (by simp) e1 ch (by simp) (λx hx=>by simp at hx;rw[hx]) (by simp)
     have b1:(t.filter (λx=>!beq x.x 0)++a8 e4).Perm (e::(t.filter (λx=>!beq x.x 0)++a8 cs)):=(by have p1:(a8 e4).Perm (e::a8 cs):=b0.trans (by simpa only[a8,CU,BR,BX] using pAC (l₁:=a8 cs) (l₂:=[e]));exact (Perm.append_left _ p1).trans pMd)
     obtain ⟨z,eb,c5,ec⟩:=ih e4 ((b1.map _).nodup_iff.2 r) (λu hu=>hl u (by simp[hu]))
      (λu hu=>by have:=b0.subset hu;simp only[a8,CU,BR,BJ,BW] at this;rcases this with h1|rfl;exact dm u h1;exact ew) ef
     exact ⟨z,f1.trans eb,c5.trans b1,ec⟩
   {simp only[hx,CE,CS,AJ,↓reduceIte] at r ⊢;exact ih cs r (λu hu=>hl u (by simp[hu])) dm ca}
 have bh:((m.filter (λe=>!beq e.x 0)++a8 []).map (λe=>e.w.tt)).Nodup:=(by simp only[a8,CU,BR];exact eq.sublist (filter_sublist.map _));obtain ⟨z,cd,a0,cc⟩:=d2 m [] bh (λ_ h=>h) (by simp[a8]) (by simp);rw[cd] at h;change w5 m [] (λf3=>s9 z f3 [] (λe2 nt=>y4 v j a1 e2 nt 0 0 0 [] []))=true at h;rw[T9,J5] at h;set pr:=j9 z (h9 m []) [];obtain ⟨b2,c0,_⟩:=L9 z (h9 m []) [] (by simp);have q:(pr.1++a8 pr.2).Perm m:=(by refine b2.trans ?_;simp only[a8,CU,BR] at a0 ⊢;exact ((a0.append_right _).trans pAC).trans (R2 m))
 have e0:∀x∈P,∀rr (hr:rr<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
   x6 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->j.testBit (GS*rr+ci)=true:=λx d1 rr hr ci hc ea=>by
  obtain ⟨w,hw,rfl⟩:=c4 x d1;exact (n0 prom _).2 ⟨w,hw,b6 fy (c3 w hw) hr hc ea⟩
 have c2:d4 tm fm hi Pi 0 0 0:=d4.zero tm fm hi Pi;exact Q5 ey d0 fx fy e0 pr.2 0 0 0 0 [] [] (by simpa only[BR] using (q.map _).nodup_iff.2 eq) (λe he=>ax e (q.subset (mL _ he))) (by simp) (by simp) (λe he=>(ax e (q.subset (mR _ he))).1) (λcm f2=>((c0 cm f2).elim (cc cm) (λh0=>by simp at h0)).1) (λx f0 d1=>by obtain ⟨e,he,rfl⟩:=ex x f0 d1;exact ⟨e,by simpa only[BR] using q.mem_iff.2 he,rfl⟩) c2 (by simp) h
lemma M6{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{cb:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(q:KS tm fm S 2 f cb c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){cc c0 c1 c2:J XS}{c5 gs b0 y1 a1 gk bs y2 ca:ℕ}(j:gg tm fm S cb c Pi cc c5 c0 c1 gs b0 y1 a1 c2 gk bs y2 ca) :
  let z:=fM tm fm
  F5 z cc c5 c0 c1 b0 y1 a1 c2 bs y2 ca=true->False:=by
 intro z h;unfold F5 at h;simp only[b8,R1] at h;obtain ⟨_,eb,h6,e1,ex,f7,hcov1,hcov2⟩:=R0 q fy j;set r:=N6 (lor a1 c5) (lor (lor a1 c5) ca) b0 y1 bs y2 c1 c2 cc c0
 have h5:b3 b0 y1 (a1|||n9 r.f1)=true:=
  d8 q le_rfl j.fb λx e4 h8 ef t hr v hc b2=>(by have fr:c x=1:=(by omega);obtain ⟨e,he,rfl⟩:=hcov1 x e4 fr;rw[AB,AF];rw[BJ] at he;rcases he with h1|h2;{exact lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc b2))};{exact lR ((n0 r.f1 _).2 ⟨e,h2,b6 fy (j.hfr e (e1 e h2)).1.ws hr hc b2⟩)})
 have h4:b3 bs y2 ((a1|||n9 r.f1)|||(ca|||n9 r.f2))=true:=
  d8 q (by omega) j.fd λx e4 h8 ef t hr v hc b2=>(by have fr:c x=1\/c x=2:=(by omega);rw[AB,AB,AB,AF,AF,AF];rcases fr with h1|h2;{obtain ⟨e,he,rfl⟩:=hcov1 x e4 h1;rw[BJ] at he;rcases he with ha|hb;{exact lI (lI (j.hcov1 e ha _ (b6 fy (j.hc1 e ha).1.1.ws hr hc b2)))};{exact lI (lR ((n0 r.f1 _).2 ⟨e,hb,b6 fy (j.hfr e (e1 e hb)).1.ws hr hc b2⟩))}};{obtain ⟨e,he,rfl⟩:=hcov2 x e4 h2;rw[BJ] at he;rcases he with ha|hb;{exact lR (lI (j.hcov2 e ha _ (b6 fy (j.hc2 e ha).1.1.ws hr hc b2)))};{exact lR (lR ((n0 r.f2 _).2 ⟨e,hb,b6 fy (j.hfr e (ex e hb)).1.ws hr hc b2⟩))}})
 have fc:B2 r.d0 []=false:=r8 q (λu hu=>⟨(eb u hu).1.1,(eb u hu).2⟩) [] (by simp);rw[fc] at h;dsimp only at h;simp only[no,nl] at h;rw[h5] at h;dsimp only at h;rw[h4] at h;dsimp only at h;rw[r4,r4,r4] at h;set d1:=k7 r.d0 [];set es:=k7 c1 [];set eq:=k7 c2 [];have ey:∀u∈d1,b9 tm fm S cb u/\c u.w.tt=0:=λu hu=>eb u ((n4 r.d0 [] u hu).elim id (λh=>by simp at h));have f3:∀u∈es,b9 tm fm S cb u/\c u.w.tt=1:=λu hu=>j.hc1 u ((n4 c1 [] u hu).elim id (λh=>by simp at h));have f0:∀u∈eq,b9 tm fm S cb u/\c u.w.tt=2:=λu hu=>j.hc2 u ((n4 c2 [] u hu).elim id (λh=>by simp at h));set u0:=b5 d1 r.nfr (b5 d1 r.d0 z);set u1:=b5 es r.f1 (b5 es c1 z);set u2:=b5 eq r.f2 (b5 eq c2 z);have b1:∀b,u0.testBit b=true->z.testBit b=true:=λb hb=>c7 d1 r.d0 z b (c7 d1 r.nfr _ b hb)
 have e0:∀t (hr:t<(a5 tm).length) v (hc:v<(a5 fm).length),
   u0.testBit (GS*t+v)=true->∀y∈S,c y=0->¬cb y ((a5 tm)[t]'hr) ((a5 fm)[v]'hc):=by
  intro t hr v hc hu y bh hcy a2;obtain ⟨e,he,rfl⟩:=f7 y bh hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy ey r.d0 z t hr v hc (c7 d1 r.nfr _ _ hu) e h1 (eb e h1).1.1 hcy a2};{exact d7 q fx fy ey r.nfr _ t hr v hc hu e h2 (j.hfr e (h6 e h2)).1 hcy a2}
 have cs:∀t (hr:t<(a5 tm).length) v (hc:v<(a5 fm).length),
   u1.testBit (GS*t+v)=true->∀y∈S,c y=1->¬cb y ((a5 tm)[t]'hr) ((a5 fm)[v]'hc):=by
  intro t hr v hc hu y bh hcy a2;obtain ⟨e,he,rfl⟩:=hcov1 y bh hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy f3 c1 z t hr v hc (c7 es r.f1 _ _ hu) e h1 (j.hc1 e h1).1.1 hcy a2};{exact d7 q fx fy f3 r.f1 _ t hr v hc hu e h2 (j.hfr e (e1 e h2)).1 hcy a2}
 have dm:∀t (hr:t<(a5 tm).length) v (hc:v<(a5 fm).length),
   u2.testBit (GS*t+v)=true->∀y∈S,c y=2->¬cb y ((a5 tm)[t]'hr) ((a5 fm)[v]'hc):=by
  intro t hr v hc hu y bh hcy a2;obtain ⟨e,he,rfl⟩:=hcov2 y bh hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy f0 c2 z t hr v hc (c7 eq r.f2 _ _ hu) e h1 (j.hc2 e h1).1.1 hcy a2};{exact d7 q fx fy f0 r.f2 _ t hr v hc hu e h2 (j.hfr e (ex e h2)).1 hcy a2}
 have ea:(u0&&&u1)&&&u2=0:=by
  apply tE;intro b;rw[AA,AA,AD]
  cases h0:u0.testBit b;· simp
  cases h1:u1.testBit b;· simp
  cases h2:u2.testBit b;· simp
  exfalso;have c4:=b1 b h0;rw[A6 fy b,AE,CL,CL] at c4;have ax:GS*(b/GS)+b %GS=b:=nDM b GS;have d2:TF tm fm ((a5 tm)[b/GS]) ((a5 fm)[b %GS]):=⟨((b7 tm _).1 (gM c4.1)).2,((b7 fm _).1 (gM c4.2)).2⟩;obtain ⟨a0,m⟩:=q.own _ _ d2;have ew:=q.lab _ a0
  have:c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=0\/c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=1\/c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=2:=(by omega)
  rcases this with hd|hc1|hc2;{exact e0 (b/GS) c4.1 (b %GS) c4.2 (by rwa[ax]) _ a0 hd m};{exact cs (b/GS) c4.1 (b %GS) c4.2 (by rwa[ax]) _ a0 hc1 m};{exact dm (b/GS) c4.1 (b %GS) c4.2 (by rwa[ax]) _ a0 hc2 m}
 have e2:beq ((u0&&&u1)&&&u2) 0=true:=(by rw[ea];rfl);rw[e2] at h;dsimp only at h
 have cm:d4 tm fm 1 Pi (gs|||(a9 (u0&&&u2) %GAllY)) (b0|||a9 (u0&&&u2)) (y1|||e5 (u0&&&u2)):=
  j.fb.or_mask fx fy (λb hb=>b1 b (by rw[AA,AE] at hb;exact hb.1))
   λt hr v hc hb=>by
    rw[AA,AE] at hb;have d2:TF tm fm ((a5 tm)[t]) ((a5 fm)[v]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨a0,m⟩:=q.own _ _ d2;have ew:=q.lab _ a0
    have ft:c (f ((a5 tm)[t]) ((a5 fm)[v]))=1:=by
     have:c (f ((a5 tm)[t]) ((a5 fm)[v]))=0\/c (f ((a5 tm)[t]) ((a5 fm)[v]))=1\/c (f ((a5 tm)[t]) ((a5 fm)[v]))=2:=(by omega)
     rcases this with h0|h1|h2;{exact absurd m (e0 t hr v hc hb.1 _ a0 h0)};{exact h1};{exact absurd m (dm t hr v hc hb.2 _ a0 h2)}
    exact ft▸q.s2 _ a0 (by omega) _ _ m
 have gc:((b0|||a9 (u0&&&u2))*(y1|||e5 (u0&&&u2)))&&&u1=0:=by
  apply tE;intro b;rw[AA,AD]
  cases h2:u1.testBit b;· simp
  cases h1:((b0|||a9 (u0&&&u2))*(y1|||e5 (u0&&&u2))).testBit b;· simp
  exfalso;rw[cm.hxs,(c9 _ _ (a3 tm) cm.hy_lt).2] at h1;simp only[AE,CL] at h1;obtain ⟨cd,f1,fn⟩:=cm.hx (b/GS) h1.1.2;obtain ⟨cx,t1,ff⟩:=cm.hy (b %GS) h1.2;obtain ⟨y,bh,h7,ec,c3⟩:=q.s3 1 _ _ (by omega) (q.fq 1 _ _ _ _ fn ff);have ax:GS*(b/GS)+b %GS=b:=nDM b GS;exact cs (b/GS) cd (b %GS) cx (by rwa[ax]) y bh (by omega) c3
 have e3:@rec (λ_=>O) (Bool.not (beq ((mul (b0|||a9 (u0&&&u2)) (y1|||e5 (u0&&&u2)))&&&u1) 0)) false (beq (b0|||a9 (u0&&&u2)) 0)=false:=by
  cases fa:beq (b0|||a9 (u0&&&u2)) 0<;>simp only[fa]
  change Bool.not (beq (((b0|||a9 (u0&&&u2))*(y1|||e5 (u0&&&u2)))&&&u1) 0)=false;rw[gc];rfl
 rw[e3] at h;dsimp only at h
 have ch:d4 tm fm 2 Pi (gk|||(a9 (u0&&&u1) %GAllY)) (bs|||a9 (u0&&&u1)) (y2|||e5 (u0&&&u1)):=
  j.fd.or_mask fx fy (λb hb=>b1 b (by rw[AA,AE] at hb;exact hb.1))
   λt hr v hc hb=>by
    rw[AA,AE] at hb;have d2:TF tm fm ((a5 tm)[t]) ((a5 fm)[v]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨a0,m⟩:=q.own _ _ d2;have ew:=q.lab _ a0
    have ft:c (f ((a5 tm)[t]) ((a5 fm)[v]))=2:=by
     have:c (f ((a5 tm)[t]) ((a5 fm)[v]))=0\/c (f ((a5 tm)[t]) ((a5 fm)[v]))=1\/c (f ((a5 tm)[t]) ((a5 fm)[v]))=2:=(by omega)
     rcases this with h0|h1|h2;{exact absurd m (e0 t hr v hc hb.1 _ a0 h0)};{exact absurd m (cs t hr v hc hb.2 _ a0 h1)};{exact h2}
    exact ft▸q.s2 _ a0 (by omega) _ _ m
 have g0:((bs|||a9 (u0&&&u1))*(y2|||e5 (u0&&&u1)))&&&(u1&&&u2)=0:=by
  apply tE;intro b;rw[AA,AA,AD]
  cases hg:u1.testBit b;· simp
  cases hf:u2.testBit b;· simp
  cases h1:((bs|||a9 (u0&&&u1))*(y2|||e5 (u0&&&u1))).testBit b;· simp
  exfalso;rw[ch.hxs,(c9 _ _ (a3 tm) ch.hy_lt).2] at h1;simp only[AE,CL] at h1;obtain ⟨cd,f1,fn⟩:=ch.hx (b/GS) h1.1.2;obtain ⟨cx,t1,ff⟩:=ch.hy (b %GS) h1.2;obtain ⟨y,bh,h7,ec,c3⟩:=q.s3 2 _ _ (by omega) (q.fq 2 _ _ _ _ fn ff);have ax:GS*(b/GS)+b %GS=b:=nDM b GS
  have:c y=1\/c y=2:=(by omega)
  rcases this with hcy|hcy;{exact cs (b/GS) cd (b %GS) cx (by rwa[ax]) y bh hcy c3};{exact dm (b/GS) cd (b %GS) cx (by rwa[ax]) y bh hcy c3}
 cases fa:beq (bs|||a9 (u0&&&u1)) 0<;>simp only[fa] at h
 {change Bool.not (beq (((bs|||a9 (u0&&&u1))*(y2|||e5 (u0&&&u1)))&&&(u1&&&u2)) 0)=true at h;rw[g0] at h;exact bN h};{exact bN h}
lemma Y5{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{cm:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(ca:KS tm fm S 2 f cm c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){m:J XS}{v:ℕ}(fr:∀e∈m,b9 tm fm S cm e)(fg:∀e∈m,∀k,e.w.sp.testBit k=true->v.testBit k=true)(cx:J (XS×ℕ))(g0:cq v cx) :
  let bs:=fM tm fm
  ∀ c0 z es a1 y1 j c2 eq r y2 covC2,
    ((m++c0++z++c2++cx.map fst).map (λe=>e.w.tt)).Nodup ->
    (∀e∈c0,b9 tm fm S cm e/\c e.w.tt=0) ->
    (∀e∈z,b9 tm fm S cm e/\c e.w.tt=1) ->
    (∀e∈c2,b9 tm fm S cm e/\c e.w.tt=2) ->
    (∀p∈cx,b9 tm fm S cm p.1) ->
    (∀x∈S,∃e∈c0++z++c2++m++cx.map fst,e.w.tt=x) ->
    d4 tm fm 1 Pi es a1 y1 ->
    (∀e∈z,∀k,e.w.sp.testBit k=true->j.testBit k=true) ->
    d4 tm fm 2 Pi eq r y2 ->
    (∀e∈c2,∀k,e.w.sp.testBit k=true->covC2.testBit k=true) ->
    z8 bs m v cx c0 z a1 y1 j c2 r y2 covC2=true->False:=by
 intro bs
 induction cx with
 | nil=>
  intro c0 z es a1 y1 j c2 eq r y2 covC2 ex c5 cs cd _ bh ew fh e4 fj h;simp only[BN,BR] at ex
  exact M6 ca fx fy
    ⟨ex,fr,c5,cs,cd,λx a0=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BN,BR,BJ] at he ⊢
      exact ⟨e,by tauto,rfl⟩,
     ew,e4,fg,fh,fj⟩ h
 | cons p t ih=>
  intro c0 z es a1 y1 j c2 eq r y2 covC2 ex c5 cs cd ey bh ew fh e4 fj h;obtain ⟨ax,ec⟩:=g0;have d1:=ey p (by simp);have h5:=ca.lab p.1.w.tt d1.1.mem
  have e0:∀(d2:J XS) (cov1':ℕ),(∀e∈d2,b9 tm fm S cm e/\c e.w.tt=1)->(∀e∈d2,∀b,e.w.sp.testBit b=true->cov1'.testBit b=true)->(∀x∈S,c x=1->∃e∈d2++m++t.map fst,e.w.tt=x)->∀x∈S,1≤c x->c x≤1->∀rr (hr:rr<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
        x6 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->(cov1'|||p.2).testBit (GS*rr+ci)=true:=by
    intro d2 cov1' ch c3 cb x a0 h1 gc rr hr ci hc c4;obtain ⟨e,he,rfl⟩:=cb x a0 (by omega);rw[AB,AF];simp only[BJ,BL] at he;rcases he with (f0|h2')|⟨q,hq,rfl⟩;{exact lI (c3 e f0 _ (b6 fy (ch e f0).1.1.ws hr hc c4))};{exact lR ((ax _).2 (lI (fg e h2' _ (b6 fy (fr e h2').1.ws hr hc c4))))};{exact lR ((ax _).2 (lR ((n0 _ _).2 ⟨q.1,mM hq,b6 fy (ey q (by simp[hq])).1.ws hr hc c4⟩)))}
  have cc:∀(d2 f3:J XS) (cov1' cov2':ℕ),(∀e∈d2,b9 tm fm S cm e/\c e.w.tt=1)->(∀e∈f3,b9 tm fm S cm e/\c e.w.tt=2)->(∀e∈d2,∀b,e.w.sp.testBit b=true->cov1'.testBit b=true)->(∀e∈f3,∀b,e.w.sp.testBit b=true->cov2'.testBit b=true)->(∀x∈S,(c x=1\/c x=2)->∃e∈d2++f3++m++t.map fst,e.w.tt=x)->∀x∈S,1≤c x->c x≤2->∀rr (hr:rr<(a5 tm).length),∀ci (hc:ci<(a5 fm).length),
        x6 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->((cov1'|||p.2)|||cov2').testBit (GS*rr+ci)=true:=by
    intro d2 f3 cov1' cov2' ch ef c3 d0 a2 x a0 h1 gc rr hr ci hc c4;obtain ⟨e,he,rfl⟩:=a2 x a0 (by omega);rw[AB,AB,AF,AF];simp only[BJ,BL] at he;rcases he with ((f0|h2')|h3')|⟨q,hq,rfl⟩;{exact lI (lI (c3 e f0 _ (b6 fy (ch e f0).1.1.ws hr hc c4)))};{exact lR (d0 e h2' _ (b6 fy (ef e h2').1.1.ws hr hc c4))};{exact lI (lR ((ax _).2 (lI (fg e h3' _ (b6 fy (fr e h3').1.ws hr hc c4)))))};{exact lI (lR ((ax _).2 (lR ((n0 _ _).2 ⟨q.1,mM hq,b6 fy (ey q (by simp[hq])).1.ws hr hc c4⟩))))}
  have f1:z8 bs m v (p::t) c0 z a1 y1 j c2 r y2 covC2=true->(e7 p.1 c0=true\/b3 a1 y1 (j|||p.2)=false\/b3 r y2 ((j|||p.2)|||covC2)=false\/z8 bs m v t (p.1::c0) z a1 y1 j c2 r y2 covC2=true)/\(e7 p.1 z=true\/b3 (a1|||p.1.xs) (y1|||p.1.y) ((j|||p.1.w.sp)|||p.2)=false\/b3 r y2 (((j|||p.1.w.sp)|||p.2)|||covC2)=false\/z8 bs m v t c0 (p.1::z) (a1|||p.1.xs) (y1|||p.1.y) (j|||p.1.w.sp) c2 r y2 covC2=true)/\(e7 p.1 c2=true\/b3 (r|||p.1.xs) (y2|||p.1.y) (j|||((covC2|||p.1.w.sp)|||p.2))=false \/
        z8 bs m v t c0 z a1 y1 j (p.1::c2) (r|||p.1.xs) (y2|||p.1.y) (covC2|||p.1.w.sp)=true):=by
    intro hh
    set b0:=@rec (λ_=>O)
      (st (lor j p.2) λe3=>@rec (λ_=>O) true (st (lor e3 covC2) λe2=>@rec (λ_=>O) true (z8 bs m v t (p.1::c0) z a1 y1 j c2 r y2 covC2) (b3 r y2 e2)) (b3 a1 y1 e3)) true (e7 p.1 c0)
    set b1:=@rec (λ_=>O)
      (st (lor a1 p.1.xs) λnx1=>st (lor y1 p.1.y) λny1=>st (lor j p.1.w.sp) λnc1=>st (lor nc1 p.2) λe3=>@rec (λ_=>O) true (st (lor e3 covC2) λe2=>@rec (λ_=>O) true (z8 bs m v t c0 (p.1::z) nx1 ny1 nc1 c2 r y2 covC2) (b3 r y2 e2)) (b3 nx1 ny1 e3)) true (e7 p.1 z)
    set b2:=@rec (λ_=>O)
      (st (lor r p.1.xs) λnx2=>st (lor y2 p.1.y) λny2=>st (lor covC2 p.1.w.sp) λnc2=>st (lor j (lor nc2 p.2)) λe2=>@rec (λ_=>O) true (z8 bs m v t c0 z a1 y1 j (p.1::c2) nx2 ny2 nc2) (b3 nx2 ny2 e2)) true (e7 p.1 c2)
    have fn:z8 bs m v (p::t) c0 z a1 y1 j c2 r y2 covC2 = @rec (λ_=>O) false (@rec (λ_=>O) false b2 b1) b0:=rfl;rw[fn] at hh;cases eb:b0;{rw[eb] at hh;exact bN hh};{rw[eb] at hh;dsimp only at hh;cases ea:b1;{rw[ea] at hh;exact bN hh};{rw[ea] at hh;dsimp only at hh;refine ⟨?_,?_,?_⟩;{dsimp only[b0] at eb;cases h0:e7 p.1 c0;{simp only[h0,b8,no] at eb;cases h1:b3 a1 y1 (j|||p.2);{exact lR (lI rfl)};{simp only[h1,b8,no] at eb;cases h2:b3 r y2 ((j|||p.2)|||covC2);{exact lR (lR (lI rfl))};{simp only[h2] at eb;exact lR (lR (lR eb))}}};{exact lI rfl}};{dsimp only[b1] at ea;cases h0:e7 p.1 z;{simp only[h0,b8,no] at ea;cases h1:b3 (a1|||p.1.xs) (y1|||p.1.y) ((j|||p.1.w.sp)|||p.2);{exact lR (lI rfl)};{simp only[h1,b8,no] at ea;cases h2:b3 r y2 (((j|||p.1.w.sp)|||p.2)|||covC2);{exact lR (lR (lI rfl))};{simp only[h2] at ea;exact lR (lR (lR ea))}}};{exact lI rfl}};{dsimp only[b2] at hh;cases h0:e7 p.1 c2;{simp only[h0,b8,no] at hh;cases h1:b3 (r|||p.1.xs) (y2|||p.1.y) (j|||((covC2|||p.1.w.sp)|||p.2));{exact lR (lI rfl)};{simp only[h1] at hh;exact lR (lR hh)}};{exact lI rfl}}}}
  obtain ⟨h4,gs,gk⟩:=f1 h;have e1:c p.1.w.tt=0\/c p.1.w.tt=1\/c p.1.w.tt=2:=(by omega);rcases e1 with ff|hcp1|hcp2
  · have cb:∀ x∈S,c x=1->∃ e∈z++m++t.map fst,e.w.tt=x:=fun x a0 f2=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      . have:=(c5 e h0).2;omega
      {exact ⟨e,lI (lI h1),rfl⟩}
      . have:=(cd e h2).2;omega
      {exact ⟨e,lI (lR hf),rfl⟩};{omega};{exact ⟨e,lR ht,rfl⟩}
    have a2:∀x∈S,(c x=1\/c x=2)->∃e∈z++c2++m++t.map fst,e.w.tt=x:=λx a0 f2=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      . have:=(c5 e h0).2;omega
      {exact ⟨e,lI (lI (lI h1)),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{omega};{exact ⟨e,lR ht,rfl⟩}
    rcases h4 with hh|hr1f|hr2f|hrec;{rw[s0 ca d1.1 ff (λu hu=>⟨(c5 u hu).1.1,(c5 u hu).2⟩)] at hh;exact bN hh};{rw[d8 ca (by omega) ew (e0 z j cs fh cb)] at hr1f;exact bN hr1f};{rw[d8 ca (by omega) e4 (cc z c2 j covC2 cs cd fh fj a2)] at hr2f;exact bN hr2f}
    · have dm:((m++(p.1 :: c0)++z++c2++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++(p.1::c0)++z++c2++t.map fst).Perm (m++c0++z++c2++(p::t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=c0++z++c2);have q2:=Perm.append_left m (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 ex
      exact ih ec (p.1::c0) z es a1 y1 j c2 eq r y2 covC2 dm (λe he=>by rcases mC1 he with rfl|he;exact ⟨d1,ff⟩;exact c5 e he) cs cd (λq hq=>ey q (by simp[hq]))
        (λx a0=>by
         obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI (lR h0)))),rfl⟩};{exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lI (lI rfl)))),rfl⟩}
         . exact ⟨e,lR ht,rfl⟩)
        ew fh e4 fj hrec
  · have ch:∀ e∈p.1 :: z,b9 tm fm S cm e/\c e.w.tt=1:=fun e he=>by rcases mC1 he with rfl|he;exact ⟨d1,hcp1⟩;exact cs e he
    have c3:∀e∈p.1::z,∀b,e.w.sp.testBit b=true->(j|||p.1.w.sp).testBit b=true:=λe he b hb=>(by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fh e he b hb))
    have cb:∀x∈S,c x=1->∃e∈(p.1::z)++m++t.map fst,e.w.tt=x:=λx a0 f2=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      . have:=(c5 e h0).2;omega
      {exact ⟨e,lI (lI (lR h1)),rfl⟩}
      . have:=(cd e h2).2;omega
      {exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI rfl)),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have a2:∀x∈S,(c x=1\/c x=2)->∃e∈(p.1::z)++c2++m++t.map fst,e.w.tt=x:=λx a0 f2=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      . have:=(c5 e h0).2;omega
      {exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lI rfl))),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have fc:=ew.or_wire ca (by omega) fy d1 hcp1;rcases gs with hh|hr1f|hr2f|hrec;{rw[s0 ca d1.1 hcp1 (λu hu=>⟨(cs u hu).1.1,(cs u hu).2⟩)] at hh;exact bN hh};{rw[d8 ca (by omega) fc (e0 (p.1::z) (j|||p.1.w.sp) ch c3 cb)] at hr1f;exact bN hr1f};{rw[d8 ca (by omega) e4 (cc (p.1::z) c2 (j|||p.1.w.sp) covC2 ch cd c3 fj a2)] at hr2f;exact bN hr2f}
    · have dm:((m++c0++(p.1 :: z)++c2++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++c0++(p.1::z)++c2++t.map fst).Perm (m++c0++z++c2++(p::t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=z++c2);have q2:=Perm.append_left (m++c0) (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 ex
      exact ih ec c0 (p.1::z) (es|||p.1.x) (a1|||p.1.xs) (y1|||p.1.y) (j|||p.1.w.sp) c2 eq r y2 covC2 dm c5 ch cd (λq hq=>ey q (by simp[hq]))
        (λx a0=>by
         obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI h0))),rfl⟩};{exact ⟨e,lI (lI (lI (lR (lR h1)))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lR (lI rfl)))),rfl⟩}
         . exact ⟨e,lR ht,rfl⟩)
        fc c3 e4 fj hrec
  · have ef:∀ e∈p.1 :: c2,b9 tm fm S cm e/\c e.w.tt=2:=fun e he=>by rcases mC1 he with rfl|he;exact ⟨d1,hcp2⟩;exact cd e he
    have d0:∀e∈p.1::c2,∀b,e.w.sp.testBit b=true->(covC2|||p.1.w.sp).testBit b=true:=λe he b hb=>(by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fj e he b hb))
    have a2:∀x∈S,(c x=1\/c x=2)->∃e∈z++(p.1::c2)++m++t.map fst,e.w.tt=x:=λx a0 f2=>by
      obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      . have:=(c5 e h0).2;omega
      {exact ⟨e,lI (lI (lI h1)),rfl⟩};{exact ⟨e,lI (lI (lR (lR h2))),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lR (lI rfl))),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have fa:=e4.or_wire ca (by omega) fy d1 hcp2;rcases gk with hh|hr2f|hrec;{rw[s0 ca d1.1 hcp2 (λu hu=>⟨(cd u hu).1.1,(cd u hu).2⟩)] at hh;exact bN hh}
    · have ft:j|||((covC2|||p.1.w.sp)|||p.2)=(j|||p.2)|||(covC2|||p.1.w.sp):=by
        rw[Nat.or_comm (covC2|||p.1.w.sp) p.2,<- AW]
      rw[ft,d8 ca (by omega) fa (cc z (p.1::c2) j (covC2|||p.1.w.sp) cs ef fh d0 a2)] at hr2f;exact bN hr2f
    · have dm:((m++c0++z++(p.1 :: c2)++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++c0++z++(p.1::c2)++t.map fst).Perm (m++c0++z++c2++(p::t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=c2);have q2:=Perm.append_left (m++c0++z) (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 ex
      exact ih ec c0 z es a1 y1 j (p.1::c2) (eq|||p.1.x) (r|||p.1.xs) (y2|||p.1.y) (covC2|||p.1.w.sp) dm c5 cs ef (λq hq=>ey q (by simp[hq]))
        (λx a0=>by
         obtain ⟨e,he,rfl⟩:=bh x a0;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI h0))),rfl⟩};{exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR (lR h2))),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lR (lI rfl))),rfl⟩}
         . exact ⟨e,lR ht,rfl⟩)
        ew fh fa d0 hrec
lemma M7{tm fm:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{bh:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(b2:KS tm fm S 2 f bh c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){xs:J XS}(a2:(xs.map (λe=>e.w.tt)).Nodup)(a1:∀e∈xs,b9 tm fm S bh e)(b0:∀x∈S,∃e∈xs,e.w.tt=x) :
   let a0:=fM tm fm
   v3 a0 xs=true->False:=by
 intro a0 h;unfold v3 at h;cases ax:bf xs
 · simp only[ax] at h;obtain ⟨js,q,t,j⟩:=H8 xs xs _;rw[t,b8] at h;obtain ⟨z,_,r,m,_,b1⟩:=U6 (n9 q) js _;rw[r] at h;have v:((q++([]:J XS)++([]:J XS)++([]:J XS)++z.map fst).map (fun e=>e.w.tt)).Nodup:=(by simp only[BR,m];exact ((List.perm_append_comm.trans j).map _).nodup_iff.2 a2)
   exact Y5 b2 fx fy (λe he=>a1 e (j.subset (mR _ he))) (λe he b hb=>(n0 q b).2 ⟨e,he,hb⟩) z b1 [] [] 0 0 0 0 [] 0 0 0 0 v (by simp) (by simp) (by simp) (λp hp=>a1 p.1 (j.subset (mL _ (m▸mM hp))))
    (λx bs=>by
     obtain ⟨e,he,rfl⟩:=b0 x bs
     have:=j.mem_iff.2 he;rw[BJ] at this
     simp only[CA,BJ,m]
     exact ⟨e,this.elim lR lI,rfl⟩)
    (d4.zero tm fm 1 Pi) (by simp) (d4.zero tm fm 2 Pi) (by simp) h
 {exact be b2 a2 (λe he=>(a1 e he).1) ax}
lemma D8 {m v e n:ℕ} {x:J XS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {F:ℕ->ℕ->ℕ->ℕ->J ℕ->O} (hF:∀y v1 v2 r q,F y v1 v2 r q=true->∃c' w',ret c' w'=true)
   (h:B1 m v e n x cur ws ret F=true):∃c' w',ret c' w'=true:=by
 unfold B1 at h;cases h0:beq n e<;>simp only[h0] at h
 · cases h1:beq (add n 1) e<;>simp only[h1] at h
   · cases h2:beq (add n 2) e<;>simp only[h2] at h
     {exact hF 0 1 1 cur ws h}
     · obtain ⟨kill,r,q,j⟩:=p6 h;cases kill;{dsimp only at j;exact hF 0 1 1 r q j}
       · dsimp only at j;cases t:v3 m x<;>simp only[t] at j
         {exact bN j};{exact ⟨r,q,j⟩}
   · obtain ⟨kill,r,q,j⟩:=p6 h;cases kill;{dsimp only at j;rcases U3 _ (ret r q) x [] j with z|⟨v1,v2,a0⟩;{exact ⟨r,q,z⟩};{exact hF _ v1 v2 r q a0}}
     · dsimp only at j;cases t:A1 m v [] x<;>simp only[t] at j
       {exact bN j};{exact ⟨r,q,j⟩}
 · cases hr:an x []<;>simp only[hr] at h
   · obtain ⟨kill,r,q,j⟩:=p6 h;cases kill;{dsimp only at j;exact hF 0 1 1 r q j}
     · dsimp only at j;cases t:z9 m 0 v x<;>simp only[t] at j
       {exact bN j};{exact ⟨r,q,j⟩}
   {exact ⟨cur,ws,h⟩}
lemma C1{tm fm e n j a0:ℕ}{S:I ℕ}{f:ℕ->ℕ->ℕ}{a1:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(m:KS tm fm S j f a1 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC)(hj:j+n≤e){xs:J XS}(a2:(xs.map (λa=>a.w.tt)).Nodup)(z:∀a∈xs,b9 tm fm S a1 a)(ax:∀x∈S,∃a∈xs,a.w.tt=x){cur:ℕ}{ws:J ℕ}{ret:ℕ->J ℕ->O}{F:ℕ->ℕ->ℕ->ℕ->J ℕ->O}(hF:∀y v1 v2 c1 w1,(y=0\/(y=1/\n+1=e/\∀u,∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true))->(∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)->F y v1 v2 c1 w1=true->False) :
   let v:=fM tm fm
   B1 v a0 e n xs cur ws ret F=true->False:=by
 intro v h;unfold B1 at h;cases h0:beq n e
 · simp only[h0] at h;cases h1:beq (add n 1) e
   · simp only[h1] at h;cases h2:beq (add n 2) e;{simp only[h2] at h;exact hF 0 1 1 cur ws (lI rfl) (fun u hu=>by simp[g1] at hu) h}
     · simp only[h2] at h;have cc:n+2=e:=qE h2;have c3:j≤2:=(by omega);have b2:KS tm fm S 2 f a1 c Pi:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) c3⟩;obtain ⟨kill,c1,w1,q⟩:=p6 h;cases kill;{exact hF 0 1 1 c1 w1 (lI rfl) (fun u hu=>by simp[g1] at hu) q}
       · cases r:v3 v xs<;>simp only[r] at q
         {exact bN q};{exact M7 b2 fx fy a2 z ax r}
   · simp only[h1] at h;have c2:n+1=e:=qE h1;have c4:j≤1:=(by omega);have t:KS tm fm S 1 f a1 c Pi:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) c4⟩;obtain ⟨kill,c1,w1,q⟩:=p6 h;cases kill
     · obtain ⟨v1,v2,ca,c0,bh⟩:=R3 t a2 (fun a ha=>(z a ha).1)
         (λv1 v2=>F (@rec (λ_=>ℕ) 0 1 (beq v1 0)) v1 v2 c1 w1) (ret c1 w1)
       rw[ca] at q;refine hF (@rec (λ_=>ℕ) 0 1 (beq v1 0)) v1 v2 c1 w1 ?_ bh q;cases bs:beq v1 0;{exact lI rfl};{exact lR ⟨rfl,c2,c0 (qE bs)⟩}
     · cases r:A1 v a0 [] xs<;>simp only[r] at q
       {exact bN q}
       · have b0:s7 tm fm S ∅ true 1 f a1 c Pi:=
          ⟨t,λ_=>le_rfl,λx hx _=>by have:=t.lab x hx;rcases Nat.eq_zero_or_pos (c x) with h0|hpos;exact lI h0;exact lR ⟨rfl,by omega⟩⟩
         exact J2 t b0 fx fy (by simp) (by simp) a2 (λa ha=>⟨z a ha,by have:=t.lab a.w.tt (z a ha).1.mem;omega⟩) (λx hx _=>ax x hx) r
 · simp only[h0] at h;have cb:n=e:=qE h0;have c5:j=0:=(by omega);subst c5;rw[am m a2 (fun a ha=>(z a ha).1) [] (by simp) (by simp)] at h;dsimp only at h;obtain ⟨kill,c1,w1,q⟩:=p6 h;cases kill;{exact hF 0 1 1 c1 w1 (lI rfl) (fun u hu=>by simp[g1] at hu) q}
   · cases r:z9 v 0 a0 xs<;>simp only[r] at q
     {exact bN q}
     · have b1:s7 tm fm S ∅ false 0 f a1 c Pi:=
         ⟨m,λh=>bN h,λx hx _=>lI (Nat.le_zero.1 (m.lab x hx))⟩
       exact J1 m b1 fx fy (by simp) a0 xs a2 (λa ha=>⟨z a ha,Nat.le_zero.1 (m.lab a.w.tt (z a ha).1.mem)⟩) (λx hx _=>ax x hx) r
def er(n x:ℕ):Prop:=∀i,x.testBit i=true->i %4=0/\i/4<n
lemma gr{n x:ℕ}(h:er n x):x=pk n (λj=>(x.testBit (4*j)).toNat):=by
 apply tE;intro i;rw[m6 (λj _=>by cases x.testBit (4*j)<;>simp)]
 cases c:x.testBit i with
 | true=>obtain ⟨e,m⟩:=h i c;rw[iL m,show 4*(i/4)=i by omega,c];simp[e]
 | false=>
  split_ifs with m
  · cases e:i %4 with
    | zero=>rw[show 4*(i/4)=i by omega,c];rfl
    | succ k=>cases x.testBit (4*(i/4))<;>simp only[Bool.toNat_false,Bool.toNat_true,AD];· symm;rw[Bool.eq_false_iff];intro h1;rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at h1;omega
  {rfl}
lemma ct(n:ℕ):pk n (λ_=>0)=0:=by
 induction n with|zero=>rfl|succ n ih=>simp[pk,ih]
def fl(w:WS)(j:ℕ):ℕ:=(w.c.testBit (4*j)).toNat
lemma bm(w:WS)(j:ℕ):fl w j≤1:=by unfold fl;cases w.c.testBit (4*j)<;>simp
def cnt(v:J WS)(j:ℕ):ℕ:=(v.map (λw=>fl w j)).sum
lemma r6(w:WS)(v:J WS)(j:ℕ):cnt (w::v) j=fl w j+cnt v j:=by simp[cnt]
lemma Q1{v c:J WS}(h:v.Perm c)(j:ℕ):cnt v j=cnt c j:=(h.map _).sum_eq
lemma ez{v:J WS}{a c:WS}(t:a∈v)(r:c∈v)(m:a.tt≠c.tt)(j:ℕ) :
  fl a j+fl c j≤cnt v j:=by
 classical
 have h:c≠a:=λe=>m (by rw[e]);have q:c∈v.erase a:=(List.mem_erase_of_ne h).2 r;have e:=((List.perm_cons_erase t).trans ((List.perm_cons_erase q).cons a)).map (λw=>fl w j) |>.sum_eq;change cnt v j=fl a j+(fl c j+_) at e;omega
lemma n6{m u n:ℕ}(q:m<2^NCELLS) :
   beq (land (a4 (a3 m) u) (a4 (a3 m) n)) 0=true↔u&&&(m&&&n)=0:=by
 rw[nl,AT,b4];constructor
 · intro h;apply tE;intro i;rw[AA,AA,AD];by_cases c:m.testBit i=true;{have t:i∈a5 m:=(b7 m i).2 ⟨g2 q c,c⟩;obtain ⟨r,e,rfl⟩:=mem_iff_getElem.1 t;have hb:=congrArg (fun x=>x.testBit r) h;rw[AA,AD,d3,d3,dif_pos e,dif_pos e] at hb;cases v:u.testBit ((a5 m)[r])<;>cases w:n.testBit ((a5 m)[r])<;>simp_all}
   {cases j:m.testBit i<;>simp_all}
 {intro h;apply tE;intro r;rw[AA,AD,d3,d3];split_ifs with e;{have c:=((b7 m _).1 (gM e)).2;have hb:=congrArg (λx=>x.testBit ((a5 m)[r])) h;rw[AA,AA,AD,c,AN] at hb;exact hb};{simp}}
lemma t5{fm u n:ℕ}(c:fm<2^NCELLS) : beq (land (a4 (a3 fm) (fm^^^(u&&&fm))) (a4 (a3 fm) n)) 0=true ↔
  u&&&(fm&&&n)=fm&&&n:=by
 rw[n6 c];constructor;{intro h;apply tE;intro i;have hb:=congrArg (λx=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
 {intro h;apply tE;intro i;have hb:=congrArg (λx=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
lemma X3(c e:J ℕ)(tc f:ℕ)(P:J ℕ) : ∀s,n5 tc f (a7 c e P (16^s)) =
   16^s*pk P.length (λj=>x2 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 induction P with
 | nil=>intro s;simp[n5,a7,pk]
 | cons p ps ih=>
  intro s;have h:shiftLeft (16^s) 4=16^(s+1):=(by rw[gq,CN,BE];rfl)
  change @rec (λ_=>ℕ)
   (@rec (λ_=>ℕ) (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (add (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s)) (beq (land f (a4 e p)) 0))
   (add (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s))
   (beq (land tc (a4 c p)) 0)=_
  rw[h,ih (s+1)];simp only[CC,pk,List.getD_cons_zero,List.getD_cons_succ,BE];cases beq (land tc (a4 c p)) 0<;>cases beq (land f (a4 e p)) 0<;>simp[x2]<;>ring
lemma H4(c e:J ℕ)(tc f:ℕ)(P:J ℕ) : n5 tc f (a7 c e P 1) =
  pk P.length (λj=>x2 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 simpa using X3 c e tc f P 0
def d6(h:O)(j uf r q m:ℕ)(P:J J0):ℕ->ℕ->ℕ×ℕ:=
 List.rec (motive:=λ_=>ℕ->ℕ->ℕ×ℕ) Prod.mk
  (λe _ c gc fm=>
   let ptm:=e.ptm;let pfm:=e.pfm;let w:=e.w
   @rec (λ_=>ℕ×ℕ)
    (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ)
      (let dm:=@rec (λ_=>ℕ) pfm ptm h
       @rec (λ_=>ℕ×ℕ)
        (@rec (λ_=>ℕ×ℕ) (c gc fm) (c gc (add fm w)) (beq (land q dm) 0))
        (c gc (add fm w))
        (beq (land r dm) 0))
      (c gc (add fm w))
      (Bool.not (beq (land m w) 0)))
     (c (add gc w) (add fm w))
     (beq (land uf pfm) 0))
    (c (add gc w) (add fm w))
    (beq (land j ptm) 0))
  P
lemma K8(c uf m j h:ℕ)(P:J J0)(k:ℕ->ℕ->O) : ∀gc fm,A8 c uf m j h P k gc fm =
   let q:=d6 false c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil=>intro gc fm;rfl
 | cons e t ih=>
  intro gc fm;cases e with|mk ptm pfm w=>
  dsimp only[A8,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases v:beq (land m pfm) 0 <;>
  cases r:beq (land j pfm) 0 <;>
  simp only[h1,h2,h3,v,r,CT,CS]<;>exact ih _ _
lemma M5(c uf m j h:ℕ)(P:J J0)(k:ℕ->ℕ->O) : ∀gc fm,D5 c uf m j h P k gc fm =
   let q:=d6 true c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil=>intro gc fm;rfl
 | cons e t ih=>
  intro gc fm;cases e with|mk ptm pfm w=>
  dsimp only[D5,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases v:beq (land m ptm) 0 <;>
  cases r:beq (land j ptm) 0 <;>
  simp only[h1,h2,h3,v,r,CT,CS]<;>exact ih _ _
lemma U0(c e:J ℕ)(h:O)(m uf t r q:ℕ)(P:J ℕ) : ∀s gc fm,
   let z:=d6 h m uf t r q (a7 c e P (16^s)) gc fm
   z.1=gc+16^s*pk P.length (λj=>x2 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
   z.2=fm+16^s*pk P.length (λj=>
    let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (λ_=>ℕ) pfm ptm h
    x2 (beq (land m ptm) 0||beq (land uf pfm) 0||!beq (land q (16^(s+j))) 0||beq (land t dm) 0||beq (land r dm) 0)):=by
 induction P with
 | nil=>intro s gc fm;simp[d6,a7,pk]
 | cons p ps ih=>
  intro s gc fm;have x:shiftLeft (16^s) 4=16^(s+1):=(by rw[gq,CN,BE];rfl);set ptm:=a4 c p;set pfm:=a4 e p;set dm:=@rec (λ_=>ℕ) pfm ptm h;have h1:=ih (s+1) (gc+16^s) (fm+16^s);have h2:=ih (s+1) gc (fm+16^s);have h3:=ih (s+1) gc fm;dsimp only at h1 h2 h3
  have v : pk ps.length (λj=>x2 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+1+j))) 0||beq (land t (@rec (λ_=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (λ_=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)) = pk ps.length (λj=>x2 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+(j+1)))) 0||beq (land t (@rec (λ_=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (λ_=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)):=A2 λj _=>by rw[show s+1+j=s+(j+1) by omega]
  have w:d6 h m uf t r q (a7 c e (p::ps) (16^s)) gc fm = @rec (λ_=>ℕ×ℕ) (@rec (λ_=>ℕ×ℕ) (@rec (λ_=>ℕ×ℕ) (@rec (λ_=>ℕ×ℕ) (@rec (λ_=>ℕ×ℕ) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc fm) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land r dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land t dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (Bool.not (beq (land q (16^s)) 0))) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s)) (beq (land uf pfm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s))
     (beq (land m ptm) 0):=by
   change @rec (λ_=>ℕ×ℕ) _ _ _=_;rw[x];rfl
  dsimp only;rw[w]
  cases c1:beq (land m ptm) 0<;>cases c2:beq (land uf pfm) 0 <;>
  cases c3:beq (land q (16^s)) 0<;>cases c4:beq (land t dm) 0 <;>
  cases c5:beq (land r dm) 0 <;>
   simp only[c1,c2,c3,c4,c5,ptm,pfm,dm,CS,CT,Bool.true_or,AK,x2,CC,pk,List.getD_cons_zero,List.getD_cons_succ,BA,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,v] <;>
   simp only[BE]<;>constructor<;>ring
lemma s5(c e:J ℕ)(h:O)(m uf r q acc:ℕ)(P:J ℕ) :
  let t:=d6 h m uf r q acc (a7 c e P 1) 0 0
  t.1=pk P.length (λj=>x2 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
  t.2=pk P.length (λj=>
   let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (λ_=>ℕ) pfm ptm h
   x2 (beq (land m ptm) 0||beq (land uf pfm) 0||acc.testBit (4*j)||beq (land r dm) 0||beq (land q dm) 0)):=by
 obtain ⟨h1,h2⟩:=U0 c e h m uf r q acc P 0 0 0;refine ⟨by simpa using h1,?_⟩;simp only[pow_zero,BB,BD] at h2;rw[h2];refine A2 λj _=>?_;have v:16^j=1<<<(4*j):=(by rw[CN,BD,show (16:ℕ)=2^4 by rfl,<- Nat.pow_mul]);rw[v,y0,Bool.not_not]
lemma cu{n:ℕ}{f:ℕ->ℕ}(h:∀j<n,f j≤1):er n (pk n f):=λi c=>by
 rw[m6 (λj q=>by have:=h j q;omega)] at c;split_ifs at c with m;have e:=h (i/4) m
 generalize f (i/4)=d at e c
 interval_cases d
 {simp at c};{rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at c;exact ⟨c,m⟩}
lemma y8{n:ℕ}{f:ℕ->O}{j:ℕ}(c:j<n) :
  (pk n (λi=>x2 (f i))).testBit (4*j)=f j:=by
 rw[m6 (λi _=>by cases f i<;>simp[x2])]
 rw[show 4*j/4=j by omega,show 4*j %4=0 by omega,iL c];cases f j<;>rfl
structure ga (tm fm : ℕ) (P : J ℕ) (w : WS) : Prop where
 ws:n3 tm fm w
 pc:er P.length w.c
 cd:∀j<P.length,w.c.testBit (4*j)=true->m7 tm fm (P.getD j 0) w.tt
lemma bk{tm fm:ℕ}{P:J ℕ}{w:WS}(h:ga tm fm P w):w.c=pk P.length (fl w):=gr h.pc
def Cl(P:J ℕ)(tm k:ℕ)(b:ℕ->ℕ)(S:I ℕ):Prop:=∀j<P.length,∀q,q+b j<k->¬x9 Z0 (P.getD j 0) (tm&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure F3 (mz tm fm : ℕ) (P : J ℕ) (k z : ℕ) (v : J WS) (S : I ℕ) : Prop where
 rep:dn v S
 sub:∀w∈v,w.tt&&&mz=w.tt
 wok:∀w∈v,ga tm fm P w
 bud:∃b:ℕ->ℕ,(∀j<P.length,b j≤7)/\Cl P tm k b S/\z=pk P.length (λj=>8+b j-cnt v j)
structure gh (mz tm fm g : ℕ) (P : J ℕ) : Prop where
 hmz:mz<2^NCELLS
 htm:tm=T&&&mz
 hfm:fm=mz^^^tm
 fz:tm≠0
 hT1:tm≠mz
 fx:(a5 tm).length≤24
 fy:(a5 fm).length≤GC
 hP:∀j<P.length,P.getD j 0&&&mz=P.getD j 0/\tm&&&P.getD j 0≠0/\tm&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>8)
lemma gh.htm_lt{mz tm fm g:ℕ}{P:J ℕ}(X:gh mz tm fm g P):tm<2^NCELLS:=lLT (by rw[X.htm];exact Nat.and_le_right) X.hmz
lemma gh.hfm_lt{mz tm fm g:ℕ}{P:J ℕ}(X:gh mz tm fm g P):fm<2^NCELLS:=by have c:=X.htm_lt;rw[X.hfm];exact Nat.xor_lt_two_pow X.hmz c
lemma c8{mz tm:ℕ}(c:tm=T&&&mz){f:ℕ}(e:(mz^^^tm).testBit f=true):tm.testBit f=false:=by rw[c,AC,AA] at e;rw[c,AA];revert e;cases T.testBit f<;>cases mz.testBit f<;>decide
lemma cj {mz tm fm g k z:ℕ} {P:J ℕ} {v:J WS} {S:I ℕ} {b:ℕ->ℕ} (X:gh mz tm fm g P) (r:dn v S) (hw:∀w∈v,ga tm fm P w)
  (hc:Cl P tm k b S) (hm:H7 R mz tm z S) (hk:z≤k):∀j<P.length,cnt v j≤b j:=by
 intro j t;obtain ⟨p1,p2,p3⟩:=X.hP j t
 have m:cnt v j≤(S.filter (m7 tm fm (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λw=>w.c.testBit (4*j))).length:=by
   clear r hw
   induction v with
   | nil=>rfl
   | cons w v ih=>rw[r6,ih,CE,fl];cases w.c.testBit (4*j)<;>simp;omega
  rw[e,<- List.length_map WS.tt,<- List.toFinset_card_of_nodup (r.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[CW,BL,CD] at hx;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact ⟨r.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cd j t h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const_dom X.htm X.hfm p1 p2 p3;have a0:¬q+b j<k:=λh=>hc j t q h hs;omega
lemma X0{mz tm fm g k m z:ℕ}{P:J ℕ}{v:J WS}{S:I ℕ}(X:gh mz tm fm g P)(c:F3 mz tm fm P k z v S)(r:H7 R mz tm m S)(t:m≤k) :
  beq (land z g) g=true:=by
 obtain ⟨b,hb,w,q⟩:=c.bud;have e:=cj X c.rep c.wok w r t;change (z&&&g==g)=true;rw[beq_iff_eq,q,X.hg,J8 (λj h=>by have:=hb j h;omega)];intro j h;have:=e j h;omega
lemma W2{tm fm:ℕ}(d:O){a c:WS}(h:n3 tm fm a)(e:n3 tm fm c)(gc:ℕ) :
   let j:=rec (land a.tc c.tc) (lor a.tc c.tc) d;let uf:=rec (lor a.f c.f) (land a.f c.f) d;let ut:=rec (land a.t c.t) (lor a.t c.t) d
   n3 tm fm ⟨op d a.tt c.tt,j,uf,ut,mul ut uf,gc,0⟩:=by
 cases d
 · have hf:fm^^^((a.tt&&&c.tt)&&&fm)=(fm^^^(a.tt&&&fm))|||(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc&&&c.tc=a4 (a3 tm) (a.tt&&&c.tt);rw[h.htc,e.htc,b4,<- F2]};{change a.f|||c.f=a4 (a3 fm) (fm^^^((a.tt&&&c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,<- H5]};{change a.t&&&c.t=a6 (a.tc&&&c.tc) (a3 tm);rw[h.ht,e.ht,<- X2]}
 · have hf:fm^^^((a.tt|||c.tt)&&&fm)=(fm^^^(a.tt&&&fm))&&&(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc|||c.tc=a4 (a3 tm) (a.tt|||c.tt);rw[h.htc,e.htc,b4,<- H5]};{change a.f&&&c.f=a4 (a3 fm) (fm^^^((a.tt|||c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,<- F2]};{change a.t|||c.t=a6 (a.tc|||c.tc) (a3 tm);rw[h.ht,e.ht,<- t4]}
lemma U7(x:ℕ)(v:J WS):∀h,Q7 x v h=h (v.filter (λw=>!beq w.tt x)):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih=>intro h;change @rec (λ_=>O) (Q7 x v (λr=>h (w::r))) (Q7 x v h) (beq w.tt x)=_;rw[ih,ih,CE];cases beq w.tt x<;>rfl
lemma Z4(x y:ℕ)(v:J WS):∀h,dp x y v h=h (v.filter (λw=>!(beq w.tt x||beq w.tt y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih=>intro h;change @rec (λ_=>O) (@rec (λ_=>O) (dp x y v (λr=>h (w::r))) (dp x y v h) (beq w.tt y)) (dp x y v h) (beq w.tt x)=_;rw[ih,ih,CE];cases beq w.tt x<;>cases beq w.tt y<;>rfl
lemma df(o:WS)(v:J WS)(onDup:O)(h:J WS->O) :
  dr o v onDup h=true->onDup=true\/∃r,h r=true:=by
 induction v generalizing h with
 | nil=>intro c;exact lR ⟨[o],c⟩
 | cons w t ih=>
  intro c
  change @rec (λ_=>O) (dr o t onDup (λr=>h (w::r)))
    (@rec (λ_=>O) (h (o::w::t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=true at c
  cases h1:ble w.tt o.tt<;>simp only[h1] at c
  {rcases ih (λr=>h (w::r)) c with hd|⟨r,e⟩;{exact lI hd};{exact lR ⟨w::r,e⟩}}
  · cases h2:beq o.tt w.tt<;>simp only[h2] at c
    {exact lR ⟨o::w::t,c⟩};{exact lI c}
lemma de(o:WS)(v:J WS)(e:∀w∈v,w.tt≠o.tt) :
  ∃r:J WS,r.Perm (o::v)/\∀onDup h,dr o v onDup h=h r:=by
 induction v with
 | nil=>exact ⟨[o],Perm.refl _,λ_ _=>rfl⟩
 | cons w t ih=>
  obtain ⟨r,m,j⟩:=ih λw' c=>e w' (by simp[c])
  cases hb:ble w.tt o.tt with
  | true=>refine ⟨o::w::t,Perm.refl _,λonDup h=>?_⟩;change @rec (λ_=>O) _ (@rec (λ_=>O) (h (o::w::t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=_;rw[hb,y3 (Ne.symm (e w (by simp)))]
  | false=>refine ⟨w::r,(Perm.cons w m).trans (Perm.swap _ _ _),λonDup h=>?_⟩;change @rec (λ_=>O) (dr o t onDup (λr=>h (w::r))) _ (ble w.tt o.tt)=_;rw[hb];exact j onDup (λr=>h (w::r))
lemma D4{v:J WS}(c:(v.map WS.tt).Nodup){a:WS}(ha:a∈v) :
  (a::v.filter (λw=>!beq w.tt a.tt)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v j=>
  simp only[BM,BU,BL,not_exists,not_and] at c;rcases mC1 ha with rfl|ha
  · have:v.filter (fun w=>!beq w.tt a.tt)=v:=by
     rw[List.filter_eq_self];intro w' h;rw[y3 (c.1 w' h)];rfl
    rw[CE,this];simp
  {rw[CE,y3 (λe=>c.1 a ha e.symm)];simp only[CT,↓reduceIte];exact (Perm.swap _ _ _).trans ((j c.2 ha).cons w)}
lemma cg{v:J WS}{x y:ℕ}:v.filter (λw=>!(beq w.tt x||beq w.tt y)) =
  (v.filter (λw=>!beq w.tt x)).filter (λw=>!beq w.tt y):=by
 rw[List.filter_filter];congr 1;funext w;cases beq w.tt x<;>cases beq w.tt y<;>rfl
inductive A9 (o a c : WS) (v : J WS) : O->O->J WS->Prop
 | ff {r}:(a::c::r).Perm (o::v)->A9 o a c v false false r
 | tf {r}:(c::r).Perm (o::v)->A9 o a c v true false r
 | ft {r}:(a::r).Perm (o::v)->A9 o a c v false true r
 | tt {r}:r.Perm (o::v)->A9 o a c v true true r
lemma A9.cnt{o a c:WS}{v r:J WS}{ka kc:O}(h:A9 o a c v ka kc r)(j:ℕ) :
  cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=Q1 h j;simp only[r6] at this;simp;omega
 | tf h=>have:=Q1 h j;simp only[r6] at this;simp;omega
 | ft h=>have:=Q1 h j;simp only[r6] at this;simp;omega
 | tt h=>have:=Q1 h j;simp only[r6] at this;simp;omega
lemma A9.mem{o a c:WS}{v r:J WS}{ka kc:O}(h:A9 o a c v ka kc r){w:WS}(e:w∈r):w=o\/w∈v:=by
 have:w∈o::v:=(by cases h with|ff h=>exact h.subset (by simp[e])|tf h=>exact h.subset (by simp[e])|ft h=>exact h.subset (by simp[e])|tt h=>exact h.subset (by simp[e]))
 simpa using this
lemma A9.len{o a c:WS}{v r:J WS}{ka kc:O}(h:A9 o a c v ka kc r) :
  r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma A9.rep {o a c:WS} {v r:J WS} {ka kc:O} (h:A9 o a c v ka kc r) {S S':I ℕ} (hr:dn v S) (ha:a∈v) (hc:c∈v) (_hac:a.tt≠c.tt) (ho:o.tt∉S)
  (hS:∀x,x∈S'↔x=o.tt\/(x∈S/\(x=a.tt->ka=true)/\(x=c.tt->kc=true))):dn r S':=by
 have q:((o::v).map WS.tt).Nodup:=(by simp only[BM,BU];refine ⟨λw=>ho ?_,hr.1⟩;rw[<- hr.2];simpa using w)
 have t:∀x,x∈v.map WS.tt↔x∈S:=λx=>by rw[<- hr.2];simp
 have w:∀x,x∈(o::v).map WS.tt↔x=o.tt\/x∈S:=λx=>by simp only[BM,BK,t]
 have a0:a.tt≠o.tt:=λe=>ho (e▸(t a.tt).1 (mM ha));have z:c.tt≠o.tt:=λe=>ho (e▸(t c.tt).1 (mM hc))
 cases h with
 | ff h=>have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU,BK,not_or] at m;refine ⟨m.2.2,Finset.ext λx=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n1:x≠a.tt:=λe=>m.1.2 (e▸h1);have n2:x≠c.tt:=λe=>m.2.1 (e▸h1);rcases j.1 (lR (lR h1)) with e|e;{exact lI e};{exact lR ⟨e,λe=>absurd e n1,λe=>absurd e n2⟩}};{rintro (e|⟨e,f1,f2⟩);{rcases j.2 (lI e) with e'|e'|e';{exact absurd (e'.symm.trans e) a0};{exact absurd (e'.symm.trans e) z};{exact e'}};{rcases j.2 (lR e) with e'|e'|e';{exact absurd (f1 e') (by simp)};{exact absurd (f2 e') (by simp)};{exact e'}}}
 | tf h=>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext λx=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n2:x≠c.tt:=λe=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,λ_=>rfl,λe=>absurd e n2⟩}}
  · rintro (e|⟨e,_,f2⟩);{exact (j.2 (lI e)).resolve_left fun e'=>z (e'.symm.trans e)}
    . exact (j.2 (lR e)).resolve_left λe'=>by simpa using f2 e'
 | ft h=>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext λx=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n2:x≠a.tt:=λe=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,λe=>absurd e n2,λ_=>rfl⟩}}
  · rintro (e|⟨e,f1,_⟩);{exact (j.2 (lI e)).resolve_left fun e'=>a0 (e'.symm.trans e)}
    . exact (j.2 (lR e)).resolve_left λe'=>by simpa using f1 e'
 | tt h=>refine ⟨(h.map WS.tt).nodup_iff.2 q,Finset.ext λx=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;rw[CW,hS,j];simp
lemma Z3{o a c:WS}{v r:J WS}(ho:∀w∈v,w.tt≠o.tt)(e:r.Perm (o::v))(hv:(v.map WS.tt).Nodup)(ha:a∈v)(hc:c∈v)(t:a.tt≠c.tt) : A9 o a c v false false (r.filter (λw=>!(beq w.tt a.tt||beq w.tt c.tt)))/\A9 o a c v true false (r.filter (λw=>!beq w.tt c.tt)) /\
  A9 o a c v false true (r.filter (λw=>!beq w.tt a.tt))/\A9 o a c v true true r:=by
 have h:(r.map WS.tt).Nodup:=(e.map WS.tt).nodup_iff.2 (nodup_cons.2 ⟨λz=>by rw[BL] at z;obtain ⟨w,hw,he⟩:=z;exact ho w hw he,hv⟩);have q:a∈r:=e.symm.subset (by simp[ha]);have m:c∈r:=e.symm.subset (by simp[hc]);have x:=D4 h q;have p2:=D4 h m;have j:c∈r.filter (λw=>!beq w.tt a.tt):=mem_filter.2 ⟨m,by rw[y3 t.symm];rfl⟩;have p12:=D4 (h.sublist (filter_sublist.map _)) j;exact ⟨.ff (by rw[cg];exact ((p12.cons a).trans x).trans e),.tf (p2.trans e),.ft (x.trans e),.tt e⟩
lemma Q2{mz tm fm tt:ℕ}(z:mz<2^NCELLS)(a2:tm=T&&&mz)(b0:fm=mz^^^tm){v:J WS}(j:∀w∈v,n3 tm fm w)(q:∀w∈v,¬V0 tm fm w.tt tt) :
  r7 (a4 (a3 tm) tt) (a4 (a3 fm) (fm^^^(tt&&&fm))) v=false:=by
 have c:tm<2^NCELLS:=lLT (by rw[a2];exact Nat.and_le_right) z;have e:fm<2^NCELLS:=(by rw[b0];exact Nat.xor_lt_two_pow z c)
 induction v with
 | nil=>rfl
 | cons w h ih=>
  change @rec (λ_=>O) (r7 _ _ h)
   (@rec (λ_=>O) (r7 _ _ h) true (beq (land _ w.f) _))
   (beq (land _ w.tc) _)=false
  cases h1:beq (land (a4 (a3 tm) tt) w.tc) (a4 (a3 tm) tt);{exact ih (λu m=>j u (by simp[m])) (λu m=>q u (by simp[m]))};{cases h2:beq (land (a4 (a3 fm) (fm^^^(tt&&&fm))) w.f) (a4 (a3 fm) (fm^^^(tt&&&fm)));{exact ih (λu m=>j u (by simp[m])) (λu m=>q u (by simp[m]))};{exfalso;have e1:=qE h1;have e2:=qE h2;have hw:=j w (by simp);refine q w (by simp) ⟨λt ht a1=>?_,λf hf ax=>?_⟩;{have hi:t∈a5 tm:=(b7 tm t).2 ⟨g2 c ht,ht⟩;obtain ⟨r,hr,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (λx=>x.testBit r) e1;rw[nl,AA,hw.fs,b4,d3,dif_pos hr,dif_pos hr,a1] at hb;simpa using hb};{have hi:f∈a5 fm:=(b7 fm f).2 ⟨g2 e hf,hf⟩;obtain ⟨ci,a0,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (λx=>x.testBit ci) e2;rw[nl,AA,hw.fu,b4,d3,dif_pos a0,dif_pos a0,AC,AA,hf,ax,AP,Bool.xor_false,AN] at hb;cases b1:w.tt.testBit ((a5 fm)[ci])<;>simp_all}}}
lemma Q0{mz tm fm k':ℕ}(t:tm=T&&&mz)(v:fm=mz^^^tm){S S':I ℕ}{ax:XS}{c:WS}(hc:n3 tm fm c)(a0:Q3 tm fm S ax)(hb:Bi R false ax.w.tt c.tt S S')(hl:k6 R mz tm k' S')(hk:ax.w.tt∉S') :
  beq (land ax.x c.tc) ax.x=true:=by
 rw[nl,AT];apply tE;intro r;rw[AA];cases hx:ax.x.testBit r;{simp};{simp only[AN];obtain ⟨hr,ci,z,q⟩:=(a0.2.2.1 r).1 hx;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM z)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 t (by rwa[<- v]));have j:=hb.sub.2.2 h;rw[CJ] at j;rcases j with rfl|hwS;{have h1:=m.1;change (ax.w.tt&&&c.tt).testBit ((a5 tm)[r])=true at h1;rw[AA,AE] at h1;rw[hc.fs,dif_pos hr];exact h1.2};{exact absurd m (q.2 w hwS (λe=>hk (e▸h)))}}
lemma T3{mz tm fm k':ℕ}(v:tm=T&&&mz)(x:fm=mz^^^tm){S S':I ℕ}{ax:XS}{c:WS}(hc:n3 tm fm c)(z:Q3 tm fm S ax)(hb:Bi R true ax.w.tt c.tt S S')(hl:k6 R mz tm k' S')(hk:ax.w.tt∉S') :
  beq (land ax.y c.f) ax.y=true:=by
 rw[nl,AT];apply tE;intro ci;rw[AA];cases hy:ax.y.testBit ci;{simp};{simp only[AN];obtain ⟨q,r,hr,t⟩:=(z.2.2.2 ci).1 hy;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM q)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 v (by rwa[<- x]));have j:=hb.sub.2.2 h;rw[CJ] at j;rcases j with rfl|hwS;{have h2:=m.2;change (ax.w.tt|||c.tt).testBit ((a5 fm)[ci])=false at h2;rw[AB,CQ] at h2;rw[hc.fu,dif_pos q,h2.2];rfl};{exact absurd m (t.2 w hwS (λe=>hk (e▸h)))}}
lemma bw{ls a b s:ℕ}(h:ls=0\/a=ls\/b=ls\/ls<s):cr ls a b s=true:=by
 unfold cr;simp only[bR];rcases h with rfl|rfl|rfl|hlt;{simp};{cases beq a 0<;>simp}
 {cases beq b 0<;>cases beq a b<;>simp}
 {have c:ble (Nat.succ ls) s=true:=bT (by omega);cases beq ls 0<;>cases beq a ls<;>cases beq b ls<;>simp[c]}
def e9(a:ℕ)(h:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=λ_=>J XS->J XS->J XS×J XS) Prod.mk
  (λe _ c p r=>@rec (λ_=>J XS×J XS) (c p (e::r)) (c (e::p) r) (beq e.w.tt a)) h
def e8(a c:ℕ)(j:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=λ_=>J XS->J XS->J XS×J XS) Prod.mk
  (λe _ h p r=>@rec (λ_=>J XS×J XS) (@rec (λ_=>J XS×J XS) (h p (e::r)) (h (e::p) r) (beq e.w.tt c)) (h (e::p) r) (beq e.w.tt a)) j
lemma j5(a:ℕ)(c:J XS):∀p r (k:J XS->J XS->O),
  u7 a c p r k=k (e9 a c p r).1 (e9 a c p r).2:=by
 induction c with
 | nil=>intro p r k;rfl
 | cons e t h=>intro p r k;dsimp only[u7,e9];cases beq e.w.tt a<;>exact h _ _ k
lemma v5(a c:ℕ)(h:J XS):∀p r (k:J XS->J XS->O),
  D9 a c h p r k=k (e8 a c h p r).1 (e8 a c h p r).2:=by
 induction h with
 | nil=>intro p r k;rfl
 | cons e t j=>intro p r k;dsimp only[D9,e8];cases beq e.w.tt a<;>[cases beq e.w.tt c<;>exact j _ _ k;exact j _ _ k]
lemma N1(a:ℕ)(c:J XS):∀p r,(∀e∈p,e.w.tt=a)->(∀e∈r,e.w.tt≠a)->((e9 a c p r).1++(e9 a c p r).2).Perm (c++p++r) /\
  (∀e∈(e9 a c p r).1,e.w.tt=a)/\(∀e∈(e9 a c p r).2,e.w.tt≠a):=by
 induction c with
 | nil=>intro p r m j;exact ⟨Perm.refl _,m,j⟩
 | cons e t ih=>intro p r m j;dsimp only[e9];cases h:beq e.w.tt a;{simp only[h];obtain ⟨h1,h2,h3⟩:=ih p (e::r) m (λu hu=>by rcases mC1 hu with rfl|hu;intro he;rw[he,AS] at h;exact bN h;exact j u hu);refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd};{simp only[h];obtain ⟨h1,h2,h3⟩:=ih (e::p) r (λu hu=>by rcases mC1 hu with rfl|hu;exact qE h;exact m u hu) j;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma t6(a:ℕ)(c:J XS) : ((e9 a c [] []).1++(e9 a c [] []).2).Perm c /\
  (∀e∈(e9 a c [] []).1,e.w.tt=a)/\(∀e∈(e9 a c [] []).2,e.w.tt≠a):=by
 simpa only[BR] using N1 a c [] [] (by simp) (by simp)
lemma N0(a b:ℕ)(c:J XS):∀p r,(∀e∈p,e.w.tt=a\/e.w.tt=b)->(∀e∈r,e.w.tt≠a/\e.w.tt≠b)->((e8 a b c p r).1++(e8 a b c p r).2).Perm (c++p++r)/\(∀e∈(e8 a b c p r).1,e.w.tt=a\/e.w.tt=b) /\
  (∀e∈(e8 a b c p r).2,e.w.tt≠a/\e.w.tt≠b):=by
 induction c with
 | nil=>intro p r q m;exact ⟨Perm.refl _,q,m⟩
 | cons e t ih=>
  intro p r q m;dsimp only[e8];cases j:beq e.w.tt a
  · cases hb:beq e.w.tt b
    · simp only[j,hb]
      obtain ⟨h1,h2,h3⟩:=ih p (e::r) q (λu hu=>by
       rcases mC1 hu with rfl|hu;{exact ⟨λh=>by rw[h,AS] at j;exact bN j,λh=>by rw[h,AS] at hb;exact bN hb⟩}
       . exact m u hu)
      refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd
    {simp only[j,hb];obtain ⟨h1,h2,h3⟩:=ih (e::p) r (λu hu=>by rcases mC1 hu with rfl|hu;exact lR (qE hb);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
  {simp only[j];obtain ⟨h1,h2,h3⟩:=ih (e::p) r (λu hu=>by rcases mC1 hu with rfl|hu;exact lI (qE j);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma G9(a b:ℕ)(c:J XS) : ((e8 a b c [] []).1++(e8 a b c [] []).2).Perm c/\(∀e∈(e8 a b c [] []).1,e.w.tt=a\/e.w.tt=b) /\
  (∀e∈(e8 a b c [] []).2,e.w.tt≠a/\e.w.tt≠b):=by
 simpa only[BR] using N0 a b c [] [] (by simp) (by simp)
lemma P4(a c:ℕ)(xs:J XS) : ∀m,((xs++m).map (λe=>e.w.tt)).Nodup->(∀e∈m,e.w.tt≠a/\e.w.tt≠c)->m4 a c xs m=false ->
    ∃x∈xs++m,∃y∈xs++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\v9 x y=true:=by
 induction xs with
 | nil=>intro m _ _ h;exact bN h
 | cons f t ih=>
  intro m v hm h;change @rec (λ_=>O) (@rec (λ_=>O) (@rec (λ_=>O) (@rec (λ_=>O) (m4 a c t (f::m)) false (B3 f m)) (m4 a c t m) (beq f.x 0)) (m4 a c t m) (beq f.w.tt c)) (m4 a c t m) (beq f.w.tt a)=false at h;have ax:((t++m).map (λe=>e.w.tt)).Nodup:=(by rw[CB,BM,BU] at v;exact v.2)
  have j:m4 a c t m=false ->
      ∃x∈f::t++m,∃y∈f::t++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\v9 x y=true:=λht=>by
    obtain ⟨x,hx,y,hy,r⟩:=ih m ax hm ht;exact ⟨x,mC _ hx,y,mC _ hy,r⟩
  cases q:beq f.w.tt a
  · cases z:beq f.w.tt c
    · have a1:f.w.tt≠a:=fun e=>by rw[e,AS] at q;exact bN q
      have a0:f.w.tt≠c:=λe=>by rw[e,AS] at z;exact bN z
      cases b1:beq f.x 0
      · simp only[q,z,b1] at h;cases hh:B3 f m
        · simp only[hh] at h;have a2:(t++f :: m).Perm (f :: (t++m)):=pMd
          obtain ⟨x,hx,y,hy,r⟩:=ih (f::m) ((a2.map _).nodup_iff.2 v)
           (λu hu=>by rcases mC1 hu with rfl|hu;exact ⟨a1,a0⟩;exact hm u hu) h
          exact ⟨x,a2.subset hx,y,a2.subset hy,r⟩
        {obtain ⟨e,he,b0⟩:=p7 hh;rw[CB,BM,BU] at v;have b2:f.w.tt≠e.w.tt:=λeq=>v.1 (eq▸mM (mR _ he));exact ⟨f,by simp,e,mC _ (mR _ he),b2,a1,a0,(hm e he).1,(hm e he).2,b0⟩}
      {simp only[q,z,b1] at h;exact j h}
    {simp only[q,z] at h;exact j h}
  {simp only[q] at h;exact j h}
lemma p8 {tm fm u:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:s7 tm fm S {u} false 1 f a0 c Pi) {q:J XS} (m:∀e∈q,e.w.tt∈S/\Q3 tm fm S e)
  {a b:XS} (ha:a∈q) (hb:b∈q) (x:a.w.tt≠b.w.tt) (v:a.w.tt≠u) (r:b.w.tt≠u) (hh:v9 a b=true):False:=by
 have z:c a.w.tt=0:=(j.2.2 _ (m a ha).1 (by simp[v])).resolve_right (λh=>bN h.1);have t:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[r])).resolve_right (λh=>bN h.1);exact g8 j.1 (b9.of_XOk j.1 (m a ha).1 (m a ha).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 x hh (z.trans t.symm)
lemma P7 {tm fm t r:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {b0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:s7 tm fm S ({t,r}:I ℕ) false 2 f b0 c Pi) {q:J XS} (m:∀e∈q,e.w.tt∈S/\Q3 tm fm S e) {a b:XS} (ha:a∈q) (hb:b∈q) (a0:a.w.tt≠b.w.tt) (a2:a.w.tt≠t) (a1:a.w.tt≠r)
  (x:b.w.tt≠t) (v:b.w.tt≠r) (hh:v9 a b=true):False:=by
 have ax:c a.w.tt=0:=(j.2.2 _ (m a ha).1 (by simp[a2,a1])).resolve_right (λh=>bN h.1);have z:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[x,v])).resolve_right (λh=>bN h.1);exact g8 j.1 (b9.of_XOk j.1 (m a ha).1 (m a ha).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 a0 hh (ax.trans z.symm)
lemma w8 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀c w,go c w=true->∃c' w',ret c' w'=true)
   (h:w9 e j prom m cur ws ret go=true):∃c' w',ret c' w'=true:=by
 obtain ⟨kill,v,t,h1⟩:=p6 h;cases kill;{dsimp only at h1;exact r v t h1}
 · dsimp only at h1;rw[b8] at h1;cases q:z9 e (n9 prom) j m<;>simp only[q] at h1
   {exact bN h1};{exact ⟨v,t,h1⟩}
lemma w6 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀c w,go c w=true->∃c' w',ret c' w'=true)
   (h:w7 e j prom m cur ws ret go=true):∃c' w',ret c' w'=true:=by
 obtain ⟨kill,v,t,h1⟩:=p6 h;cases kill;{dsimp only at h1;exact r v t h1}
 · dsimp only at h1;cases q:A1 e j prom m<;>simp only[q] at h1
   {exact bN h1};{exact ⟨v,t,h1⟩}
lemma B5{tm fm hi r:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{b0:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(q:s7 tm fm S P false hi f b0 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){prom j:J XS}(t:∀e∈prom,n3 tm fm e.w)(v:∀x∈P,∃e∈prom,e.w.tt=x)(ax:(j.map (λe=>e.w.tt)).Nodup)(m:∀e∈j,e.w.tt∈S/\e.w.tt∉P/\Q3 tm fm S e)(a1:∀x∈S,x∉P->∃e∈j,e.w.tt=x){cur:ℕ}{ws:J ℕ}{ret go:ℕ->J ℕ->O}(h:w9 (fM tm fm) r prom j cur ws ret go=true) :
   ∃c1 w1,go c1 w1=true:=by
 obtain ⟨kill,c1,w1,h1⟩:=p6 h;cases kill;{exact ⟨c1,w1,h1⟩}
 · exfalso;rw[b8] at h1;cases a0:z9 (fM tm fm) (n9 prom) r j<;>simp only[a0] at h1
   {exact bN h1};{exact J1 q.1 q fx fy (λx a2 rr hr ci hc z=>by obtain ⟨w,hw,rfl⟩:=v x a2;exact (n0 prom _).2 ⟨w,hw,b6 fy (t w hw) hr hc z⟩) r j ax (λe he=>⟨b9.of_XOk q.1 (m e he).1 (m e he).2.2,(q.2.2 _ (m e he).1 (m e he).2.1).resolve_right (λh0=>bN h0.1)⟩) a1 a0}
lemma B4{tm fm hi v:ℕ}{S P:I ℕ}{f:ℕ->ℕ->ℕ}{a2:ℕ->ℕ->ℕ->Prop}{c:ℕ->ℕ}{Pi:ℕ->ℕ->ℕ->Prop}(q:s7 tm fm S P true hi f a2 c Pi)(fx:(a5 tm).length≤24)(fy:(a5 fm).length≤GC){prom j:J XS}(r:∀e∈prom,n3 tm fm e.w)(t:∀x∈P,∃e∈prom,e.w.tt=x)(a1:(j.map (λe=>e.w.tt)).Nodup)(m:∀e∈j,e.w.tt∈S/\e.w.tt∉P/\Q3 tm fm S e)(a0:∀x∈S,x∉P->∃e∈j,e.w.tt=x){cur:ℕ}{ws:J ℕ}{ret go:ℕ->J ℕ->O}(h:w7 (fM tm fm) v prom j cur ws ret go=true) :
   ∃c1 w1,go c1 w1=true:=by
 obtain ⟨kill,c1,w1,h1⟩:=p6 h;cases kill;{exact ⟨c1,w1,h1⟩}
 · exfalso;cases z:A1 (fM tm fm) v prom j<;>simp only[z] at h1
   {exact bN h1};{exact J2 q.1 q fx fy r t a1 (λe he=>⟨b9.of_XOk q.1 (m e he).1 (m e he).2.2,(q.2.2 _ (m e he).1 (m e he).2.1).imp id And.right⟩) a0 z}
lemma V6(tt j uf:ℕ)(a c:WS)(e:O)(gc:ℕ)(v:J WS)(onDup:O)(h:J WS->O) :
  J7 tt j uf a c e gc v onDup h=true->onDup=true\/∃r,h r=true:=by
 unfold J7;simp only[b8];exact df _ v onDup h
lemma Y3{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀z v,e6 (f z v))(t a0 g e n z x y a c':ℕ)(xs:J XS)(mk:O->(J WS->O)->O)(a1:∀onDup h,mk onDup h=true->onDup=true\/∃r,h r=true) :
   e6 (λcur ws k=>P6 f t a0 g e n z x y a c' xs mk k cur ws):=λcur ws k h=>by
 unfold P6 at h;have j:∀q m,mk (k q m) (λv'=>f (Nat.sub (Nat.sub z x) y) v' q m k)=true->∃c' w',k c' w'=true:=λq m hm=>(by rcases a1 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;exact hf _ r q m k hr);cases h1:ble (Nat.succ n) e<;>simp only[h1,b8] at h
 {exact ⟨cur,ws,h⟩}
 · cases h2:beq (land (Nat.sub (Nat.sub z x) y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq (Nat.succ n) e<;>simp only[h3] at h
     · cases h4:beq (add n 2) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[v5] at h;exact w6 j h}
     · cases h5:m4 a c' xs []<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[v5] at h;exact w8 j h}
lemma K6{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀z v,e6 (f z v))(t x g e n v1 v2 z y a c':ℕ)(oa:O)(xs:J XS)(mk:O->(J WS->O)->O)(a0:∀onDup h,mk onDup h=true->onDup=true\/∃r,h r=true) :
   e6 (λcur ws k=>L3 f t x g e n v1 v2 z y a c' oa xs mk k cur ws):=λcur ws k h=>by
 unfold L3 at h;have j:∀q m,mk (k q m) (λr=>Q7 a r (λv'=>f (Nat.sub z y) v' q m k))=true->∃c' w',k c' w'=true:=λq m hm=>(by rcases a0 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[U7] at hr;exact hf _ _ q m k hr);cases oa;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[j5] at h;exact w6 j h}
     · cases h5:g1 v1 v2 c'<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[j5] at h;exact w8 j h}
lemma D2{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀z v,e6 (f z v))(t a0 g e n v1 v2 z x a c':ℕ)(oc:O)(xs:J XS)(mk:O->(J WS->O)->O)(a1:∀onDup h,mk onDup h=true->onDup=true\/∃r,h r=true) :
   e6 (λcur ws k=>L4 f t a0 g e n v1 v2 z x a c' oc xs mk k cur ws):=λcur ws k h=>by
 unfold L4 at h;have j:∀q m,mk (k q m) (λr=>Q7 c' r (λv'=>f (Nat.sub z x) v' q m k))=true->∃c' w',k c' w'=true:=λq m hm=>(by rcases a1 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[U7] at hr;exact hf _ _ q m k hr);cases oc;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z x) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[j5] at h;exact w6 j h}
     · cases h5:g1 v1 v2 a<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[j5] at h;exact w8 j h}
lemma bb{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀z v,e6 (f z v))(m q g e n v1 v2 z x y a c':ℕ)(oa oc:O)(xs:J XS)(mk:O->(J WS->O)->O)(t:∀onDup h,mk onDup h=true->onDup=true\/∃r,h r=true) :
  e6 (Q8 f m q g e n v1 v2 z x y a c' oa oc xs mk):=λcur ws k h=>by
 have j:e6 (λc1 w k'=>k8 f m q g e n v1 v2 z x y a c' oa oc xs mk k' c1 w):=λc1 w k' hh=>by
  unfold k8 at hh;cases a0:ble n e<;>simp only[a0] at hh
  {exact ⟨c1,w,hh⟩};{obtain ⟨c2,w2,h2⟩:=D2 hf m q g e n v1 v2 z x a c' oc xs mk t c1 w _ hh;obtain ⟨c3,w3,h3⟩:=K6 hf m q g e n v1 v2 z y a c' oa xs mk t c2 w2 _ h2;exact Y3 hf m q g e n z x y a c' xs mk t c3 w3 k' h3}
 unfold Q8 L2 at h;cases oa;{exact j cur ws k h};{cases oc;{exact j cur ws k h};{rcases t _ _ h with hk|⟨r,hr⟩;{exact j cur ws k hk};{rw[Z4] at hr;obtain ⟨c1,w,h1⟩:=hf z _ cur ws _ hr;exact j c1 w k h1}}}
lemma G4{r t:ℕ}{P:J J0}{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀z v,e6 (f z v))(g e n v1 v2 z:ℕ)(v:J WS)(xs:J XS)(a c:WS)(oa oc j:O)(tt:ℕ) :
   e6 (M4 r t P f g e n v1 v2 z v xs a c oa oc j tt):=λcur ws k h=>by
 unfold M4 at h;simp only[b8] at h;set uf:=@rec (λ_=>ℕ) (lor a.f c.f) (land a.f c.f) j;set m:=@rec (λ_=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) j
 set x:=@rec (λ_=>ℕ×ℕ)
   (bv (land a.f c.f) λw=>d6 false m uf (xor c.f w) (xor a.f w) (lor a.c c.c) P 0 0)
   (bv (land a.tc c.tc) λq=>d6 true m uf (xor c.tc q) (xor a.tc q) (lor a.c c.c) P 0 0)
   j
 have a0:∀(cont:ℕ->ℕ->O),@rec (λ_=>O) (A8 m uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P cont 0 0) (D5 m uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P cont 0 0) j =
     cont x.1 x.2:=λcont=>by
   cases j<;>simp only[x,y5,K8,M5]
 cases h1:beq tt a.tt<;>simp only[h1] at h
 · cases h2:beq tt c.tt<;>simp only[h2] at h
   · cases h3:beq uf 0<;>simp only[h3] at h
     · cases h4:beq m 0<;>simp only[h4] at h
       · cases h5:r7 m uf v<;>simp only[h5] at h
         · rw[a0] at h;set z1:=Nat.sub (Nat.sub (add z (add a.c c.c)) x.2) x.1;cases h6:beq (land z1 g) g<;>simp only[h6] at h
           {exact ⟨cur,ws,h⟩};{exact bb hf r t g e n v1 v2 z1 a.c c.c a.tt c.tt oa oc xs _ (V6 _ _ _ a c j _ v) cur ws k h}
         {exact ⟨cur,ws,h⟩}
       {exact ⟨cur,ws,h⟩}
     {exact ⟨cur,ws,h⟩}
   {exact ⟨cur,ws,h⟩}
 {exact ⟨cur,ws,h⟩}
lemma S9{m q:ℕ}{P:J J0}{ls:ℕ}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀s z v,e6 (f s z v))(g e n w t z:ℕ)(v:J WS)(r:J XS)(a c:WS)(oa x j:O)(tt:ℕ) :
  e6 (W7 m q P ls f g e n w t z v r a c oa x j tt):=λcur ws k h=>by
 unfold W7 at h;simp only[b8] at h;cases hp:cr ls a.tt c.tt tt<;>simp only[hp] at h
 {exact ⟨cur,ws,h⟩};{exact G4 (hf tt) g e n w t z v r a c oa x j tt cur ws k h}
lemma S8{m q:ℕ}{P:J J0}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀s z v,e6 (f s z v))(g e n w t z:ℕ)(v:J WS)(r:J XS)(a c:WS)(oa x j:O)(tt:ℕ) :
  e6 (W6 m q P f g e n w t z v r a c oa x j tt):=λcur ws k h=>by
 unfold W6 at h;simp only[b8] at h;exact G4 (hf tt) g e n w t z v r a c oa x j tt cur ws k h
lemma S6{h:B0}(w:∀a c z x d tt,e6 (h a c z x d tt))(ax cx:XS):e6 (N4 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have j:e6 (λm e r=>A4 h a c ya yc r m e):=λm e r h1=>by
   unfold A4 at h1;cases v:beq (land ya c.f) ya<;>simp only[v] at h1
   {exact ⟨m,e,h1⟩}
   · cases t:beq (land yc a.f) yc<;>simp only[t] at h1
     {exact ⟨m,e,h1⟩};{exact w a c true true true _ m e r h1}
 unfold N4 v0 at q;cases v:beq (land xa c.tc) xa<;>simp only[v] at q
 {exact j cur ws k q}
 · cases t:beq (land xc a.tc) xc<;>simp only[t] at q
   {exact j cur ws k q};{obtain ⟨m,e,h1⟩:=w a c true true false _ cur ws _ q;exact j m e k h1}
lemma S5{h:B0}(t:∀a c z x d tt,e6 (h a c z x d tt))(ax cx:XS):e6 (N3 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have m:e6 (λj e r=>A3 h a c ya yc r j e):=λj e r h1=>by
   unfold A3 at h1;cases w:beq (land ya c.f) ya<;>simp only[w] at h1
   · cases v:beq (land yc a.f) yc<;>simp only[v] at h1
     {exact ⟨j,e,h1⟩};{exact t a c false true true _ j e r h1}
   {exact t a c true _ true _ j e r h1}
 unfold N3 u9 at q;cases w:beq (land xa c.tc) xa<;>simp only[w] at q
 · cases v:beq (land xc a.tc) xc<;>simp only[v] at q
   {exact m cur ws k q};{obtain ⟨j,e,h1⟩:=t a c false true false _ cur ws _ q;exact m j e k h1}
 {obtain ⟨j,e,h1⟩:=t a c true _ false _ cur ws _ q;exact m j e k h1}
lemma S4{h:B0}(j:∀a c r q d tt,e6 (h a c r q d tt))(ax cx:XS):e6 (N2 h ax cx):=by rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e;unfold N2 at e;obtain ⟨t,m,h1⟩:=j a c _ _ false _ cur ws _ e;exact j a c _ _ true _ t m k h1
lemma M3{lb H:ℕ}{h:x7}(x:∀nl a c oa z d tt,e6 (h nl a c oa z d tt))(ax cx:XS):e6 (D0 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have j:e6 (λq m t=>C9 lb H h a c ya yc t q m):=λq m t h1=>by
   unfold C9 at h1;simp only[b8] at h1;cases b0:ble lb (r5 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,m,h1⟩}
   · cases bh:hb H (r5 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,m,h1⟩}
     · unfold A4 at h1;cases w:beq (land ya c.f) ya<;>simp only[w] at h1
       {exact ⟨q,m,h1⟩}
       · cases v:beq (land yc a.f) yc<;>simp only[v] at h1
         {exact ⟨q,m,h1⟩};{exact x _ a c true true true _ q m t h1}
 unfold D0 K2 at e;simp only[b8] at e;cases b0:ble lb (r5 a.r c.r false)<;>simp only[b0] at e
 {exact j cur ws k e}
 · cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at e
   {exact j cur ws k e}
   · unfold v0 at e;cases w:beq (land xa c.tc) xa<;>simp only[w] at e
     {exact j cur ws k e}
     · cases v:beq (land xc a.tc) xc<;>simp only[v] at e
       {exact j cur ws k e};{obtain ⟨q,m,h1⟩:=x _ a c true true false _ cur ws _ e;exact j q m k h1}
lemma M2{lb H:ℕ}{h:x7}(v:∀nl a c oa z d tt,e6 (h nl a c oa z d tt))(ax cx:XS):e6 (C8 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have m:e6 (λq j t=>C7 lb H h a c ya yc t q j):=λq j t h1=>by
   unfold C7 at h1;simp only[b8] at h1;cases b0:ble lb (r5 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,j,h1⟩}
   · cases bh:hb H (r5 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,j,h1⟩}
     · unfold A3 at h1;cases x:beq (land ya c.f) ya<;>simp only[x] at h1
       · cases w:beq (land yc a.f) yc<;>simp only[w] at h1
         {exact ⟨q,j,h1⟩};{exact v _ a c false true true _ q j t h1}
       {exact v _ a c true _ true _ q j t h1}
 unfold C8 K1 at e;simp only[b8] at e;cases b0:ble lb (r5 a.r c.r false)<;>simp only[b0] at e
 {exact m cur ws k e}
 · cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at e
   {exact m cur ws k e}
   · unfold u9 at e;cases x:beq (land xa c.tc) xa<;>simp only[x] at e
     · cases w:beq (land xc a.tc) xc<;>simp only[w] at e
       {exact m cur ws k e};{obtain ⟨q,j,h1⟩:=v _ a c false true false _ cur ws _ e;exact m q j k h1}
     {obtain ⟨q,j,h1⟩:=v _ a c true _ false _ cur ws _ e;exact m q j k h1}
lemma M1{lb H:ℕ}{h:x7}(v:∀nl a c x w d tt,e6 (h nl a c x w d tt))(ax cx:XS):e6 (C6 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k j
 have m:e6 (λq e t=>C5 lb H h a c ya yc t q e):=λq e t h1=>by
   unfold C5 at h1;simp only[b8] at h1;cases b0:ble lb (r5 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,e,h1⟩}
   · cases bh:hb H (r5 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,e,h1⟩};{exact v _ a c _ _ true _ q e t h1}
 unfold C6 K0 at j;simp only[b8] at j;cases b0:ble lb (r5 a.r c.r false)<;>simp only[b0] at j
 {exact m cur ws k j}
 · cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at j
   {exact m cur ws k j};{obtain ⟨q,e,h1⟩:=v _ a c _ _ false _ cur ws _ j;exact m q e k h1}
def gn(e:J XS):J XS:=List.rec (motive:=λ_=>J XS) [] (λa _ c=>@rec (λ_=>J XS) c (a::c) (beq a.w.r 0)) e
lemma L8(c:J XS):∀(k:J XS->J XS->O),
  F7 c k=k (gn c) (ge c):=by
 induction c with
 | nil=>intro k;rfl
 | cons a t e=>intro k;change @rec (λ_=>O) (F7 t λr s=>k r (a::s)) (F7 t λr s=>k (a::r) s) (beq a.w.r 0)=_;have h1:gn (a::t)=@rec (λ_=>J XS) (gn t) (a::gn t) (beq a.w.r 0):=rfl;have h2:ge (a::t)=@rec (λ_=>J XS) (a::ge t) (ge t) (beq a.w.r 0):=rfl;rw[h1,h2];cases beq a.w.r 0<;>exact e _
lemma G3{h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(j:∀a c,e6 (h a c))(m:J XS) :
  e6 (λcur ws k=>E0 h m k cur ws):=λcur ws k e=>by
 unfold E0 at e;dsimp only at e;rw[L8] at e;obtain ⟨t,q,h1⟩:=E1 (λa _ c _=>j a c) cur ws _ e;exact y6 (λa _=>λc w r h2=>y6 (λb _=>j a b) c w r h2) t q k h1
lemma G2{h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(m:∀a c,e6 (h a c))(e:J XS) : e6 (λcur ws k=>N9 h e k cur ws):=λcur ws k j=>
 E1 (λa _ c _=>m a c) cur ws k j
lemma K4{h:B0}(q:∀a c t r d tt,e6 (h a c t r d tt))(e n:ℕ)(m:J XS) :
   e6 (λcur ws k=>C3 h e n m k cur ws):=λcur ws k j=>by
 unfold C3 at j;cases h1:ble n e<;>simp only[h1] at j
 {exact G3 (S6 q) m cur ws k j}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at j
   {exact G3 (S5 q) m cur ws k j};{exact G3 (S4 q) m cur ws k j}
lemma K3{j m:ℕ}{P:J J0}{ls0:ℕ}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀s z v,e6 (f s z v))(g e n t r z:ℕ)(v:J WS)(h:J XS) :
  e6 (λcur ws k=>y9 j m P ls0 f g e n t r z v h k cur ws):=λcur ws k q=>by
 unfold y9 at q;cases a0:beq ls0 0<;>simp only[a0] at q
 {exact K4 (λa c x w d tt=>S9 hf g e n t r z v h a c x w d tt) e n h cur ws k q};{exact K4 (λa c x w d tt=>S8 hf g e n t r z v h a c x w d tt) e n h cur ws k q}
lemma v7{h j:ℕ}{P:J J0}{lb H:ℕ}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hf:∀nl z v,e6 (f nl z v))(g e n t r z:ℕ)(v:J WS)(m:J XS) :
   e6 (λcur ws k=>v8 h j P lb H f g e n t r z v m k cur ws):=λcur ws k q=>by
 have hh:∀nl a c x w d tt,e6 (M4 h j P (f nl) g e n t r z v m a c x w d tt):=λnl a c x w d tt=>G4 (hf nl) g e n t r z v m a c x w d tt;unfold v8 at q;cases h1:ble n e<;>simp only[h1] at q
 {exact G2 (M3 hh) m cur ws k q}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at q
   {exact G2 (M2 hh) m cur ws k q};{exact G2 (M1 hh) m cur ws k q}
lemma G5(q j m:ℕ)(P:J J0)(g:ℕ)(c:ℕ) :
  ∀k ls0 z v,e6 (H3 q j m P g c k ls0 z v):=by
 induction c with
 | zero=>intro _ _ _ _;exact e6.false
 | succ c ih=>
  intro k ls0 z v cur ws ret h;have r:H3 q j m P g (c+1) k ls0 z v cur ws ret = st (E9 v) λn=>@rec (λ_=>O) (m8 q v cur ws ret λt=>B1 j m (Nat.succ k) n t cur ws ret λy v1 x c1 w=>st (Nat.sub k 1) λk1=>st (Nat.sub k y) λe=>y9 j m P ls0 (H3 q j m P g c k1) g e n v1 x z v t ret c1 w) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
  {exact C0 (λt a0=>D8 (λy v1 x c1 w hF=>K3 (ih _) g _ _ v1 x z v t c1 w ret hF) a0) h};{exact bN h}
lemma A5(m c j:ℕ)(P:J J0)(g K:ℕ)(q:ℕ) :
  ∀k lb z v,e6 (K5 m c j P g K q k lb z v):=by
 induction q with
 | zero=>intro _ _ _ _;exact e6.false
 | succ q ih=>
  intro k lb z v cur ws ret h;have r:K5 m c j P g K (q+1) k lb z v cur ws ret = st (E9 v) λn=>@rec (λ_=>O) (m8 m v cur ws ret λt=>B1 c j (Nat.succ k) n t cur ws ret λy x w c1 w1=>st (Nat.sub k 1) λk1=>st (Nat.sub k y) λe=>v8 c j P lb FF (K5 m c j P g K q k1) g e n x w z v t (y9 c j P 0 (H3 m c j P g K k1) g e n x w z v t ret) c1 w1) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
  · exact C0 (fun t a0=>D8 (fun y x w c1 w1 hF=>by
    obtain ⟨c2,w2,h2⟩:=v7 (ih _) g _ _ x w z v t c1 w1 _ hF
    exact K3 (G5 m c j P g K _) g _ _ x w z v t c2 w2 ret h2) a0) h
  {exact bN h}
lemma S3(c e j:ℕ)(P:J J0)(g K H2 ph2 k lb z:ℕ)(v:J WS) :
   e6 (M9 c e j P g K H2 ph2 k lb z v):=λcur ws ret h=>by
 unfold M9 at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
 . exact C0 (λr m=>D8 (λy x w c1 w1 hF=>by
    obtain ⟨c2,t,h2⟩:=v7 (A5 c e j P g K K _) g _ _ x w z v r c1 w1 _ hF;cases q:beq ph2 1<;>simp only[q] at h2
    {exact ⟨c2,t,h2⟩}
    . exact K3 (G5 c e j P g K _) g _ _ x w z v r c2 t ret h2) m) h
 {exact bN h}
lemma bu(c e j:ℕ)(P:J J0)(g K H1 H2 ph2 z:ℕ)(v:J WS) :
  e6 (R9 c e j P g K H1 H2 ph2 z v):=λcur ws ret h=>by
 unfold R9 at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
 {exact C0 (λq m=>D8 (λy w t c1 r x=>v7 (S3 c e j P g K H2 ph2 _) g _ _ w t z v q c1 r ret x) m) h};{exact bN h}
lemma U9{c:J XS}{a:XS}(ha:a∈c)(h:a.w.r=0):a∈gn c:=by
 induction c with
 | nil=>simp at ha
 | cons x c e=>change a∈@rec (λ_=>J XS) (gn c) (x::gn c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[h];simp};{cases beq x.w.r 0;exact e ha;exact mC _ (e ha)}
lemma U8{c:J XS}{a:XS}(ha:a∈c)(h:a.w.r≠0):a∈ge c:=by
 induction c with
 | nil=>simp at ha
 | cons x c e=>change a∈@rec (λ_=>J XS) (x::ge c) (ge c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[y3 h];simp};{cases beq x.w.r 0;exact mC _ (e ha);exact e ha}
lemma ay{h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(q:∀a c,e6 (h a c)){xs:J XS}{k:ℕ->J ℕ->O}{cur:ℕ}{ws:J ℕ}(v:E0 h xs k cur ws=true){a c:XS}(ha:a∈xs)(hc:c∈xs)(a0:a≠c)(hr:a.w.r=0\/c.w.r=0) :
  (∃z t k1,h a c z t k1=true)\/(∃z t k1,h c a z t k1=true):=by
 unfold E0 at v;rw[L8] at v;by_cases j:a.w.r=0;{by_cases e:c.w.r=0;{exact V9 (λx _ y _=>q x y) v a (U9 ha j) c (U9 hc e) a0};{obtain ⟨z,t,h1⟩:=E1 (λx _ y _=>q x y) cur ws _ v;obtain ⟨c2,w2,k2,h2⟩:=C2 (λx _=>λc' w' k' m=>y6 (λy _=>q x y) c' w' k' m) h1 a (U9 ha j);exact lI (C2 (λy _=>q a y) h2 c (U8 hc e))}};{have e:=hr.resolve_left j;obtain ⟨z,t,h1⟩:=E1 (λx _ y _=>q x y) cur ws _ v;obtain ⟨c2,w2,k2,h2⟩:=C2 (λx _=>λc' w' k' m=>y6 (λy _=>q x y) c' w' k' m) h1 c (U9 hc e);exact lR (C2 (λy _=>q c y) h2 a (U8 ha j))}
lemma J9{h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(hh:∀a c,e6 (h a c)){e:J XS}{k:ℕ->J ℕ->O}{cur:ℕ}{ws:J ℕ}(hp:N9 h e k cur ws=true){a c:XS}(ha:a∈e)(hc:c∈e)(v:a≠c)(t:a.w.r≠0)(q:c.w.r≠0) : (∃z j m,h a c z j m=true)\/(∃z j m,h c a z j m=true):=V9 (λx _ y _=>hh x y) hp a (U8 ha t) c (U8 hc q) v
def jc(R:ℕ->ℕ)(v:J WS):Prop:=∀w∈v,w.r=0\/w.r=R w.tt
lemma k6.rel{R':ℕ->ℕ}{m tg k:ℕ}{S:I ℕ}(h:k6 R m tg k S)(e:∀d a b,Al R d a b->Al R' d a b):k6 R' m tg k S:=by
 induction h with|stop=>exact .stop|bi hab c _ ih=>exact .bi hab (e _ _ _ c) ih
lemma Bi.rel{R':ℕ->ℕ}{a b:ℕ}{d:O}{S j:I ℕ}(h:Bi R d a b S j)(m:∀d a b,Al R d a b->Al R' d a b):Bi R' d a b S j:=by obtain ⟨e,U,r,q,c⟩:=h;exact ⟨e,U,r,q,m _ _ _ c⟩
lemma z5 {ra rb:ℕ} {d:O} (m:1≤ra) (j:ra≤MAXR)
  (h:1≤rb) (e:rb≤MAXR) (c:ra≠rb):j8 ra rb d∈p9:=by
 have aux:∀{a b:ℕ} {d':O},1≤a->a<b->b≤MAXR->j8 a b d'∈p9:=(by intro a b d' r q hb;unfold p9;rw[mem_flatMap];refine ⟨a-1,List.mem_range.2 (by omega),?_⟩;rw[mem_flatMap];refine ⟨b-1,List.mem_range.2 (by omega),?_⟩;rw[iL (by omega:a-1<b-1),show a-1+1=a by omega,show b-1+1=b by omega];cases d'<;>simp)
 rcases Nat.lt_or_gt_of_ne c with hlt|hgt;{exact aux m hlt e};{rw[L5];exact aux h hgt j}
set_option maxRecDepth 32000 in
lemma du:∀k∈p9,hb FF k=true:=by decide +kernel
lemma W9{R:ℕ->ℕ}{m tg j:ℕ}{d:O}{a b:ℕ}{S r:I ℕ}(c:Bi Z0 d a b S r)(h:∀q<j+1,¬x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) :
  ∀q<j,¬x9 Z0 m tg q (C m ({x|R x≠0} ∪ (r:Set ℕ))):=by
 intro q t e;refine h (q+1) (by omega) (.bi (d:=d) (a:=a) (b:=b) (lI (lR c.sub.1)) (lI (lR c.sub.2.1)) (U5 _ _ _) (e.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{have hx':=c.sub.2.2 hx;simp only[CJ] at hx';rcases hx' with rfl|hx';exacts [lI rfl,lR (lI (lR hx'))]};{exact lR (lR hx)}
section SoundSearch
variable {mz tm fm g:ℕ} {P:J ℕ} (Xctx:gh mz tm fm g P)
include Xctx
lemma T4{k k' z:ℕ}{v r:J WS}{S S':I ℕ}{d':O}{a c:WS}{ka kc:O}(hs:F3 mz tm fm P (k+1) z v S)(hm:H7 R mz tm (k'+1) S)(hk:k'≤k)(hb:Bi R d' a.tt c.tt S S')(hl:k6 R mz tm k' S')(ha:a∈v)(hc:c∈v)(fc:ka=decide (a.tt∈S'))(fa:kc=decide (c.tt∈S')) :
    let a0:=rec (land a.tc c.tc) (lor a.tc c.tc) d';let uf:=rec (lor a.f c.f) (land a.f c.f) d';let ut:=rec (land a.t c.t) (lor a.t c.t) d'
    let pr:=@rec (λ_=>ℕ×ℕ)
      (bv (land a.f c.f) λe4=>d6 false a0 uf (xor c.f e4) (xor a.f e4) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
      (bv (land a.tc c.tc) λe3=>d6 true a0 uf (xor c.tc e3) (xor a.tc e3) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
    let o:WS:=⟨op d' a.tt c.tt,a0,uf,ut,mul ut uf,pr.1,0⟩
    A9 o a c v ka kc r ->
    F3 mz tm fm P k (z+(a.c+c.c)-pr.2-pr.1-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' /\
    beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  intro a0 uf ut pr o d2;obtain ⟨b,fr,cx,hz⟩:=hs.bud;have gc:=cj Xctx hs.rep hs.wok cx hm (by omega);have ft:a.tt≠c.tt:=hb.1;have gk:=hb.fresh hl hm.2;have gs:o.tt∉S:=λh=>gk (u6 _ _ (by simpa[o] using h));have wa:=hs.wok a ha;have wc:=hs.wok c hc;have cb:n3 tm fm o:=W2 d' wa.ws wc.ws pr.1;have c4:pr.1=pk P.length (λj=>x2 (beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)):=(by cases d';{simpa only[pr,y5] using (s5 (a3 tm) (a3 fm) false a0 uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).1};{simpa only[pr,y5] using (s5 (a3 tm) (a3 fm) true a0 uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).1});set fgc:ℕ->ℕ:=λj=>x2 (beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0);set d1v:=@rec (λ_=>ℕ) (xor c.f (land a.f c.f)) (xor c.tc (land a.tc c.tc)) d';set d2v:=@rec (λ_=>ℕ) (xor a.f (land a.f c.f)) (xor a.tc (land a.tc c.tc)) d'
  set ffm:ℕ->ℕ:=λj=>
    let p:=P.getD j 0;let ptm:=a4 (a3 tm) p;let pfm:=a4 (a3 fm) p;let dm:=@rec (λ_=>ℕ) pfm ptm d'
    x2 (beq (land a0 ptm) 0||beq (land uf pfm) 0||(lor a.c c.c).testBit (4*j)||beq (land d1v dm) 0||beq (land d2v dm) 0)
  have f0:pr.2=pk P.length ffm:=(by cases d';{simpa only[pr,y5,ffm,d1v,d2v] using (s5 (a3 tm) (a3 fm) false a0 uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).2};{simpa only[pr,y5,ffm,d1v,d2v] using (s5 (a3 tm) (a3 fm) true a0 uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).2})
  have c1:∀j,fgc j≤1:=λj=>by dsimp only[fgc];cases beq _ 0<;>cases beq _ 0<;>simp[x2]
  have b0:∀j,ffm j≤1:=λj=>by dsimp only[ffm];cases (_||_||_||_||_)<;>simp[x2]
  have a1:∀j<P.length,(beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)=true ->
      m7 tm fm (P.getD j 0) o.tt:=by
    intro j _ h;rw[AF] at h;rcases h with h1|h2;{rw[show a0=a4 (a3 tm) o.tt from cb.htc,n6 Xctx.htm_lt] at h1;exact lI h1};{rw[show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from cb.hf,t5 Xctx.hfm_lt] at h2;exact lR h2}
  have wo:ga tm fm P o:=(by refine ⟨cb,by rw[show o.c=pr.1 from rfl,c4];exact cu (λj _=>c1 j),λj m h=>?_⟩;rw[show o.c=pr.1 from rfl,c4,y8 m] at h;exact a1 j m h);have ef:∀j<P.length,fl o j=fgc j:=λj m=>(by unfold fl;rw[show o.c=pr.1 from rfl,c4,y8 m];unfold fgc;cases (_||_)<;>rfl)
  have cc:dn r S':=by
    refine d2.rep hs.rep ha hc ft gs λx=>?_;obtain ⟨_,U,e1,e2,_⟩:=hb;rw[e2,CJ];constructor;{rintro (h|h);{exact lI h};{refine lR ⟨by rw[e1];simp[h],λe=>by subst e;rw[fc,e2];simp[h],λe=>by subst e;rw[fa,e2];simp[h]⟩}}
    · rintro (h|⟨h,f1,f2⟩);{exact lI h}
      · rw[e1] at h;rcases fI1 h with rfl|h
        . have:=f1 rfl;rw[fc,CL,e2,CJ] at this;exact this
        · rcases fI1 h with rfl|h
          . have:=f2 rfl;rw[fa,CL,e2,CJ] at this;exact this
          {exact lR h}
  have ey:∀w∈r,w.tt&&&mz=w.tt:=λw hw=>(by rcases d2.mem hw with rfl|h;{change op d' a.tt c.tt&&&mz=op d' a.tt c.tt;rw[G8,hs.sub a ha,hs.sub c hc]};{exact hs.sub w h});have e0:∀w∈r,ga tm fm P w:=λw hw=>(d2.mem hw).elim (λe=>e▸wo) (hs.wok w)
  have b1:∀j<P.length,ffm j=1->∃u∈C (P.getD j 0) (Im (P.getD j 0) S),V0 (tm&&&P.getD j 0) (fm&&&P.getD j 0) u (op d' a.tt c.tt&&&P.getD j 0):=by
    intro j m h1;set n:=P.getD j 0;have hn:=(Xctx.hP j m).1;have ex:a.tt∈S:=hs.rep.mem.2 ⟨a,ha,rfl⟩;have ew:c.tt∈S:=hs.rep.mem.2 ⟨c,hc,rfl⟩;dsimp only[ffm] at h1
    have cs:(beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 ||
        beq (land d2v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=true:=by
      change x2 (beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=1 at h1;cases h:(beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (λ_=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0);{rw[h] at h1;exact Nat.noConfusion h1};{rfl}
    simp only[AF] at cs;rcases cs with (((h01|h02)|hacc)|hd1)|hd2;{exact z7 Xctx.htm Xctx.hfm hn (a1 j m (by rw[h01];rfl))};{exact z7 Xctx.htm Xctx.hfm hn (a1 j m (by rw[h02,AL]))};{rw[no,AB,AF] at hacc;rcases hacc with h8|hcc;{exact k5 d' Xctx.htm Xctx.hfm hn (wa.cd j m h8) ew};{rw[r9];exact k5 d' Xctx.htm Xctx.hfm hn (wc.cd j m hcc) ex}}
    · cases d'
      · refine ⟨a.tt&&&n,x8 ex,E3 fun f bs h4=>?_⟩;rw[AA,AE] at bs;obtain ⟨ci,c3,b2⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g2 Xctx.hfm_lt bs.1,bs.1⟩);have a2:=congrArg (fun x=>x.testBit ci) (qE hd1);simp only[d1v,nl,nx,AA,AC,AD,b4,d3,dif_pos c3,b2,bs.2,CP] at a2;have d0:c.f.testBit ci=true:=(by rw[wc.ws.fu,dif_pos c3,b2,h4];rfl);rw[d0,CP] at a2;have d1:a.f.testBit ci=true:=(by cases hd:a.f.testBit ci<;>simp_all)
        rw[wa.ws.fu,dif_pos c3,b2] at d1;cases h:a.tt.testBit f<;>simp_all
      · refine ⟨a.tt&&&n,x8 ex,F1 fun t bh h0=>?_⟩;rw[AA,AE] at bh;obtain ⟨ri,c2,ax⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g2 Xctx.htm_lt bh.1,bh.1⟩);have a2:=congrArg (fun x=>x.testBit ri) (qE hd1);simp only[d1v,nl,nx,AA,AC,AD,b4,d3,dif_pos c2,ax,bh.2,CP] at a2;have c5:c.tc.testBit ri=true:=(by rw[wc.ws.fs,dif_pos c2,ax,h0]);rw[c5,CP] at a2;have ca:a.tc.testBit ri=true:=(by cases hd:a.tc.testBit ri<;>simp_all)
        rw[wa.ws.fs,dif_pos c2,ax] at ca;exact ca
    · cases d'
      · rw[r9];refine ⟨c.tt&&&n,x8 ew,E3 fun f bs h7=>?_⟩;rw[AA,AE] at bs;obtain ⟨ci,c3,b2⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g2 Xctx.hfm_lt bs.1,bs.1⟩);have a2:=congrArg (fun x=>x.testBit ci) (qE hd2);simp only[d2v,nl,nx,AA,AC,AD,b4,d3,dif_pos c3,b2,bs.2,CP] at a2;have d1:a.f.testBit ci=true:=(by rw[wa.ws.fu,dif_pos c3,b2,h7];rfl);rw[d1,AN] at a2;have d0:c.f.testBit ci=true:=(by cases h5:c.f.testBit ci<;>simp_all)
        rw[wc.ws.fu,dif_pos c3,b2] at d0;cases h:c.tt.testBit f<;>simp_all
      · rw[r9];refine ⟨c.tt&&&n,x8 ew,F1 fun t bh h6=>?_⟩;rw[AA,AE] at bh;obtain ⟨ri,c2,ax⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g2 Xctx.htm_lt bh.1,bh.1⟩);have a2:=congrArg (fun x=>x.testBit ri) (qE hd2);simp only[d2v,nl,nx,AA,AC,AD,b4,d3,dif_pos c2,ax,bh.2,CP] at a2;have ca:a.tc.testBit ri=true:=(by rw[wa.ws.fs,dif_pos c2,ax,h6]);rw[ca,AN] at a2;have c5:c.tc.testBit ri=true:=(by cases h5:c.tc.testBit ri<;>simp_all)
        rw[wc.ws.fs,dif_pos c2,ax] at c5;exact c5
  let b':ℕ->ℕ:=λj=>b j-ffm j
  have fn:Cl P tm k b' S':=by
    intro j m q hq c0;simp only[b'] at hq;by_cases eq:ffm j=1;{obtain ⟨u,eb,cm⟩:=b1 j m eq;exact cx j m q (by omega) (hb.kill_dom Xctx.htm Xctx.hfm (Xctx.hP j m).1 eb cm c0)}
    · have ff:ffm j=0:=by have:=b0 j;omega
      rw[ff,AU] at hq;exact cx j m (q+1) (by omega) (hb.im c0)
  have f3:=hb.min hl hm.2
  have ch:∀j<P.length,cnt r j+ffm j≤b j:=by
    intro j m;obtain ⟨p1,p2,p3⟩:=Xctx.hP j m
    have es:cnt r j≤(S'.filter (m7 tm fm (P.getD j 0))).card:=by
      have e:cnt r j=(r.filter (λw=>w.c.testBit (4*j))).length:=by
        have aux:∀r0:J WS,cnt r0 j=(r0.filter (λw=>w.c.testBit (4*j))).length:=λr0=>by
          induction r0 with
          | nil=>rfl
          | cons w t ih=>rw[r6,ih,CE,fl];cases h:w.c.testBit (4*j)<;>simp[h]<;>omega
        exact aux r
      rw[e,<- List.length_map WS.tt,<- List.toFinset_card_of_nodup (cc.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[CW,BL,CD] at hx;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx;exact Finset.mem_filter.2 ⟨cc.mem.2 ⟨w,h1,rfl⟩,(e0 w h1).cd j m h2⟩
    obtain ⟨q,hq,c0⟩:=f3.const_dom Xctx.htm Xctx.hfm p1 p2 p3;by_cases eq:ffm j=1;{obtain ⟨u,eb,cm⟩:=b1 j m eq;have g0:¬q+b j<k+1:=λh=>cx j m q h (hb.kill_dom Xctx.htm Xctx.hfm p1 eb cm c0);omega}
    · have ff:ffm j=0:=by have:=b0 j;omega
      have g0:¬q+1+b j<k+1:=λh=>cx j m (q+1) h (hb.im c0);omega
  have num:∀j<P.length,ffm j≤8+b j-cnt v j+(fl a j+fl c j)/\fgc j≤8+b j-cnt v j+(fl a j+fl c j)-ffm j/\8≤8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j/\8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j<16 /\
      8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=8+b' j-cnt r j:=by
    intro j m;have q1:=gc j m;have q2:=ch j m;have q3:=ez ha hc ft j;have q4:=fr j m;have q5:=d2.cnt j;rw[ef j m] at q5;have q6:=bm a j;have q7:=bm c j;have q8:=c1 j;have q9:=b0 j;simp only[b'];cases ka<;>cases kc<;>simp at q5 ⊢<;>omega
  have e1:z+(a.c+c.c)-pr.2-pr.1=pk P.length (λj=>8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j):=(by rw[hz,bk wa,bk wc,f0,c4,bz,bz,V8 (λj m=>(num j m).1),V8 (λj m=>(num j m).2.1)]);refine ⟨⟨cc,ey,e0,b',λj m=>by have:=fr j m;simp only[b'];omega,fn,?_⟩,?_⟩
  · rw[e1];have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=(by cases ka;exact (ct _).symm;exact bk wa);have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=(by cases kc;exact (ct _).symm;exact bk wc);rw[ea,ec,V8,V8];{exact A2 fun j m=>(num j m).2.2.2.2};{intro j m;have:=(num j m).2.2.1;have:=bm a j;have:=bm c j;cases ka<;>cases kc<;>simp<;>omega}
    {intro j m;have:=(num j m).2.2.1;have:=bm a j;cases ka<;>simp<;>omega}
  {rw[nl,AT,e1,Xctx.hg,J8 (λj m=>(num j m).2.2.2.1)];intro j m;exact (num j m).2.2.1}
lemma t8{f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(fc:∀z v,e6 (f z v)){e n v1 v2 z k k':ℕ}{v:J WS}{xs:J XS}{S S':I ℕ}{ax cx:XS}{d':O}(hs:F3 mz tm fm P (k+1) z v S)(hm:H7 R mz tm (k'+1) S)(hk:k'≤k)(hn:n=v.length)(bh:xs.map XS.w=v)(d0:∀a∈xs,Q3 tm fm S a)(jr:S'.card≤e)(hv:n=e->n=k+1/\∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)(f3:n<e->e=k+1)(hb:Bi R d' ax.w.tt cx.w.tt S S')(hl:k6 R mz tm k' S')(ha:ax.w∈v)(hc:cx.w∈v)(jq:Q3 tm fm S ax)(jp:Q3 tm fm S cx){oa oc:O}(hq:ax.w.tt∉S'->oa=true)(hj:cx.w.tt∉S'->oc=true){cur:ℕ}{ws:J ℕ}{ret:ℕ->J ℕ->O}(a0:M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e n v1 v2 z v xs ax.w cx.w oa oc d' (op d' ax.w.tt cx.w.tt) cur ws ret=true) : ∃z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
    ∀w∈r,(w.tt=op d' ax.w.tt cx.w.tt/\w.r=0)\/w∈v:=by
 subst hn;set a:=ax.w;set c:=cx.w;have e2:=hb.min hl hm.2;have jf:=hb.fresh hl hm.2;have ef:∀w∈v,w.tt≠op d' a.tt c.tt:=λw hw e'=>jf (e'▸u6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ec:∀x∈S,x&&&mz=x:=λx hx=>by obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 hx;exact hs.sub w c5
 have jj:¬V0 tm fm 0 (op d' a.tt c.tt):=λhd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (by simp[C]) hd;have jh:¬V0 tm fm mz (op d' a.tt c.tt):=λhd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (by simp[C]) hd;have jg:∀w∈v,¬V0 tm fm w.tt (op d' a.tt c.tt):=λw hw hd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (u6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩)) hd;set bs:=@rec (λ_=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) d';set uf:=@rec (λ_=>ℕ) (lor a.f c.f) (land a.f c.f) d';set ut:=@rec (λ_=>ℕ) (land a.t c.t) (lor a.t c.t) d'
 set pr:=@rec (λ_=>ℕ×ℕ)
  (bv (land a.f c.f) λft=>d6 false bs uf (xor c.f ft) (xor a.f ft) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
  (bv (land a.tc c.tc) λfr=>d6 true bs uf (xor c.tc fr) (xor a.tc fr) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
 set o:WS:=⟨op d' a.tt c.tt,bs,uf,ut,mul ut uf,pr.1,0⟩;have eq:n3 tm fm o:=W2 d' (hs.wok a ha).ws (hs.wok c hc).ws pr.1;have ey:beq bs 0=false:=(by refine y3 λhz=>jj ⟨λt ht j3=>?_,λ_ _ _=>Nat.zero_testBit _⟩;obtain ⟨r,hr,h8⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g2 Xctx.htm_lt ht,ht⟩);have h1:=congrArg (λx=>x.testBit r) hz;rw[show bs=o.tc from rfl,eq.fs,dif_pos hr,h8,j3,AD] at h1;exact bN h1);have f2:beq uf 0=false:=(by refine y3 λhz=>jh ⟨λt ht _=>by rw[Xctx.htm,AA,AE] at ht;exact ht.2,λf hf j4=>?_⟩;obtain ⟨ci,jk,j2⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g2 Xctx.hfm_lt hf,hf⟩);have h1:=congrArg (λx=>x.testBit ci) hz;rw[show uf=o.f from rfl,eq.fu,dif_pos jk,j2,j4,AD] at h1;exact bN h1);have h7:r7 bs uf v=false:=(by rw[show bs=a4 (a3 tm) o.tt from eq.htc,show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from eq.hf];exact Q2 Xctx.hmz Xctx.htm Xctx.hfm (λw hw=>(hs.wok w hw).ws) jg);obtain ⟨r0,jd,j1⟩:=de o v ef;obtain ⟨s1,s2,s3,s4⟩:=Z3 ef jd hs.rep.1 ha hc hb.1;have ch:∀onDup h',J7 o.tt bs uf a c d' pr.1 v onDup h'=h' r0:=λonDup h'=>(by unfold J7;simp only[b8];exact j1 onDup h')
 have fa:beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
  {exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2}
 unfold M4 at a0;simp only[b8] at a0;rw[y3 (ef a ha).symm,y3 (ef c hc).symm] at a0;change rec _ _ (beq uf 0)=true at a0;rw[f2] at a0;simp only[b8] at a0;change rec _ _ (beq bs 0)=true at a0;rw[ey] at a0;change rec _ _ (r7 bs uf v)=true at a0;rw[h7] at a0;simp only[b8] at a0
 have jm:∀(cont:ℕ->ℕ->O),@rec (λ_=>O) (A8 bs uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) (D5 bs uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) d' =
    cont pr.1 pr.2:=λcont=>by
  cases d'<;>simp only[pr,y5,K8,M5]
 change @rec (λ_=>O) _ _ d'=true at a0;rw[jm] at a0
 change @rec (λ_=>O) (ret cur ws)
  (Q8 f (fM tm fm) 2 g e v.length v1 v2 (z+(a.c+c.c)-pr.2-pr.1) a.c c.c a.tt c.tt oa oc xs (J7 o.tt bs uf a c d' pr.1 v) cur ws ret)
  (beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g)=true at a0
 rw[fa] at a0;set z1:=z+(a.c+c.c)-pr.2-pr.1
 have dm:(xs.map (λu=>u.w.tt)).Nodup:=by
  have:xs.map (λu=>u.w.tt)=v.map WS.tt:=(by rw[<- bh,BZ];rfl)
  rw[this];exact hs.rep.1
 have b0:∀u∈xs,u.w.tt∈S/\Q3 tm fm S u:=λu hu=>⟨hs.rep.mem.2 ⟨u.w,bh▸mM hu,rfl⟩,d0 u hu⟩;have cs:∀f,fm.testBit f=true->tm.testBit f=false:=λf hf=>c8 Xctx.htm (Xctx.hfm▸hf);have es:∀onDup h',J7 o.tt bs uf a c d' pr.1 v onDup h'=true->onDup=true\/∃r,h' r=true:=V6 _ _ _ a c d' pr.1 v;have cc:∃c1 w1,k8 f (fM tm fm) 2 g e v.length v1 v2 z1 a.c c.c a.tt c.tt oa oc xs (J7 o.tt bs uf a c d' pr.1 v) ret c1 w1=true:=(by unfold Q8 L2 at a0;cases oa;{exact ⟨cur,ws,a0⟩};{cases oc;{exact ⟨cur,ws,a0⟩};{rcases es _ _ a0 with je|⟨r',hg⟩;{exact ⟨cur,ws,je⟩};{rw[Z4] at hg;exact fc _ _ cur ws _ hg}}});by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).1;simp only[AH] at ca;have e3:=s4.len;simp at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=D2 fc _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ es c1 w1 _ h1;obtain ⟨c3,w3,h3⟩:=K6 fc _ _ g e v.length v1 v2 z1 c.c a.tt c.tt oa xs _ es c2 w2 _ h2;unfold P6 at h3;rw[bT (by omega)] at h3;simp only[b8] at h3;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub (Nat.sub z1 a.c) c.c) g) g=true at e4;rw[e4] at h3
  have q:∀c4 w4,J7 o.tt bs uf a c d' pr.1 v (ret c4 w4) (λv'=>f (z1-a.c-c.c) v' c4 w4 ret)=true ->
      ∃z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=λc4 w4 h4=>by
    rw[ch] at h4;exact ⟨z1-a.c-c.c,r0,c4,w4,ret,h4,ca,λw hw=>(s4.mem hw).imp (λ(he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases e1:beq (Nat.succ v.length) e
  · simp only[e1] at h3;cases h5:beq (add v.length 2) e;{simp only[h5] at h3;exact q c3 w3 h3}
    · simp only[h5] at h3;have jn:v.length+2=e:=qE h5;have e0:=f3 (by omega);have a1:k'≤S.card+1:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=X4 (fun _ h=>h) cs hm hb hl a1 q1 q2;rw[v5] at h3;obtain ⟨j,cb,a2⟩:=G9 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c4,w4,h4⟩:=B4 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        have cd:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,rfl⟩}
        . exfalso;have:=a2 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,
        λhp=>by have:=a2 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exfalso;rcases cb u b2 with h0|h0<;>exact d1 (by simp[h0])}
        . exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
  · simp only[e1] at h3;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:S.card=k':=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=X5 (fun _ h=>h) cs hm hb hl a1 q1 q2;cases ff:m4 a.tt c.tt xs [];{exfalso;obtain ⟨x,hx,y,hy,ew,gs,gk,gc,g0,hh⟩:=P4 a.tt c.tt xs [] (by simpa using dm) (by simp) ff;simp only[BR] at hx hy;exact P7 cm b0 hx hy ew gs gk gc g0 hh}
    · simp only[ff] at h3;rw[v5] at h3;obtain ⟨j,cb,a2⟩:=G9 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c4,w4,h4⟩:=B5 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        have cd:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,rfl⟩}
        . exfalso;have:=a2 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,
        λhp=>by have:=a2 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exfalso;rcases cb u b2 with h0|h0<;>exact d1 (by simp[h0])}
        . exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).1;simp only[AH,AG,AU] at ca;have e3:=s2.len;simp only[AH,AG] at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;unfold L4 at h1;rw[hj q2] at h1;simp only[b8] at h1;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub z1 a.c) g) g=true at e4;rw[e4] at h1
  have q:∀(onDup:O) (k':ℕ->J ℕ->O) c2 w2,J7 o.tt bs uf a c d' pr.1 v onDup (λr=>Q7 c.tt r (λv'=>f (z1-a.c) v' c2 w2 k'))=true ->
      ∃z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=λonDup k' c2 w2 h2=>by
    rw[ch,U7] at h2;exact ⟨z1-a.c,r0.filter (λw=>!beq w.tt c.tt),c2,w2,k',h2,ca,λw hw=>(s2.mem hw).imp (λ(he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases eb:beq v.length e
  · simp only[eb] at h1;cases e1:beq (Nat.succ v.length) e;{simp only[e1] at h1;exact q _ _ c1 w1 h1}
    · simp only[e1] at h1;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=L0 (fun _ h=>h) cs hm hb hl a1 q1 q2;rw[j5] at h1;obtain ⟨j,cb,a2⟩:=t6 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c2,w2,h2⟩:=B4 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸ha);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        . exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,λhp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        . exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
  · simp only[eb] at h1;obtain ⟨e0,h6⟩:=hv (qE eb);have a1:S.card=k'+1:=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=x4 (fun _ h=>h) cs hm hb hl a1 q1 q2;cases ex:g1 v1 v2 a.tt;{exfalso;obtain ⟨x,hx,y,hy,ew,gs,gc,hh⟩:=h6 a.tt ex;exact p8 cm b0 hx hy ew gs gc hh}
    · simp only[ex] at h1;rw[j5] at h1;obtain ⟨j,cb,a2⟩:=t6 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c2,w2,h2⟩:=B5 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸ha);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        . exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,λhp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        . exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).1;simp only[AH,AG,AU] at ca;have e3:=s3.len;simp only[AH,AG] at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=D2 fc _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ es c1 w1 _ h1;unfold L3 at h2;rw[hq q1] at h2;simp only[b8] at h2;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub z1 c.c) g) g=true at e4;rw[e4] at h2
  have q:∀(onDup:O) (k':ℕ->J ℕ->O) c3 w3,J7 o.tt bs uf a c d' pr.1 v onDup (λr=>Q7 a.tt r (λv'=>f (z1-c.c) v' c3 w3 k'))=true ->
      ∃z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=λonDup k' c3 w3 h3=>by
    rw[ch,U7] at h3;exact ⟨z1-c.c,r0.filter (λw=>!beq w.tt a.tt),c3,w3,k',h3,ca,λw hw=>(s3.mem hw).imp (λ(he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases eb:beq v.length e
  · simp only[eb] at h2;cases e1:beq (Nat.succ v.length) e;{simp only[e1] at h2;exact q _ _ c2 w2 h2}
    · simp only[e1] at h2;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=L0 (fun _ h=>h) cs hm hb.symm hl a1 q2 q1;rw[j5] at h2;obtain ⟨j,cb,a2⟩:=t6 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c3,w3,h3⟩:=B4 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸hc);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        . exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,λhp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        . exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
  · simp only[eb] at h2;obtain ⟨e0,h6⟩:=hv (qE eb);have a1:S.card=k'+1:=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=x4 (fun _ h=>h) cs hm hb.symm hl a1 q2 q1;cases ex:g1 v1 v2 c.tt;{exfalso;obtain ⟨x,hx,y,hy,ew,gk,g0,hh⟩:=h6 c.tt ex;exact p8 cm b0 hx hy ew gk g0 hh}
    · simp only[ex] at h2;rw[j5] at h2;obtain ⟨j,cb,a2⟩:=t6 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c3,w3,h3⟩:=B5 cm Xctx.fx Xctx.fy
       (λe he=>(d0 e (j.subset (mL _ he))).1)
       (λx hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸hc);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        . exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (λe he=>⟨(b0 e (j.subset (mR _ he))).1,λhp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (λx cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        . exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).1;simp only[AG,AU] at ca;unfold Q8 L2 at a0;rw[hq q1,hj q2,ch,Z4] at a0;exact ⟨z1,r0.filter (λw=>!(beq w.tt a.tt||beq w.tt c.tt)),cur,ws,_,a0,ca,λw hw=>(s1.mem hw).imp (λ(he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
lemma M0{e n:ℕ}{h:B0}(z:∀a c r oc d tt,e6 (h a c r oc d tt)){ax cx:XS}{d':O}{cur:ℕ}{ws:J ℕ}{k:ℕ->J ℕ->O}(h0:¬(n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true/\(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)(h1:¬(n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true\/(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)(j:(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 h) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 h) (N2 h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃q m k1,h ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) q m k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at h0 h1 j ⊢;cases b1:ble n e
 · simp only[b1] at j;obtain ⟨r,oc⟩:=h0 (fun v=>by rw[bT v] at b1;exact bN b1);unfold N4 v0 at j;dsimp only at j;cases d';{simp only[AG] at r oc ⊢;rw[r,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at r oc ⊢
     have h2:∃q m,A4 h a c ya yc k q m=true:=by
       cases p1:beq (land xa c.tc) xa<;>simp only[p1] at j
       {exact ⟨cur,ws,j⟩}
       · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at j
         {exact ⟨cur,ws,j⟩};{exact z a c true true false _ cur ws _ j}
     obtain ⟨q,m,h2⟩:=h2;unfold A4 at h2;rw[r,oc] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩
 · simp only[b1] at j;cases b2:ble (Nat.succ n) e
   · simp only[b2] at j;have t:=h1 (fun v=>by rw[bT v] at b2;exact bN b2);unfold N3 u9 at j;dsimp only at j;cases d'
     · simp only[AG] at t ⊢;rcases t with r|oc;{rw[r] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
       · cases oa':beq (land xa c.tc) xa<;>rw[oa'] at j<;>dsimp only at j
         {rw[oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩};{exact ⟨cur,ws,_,j⟩}
     · simp only[AH] at t ⊢
       have h2:∃q m,A3 h a c ya yc k q m=true:=by
         cases p1:beq (land xa c.tc) xa<;>simp only[p1] at j
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at j
           {exact ⟨cur,ws,j⟩};{exact z a c false true false _ cur ws _ j}
         {exact z a c true _ false _ cur ws _ j}
       obtain ⟨q,m,h2⟩:=h2;unfold A3 at h2;rcases t with r|oc;{rw[r] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩};{exact ⟨q,m,k,h2⟩}
   {simp only[b2] at j;unfold N2 at j;dsimp only at j;cases d';{exact ⟨cur,ws,_,j⟩};{obtain ⟨q,m,h2⟩:=z a c _ _ false _ cur ws _ j;exact ⟨q,m,k,h2⟩}}
lemma H0{lb H e n:ℕ}{h:x7}(hh:∀nl a c oa oc d tt,e6 (h nl a c oa oc d tt)){ax cx:XS}{d':O}{cur:ℕ}{ws:J ℕ}{k:ℕ->J ℕ->O}(c2:lb≤j8 ax.w.r cx.w.r d')(a0:hb H (j8 ax.w.r cx.w.r d')=true)(h0:¬(n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true/\(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)(h1:¬(n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true\/(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)(j:(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H h) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H h) (C6 lb H h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃z q k1,h (j8 ax.w.r cx.w.r d'+1) ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) z q k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at c2 a0 h0 h1 j ⊢;have a1:=bT c2
 have a2:∀(fn:ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀gk,e6 (fn gk))->∀cur ws v,(st (r5 a.r c.r false) λgk=>rec (v cur ws) (rec (v cur ws) (fn gk cur ws v) (hb H gk)) (ble lb gk))=true->∃z q,v z q=true:=
   λfn c3 c0 t v m=>by
     simp only[b8] at m;cases b:ble lb (r5 a.r c.r false)<;>simp only[b] at m
     {exact ⟨c0,t,m⟩};{cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at m;exact ⟨c0,t,m⟩;exact c3 _ c0 t v m}
 cases b1:ble n e
 · simp only[b1] at j;obtain ⟨oa,oc⟩:=h0 (fun bs=>by rw[bT bs] at b1;exact bN b1);unfold D0 K2 at j;dsimp only at j;cases d';{simp only[AG,b8,F0,a1,a0] at oa oc j ⊢;unfold v0 at j;rw[oa,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at oa oc ⊢
     have h2:∃z q,C9 lb H h a c ya yc k z q=true:=
       a2 (λgk c0 t v=>v0 (h (Nat.succ gk)) a c xa xc v c0 t) (λgk c0 t v m=>by
         unfold v0 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
         {exact ⟨c0,t,m⟩}
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
           {exact ⟨c0,t,m⟩}
           . exact hh _ a c true true false _ c0 t v m) cur ws _ j
     obtain ⟨z,q,h2⟩:=h2;unfold C9 A4 at h2;simp only[b8,F0,a1,a0] at h2;rw[oa,oc] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩
 · simp only[b1] at j;cases b2:ble (Nat.succ n) e
   · simp only[b2] at j;have b0:=h1 (fun bs=>by rw[bT bs] at b2;exact bN b2);unfold C8 K1 at j;dsimp only at j;cases d'
     · simp only[AG,b8,F0,a1,a0] at b0 j ⊢;unfold u9 at j;rcases b0 with oa|oc;{rw[oa] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
       · cases oa':beq (land xa c.tc) xa<;>rw[oa'] at j<;>dsimp only at j
         {rw[oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩};{exact ⟨cur,ws,_,j⟩}
     · simp only[AH] at b0 ⊢
       have h2:∃z q,C7 lb H h a c ya yc k z q=true:=
         a2 (λgk c0 t v=>u9 (h (Nat.succ gk)) a c xa xc v c0 t) (λgk c0 t v m=>by
           unfold u9 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
           · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
             {exact ⟨c0,t,m⟩};{exact hh _ a c false true false _ c0 t v m}
           . exact hh _ a c true _ false _ c0 t v m) cur ws _ j
       obtain ⟨z,q,h2⟩:=h2;unfold C7 A3 at h2;simp only[b8,F0,a1,a0] at h2;rcases b0 with oa|oc;{rw[oa] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩};{exact ⟨z,q,k,h2⟩}
   · simp only[b2] at j;unfold C6 K0 at j;dsimp only at j;cases d';{simp only[AG,b8,F0,a1,a0] at j ⊢;exact ⟨cur,ws,_,j⟩}
     · have h2:∃ z q,C5 lb H h a c ya yc k z q=true:=
         a2 (λgk c0 t v=>h (Nat.succ gk) a c _ _ false _ c0 t v) (λgk=>hh _ a c _ _ false _) cur ws _ j
       obtain ⟨z,q,h2⟩:=h2;unfold C5 W0 at h2;simp only[b8,F0,a1,a0] at h2;exact ⟨z,q,k,h2⟩
lemma t7{S q:I ℕ}{ax cx:XS}{d':O}{k k' z e:ℕ}{v:J WS}(hs:F3 mz tm fm P (k+1) z v S)(hm:H7 Z0 mz tm (k'+1) S)(b0:q.card≤e)(hb:Bi Z0 d' ax.w.tt cx.w.tt S q)(hl:k6 Z0 mz tm k' q)(ha:ax.w∈v)(hc:cx.w∈v)(c0:Q3 tm fm S ax)(bh:Q3 tm fm S cx) : (ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true)/\(cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)/\(¬(v.length≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true/\(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true)/\(¬(v.length+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/
  (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true):=by
 have fa:ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true:=λh=>(by cases d';exact Q0 Xctx.htm Xctx.hfm (hs.wok _ hc).ws c0 hb hl h;exact T3 Xctx.htm Xctx.hfm (hs.wok _ hc).ws c0 hb hl h);have fc:cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true:=λh=>(by cases d';exact Q0 Xctx.htm Xctx.hfm (hs.wok _ ha).ws bh hb.symm hl h;exact T3 Xctx.htm Xctx.hfm (hs.wok _ ha).ws bh hb.symm hl h);have a0:op d' ax.w.tt cx.w.tt∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));obtain ⟨c3,U,e1,e2,_⟩:=hb;have t:op d' ax.w.tt cx.w.tt∉U:=λh=>a0 (by rw[e1];simp[h]);have b2:ax.w.tt≠op d' ax.w.tt cx.w.tt:=λe=>a0 (by rw[<- e,e1];simp);have b1:cx.w.tt≠op d' ax.w.tt cx.w.tt:=λe=>a0 (by rw[<- e,e1];simp);have j:=hs.rep.card;have c2:ax.w.tt∈q->v.length≤q.card:=λc=>(by have a2:ax.w.tt∈U:=(by rw[e2,CJ] at c;exact c.resolve_left b2);have eS:S=insert cx.w.tt U:=(by rw[e1,insert_comm,insert_eq_of_mem a2]);have h1:=card_insert_le cx.w.tt U;rw[e2,card_insert_of_notMem t];rw[eS] at j;omega);have c1:cx.w.tt∈q->v.length≤q.card:=λm=>(by have a1:cx.w.tt∈U:=(by rw[e2,CJ] at m;exact m.resolve_left b1);have eS:S=insert ax.w.tt U:=(by rw[e1,insert_eq_of_mem a1]);have h1:=card_insert_le ax.w.tt U;rw[e2,card_insert_of_notMem t];rw[eS] at j;omega);have bs:ax.w.tt∈q->cx.w.tt∈q->v.length+1≤q.card:=λc m=>(by have a2:ax.w.tt∈U:=(by rw[e2,CJ] at c;exact c.resolve_left b2);have a1:cx.w.tt∈U:=(by rw[e2,CJ] at m;exact m.resolve_left b1);have eS:S=U:=(by rw[e1,insert_eq_of_mem a1,insert_eq_of_mem a2]);rw[e2,card_insert_of_notMem t,<- eS,j]);refine ⟨fa,fc,λr=>⟨fa (λc=>r (lTr (c2 c) b0)),fc (λm=>r (lTr (c1 m) b0))⟩,λr=>?_⟩;by_cases c:ax.w.tt∈q;{exact lR (fc (λm=>r (lTr (bs c m) b0)))};{exact lI (fa c)}
lemma C4{k k' n y:ℕ}{S S1:I ℕ}{d:O}{a b:ℕ}{xs:J XS}(hn:S.card=n)(hm:H7 Z0 mz tm (k'+1) S)(hk:k'+1≤k)(hb:Bi Z0 d a b S S1)(hl:k6 Z0 mz tm k' S1)(q:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e)(hy:y=0\/(y=1/\n=k/\∀u,∃x∈xs,∃z∈xs,x.w.tt≠z.w.tt/\x.w.tt≠u/\z.w.tt≠u/\v9 x z=true)) :
   S1.card≤k-y:=by
 have hs:=(hb.min hl hm.2).size;rcases hy with rfl|⟨rfl,rfl,r⟩;{omega}
 · by_cases cc:k'+1<S.card;{omega}
   · have bh:S.card=k'+1:=by omega
     have j:∀f,fm.testBit f=true->tm.testBit f=false:=λf hf=>c8 Xctx.htm (Xctx.hfm▸hf);have a0:op d a b∉S:=λh=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));obtain ⟨a2,U,e1,t,_⟩:=hb;have b2:op d a b∉U:=λh=>a0 (by rw[e1];simp[h]);have cb:a≠op d a b:=λe=>a0 (by rw[<- e,e1];simp);have ca:b≠op d a b:=λe=>a0 (by rw[<- e,e1];simp)
     have c:a∉S1:=λb0=>by
      by_cases m:b∈S1
      · have ax:a∈U:=by rw[t,CJ] at b0;exact b0.resolve_left cb
        have a1:b∈U:=(by rw[t,CJ] at m;exact m.resolve_left ca);have eS:S=U:=(by rw[e1,insert_eq_of_mem a1,insert_eq_of_mem ax]);rw[t,card_insert_of_notMem b2,<- eS] at hs;omega
      {obtain ⟨f0,bs,c0,Pi0,b1⟩:=x4 (λ_ h=>h) j hm ⟨a2,U,e1,t,U5 _ _ _⟩ hl bh b0 m;obtain ⟨x,hx,z,hz,v,c5,c3,hh⟩:=r a;exact p8 b1 q hx hz v c5 c3 hh}
     have hb_out:b∉S1:=λm=>by
      obtain ⟨f0,bs,c0,Pi0,b1⟩:=x4 (λ_ h=>h) j hm
        ⟨a2.symm,U,by rw[insert_comm];exact e1,by rw[r9];exact t,U5 _ _ _⟩ hl bh m c
      obtain ⟨x,hx,z,hz,v,c4,c2,hh⟩:=r b;exact p8 b1 q hx hz v c4 c2 hh
     have ax:a∉U:=λh=>c (by rw[t];simp[h]);have a1:b∉U:=λh=>hb_out (by rw[t];simp[h]);have c1:S.card=U.card+2:=(by rw[e1,card_insert_of_notMem (by simp[a2,ax]),card_insert_of_notMem a1]);rw[t,card_insert_of_notMem b2];omega
lemma Y8{R:ℕ->ℕ}{ls0:ℕ}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(cc:∀s z v,e6 (f s z v)){e n v1 v2 z k k':ℕ}{v:J WS}{xs:J XS}{S S':I ℕ}{x y:ℕ}{d':O}(hs:F3 mz tm fm P (k+1) z v S)(hm:H7 Z0 mz tm (k'+1) S)(hk:k'≤k)(hn:n=v.length)(bs:xs.map XS.w=v)(m:∀a∈xs,Q3 tm fm S a)(cd:S'.card≤e)(dm:n=e->n=k+1/\∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)(d2:n<e->e=k+1)(cb:Bi R d' x y S S')(hl:k6 Z0 mz tm k' S')(cm:jc R v)(ch:ls0=0\/x=ls0\/y=ls0\/ls0<op d' x y){cur:ℕ}{ws:J ℕ}{ret:ℕ->J ℕ->O}(hp:y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e n v1 v2 z v xs ret cur ws=true) : ∃z' r c1 w1 k1,f (op d' x y) z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
     ∀w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 cb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 cb.sub.2.1;obtain ⟨ax,a2,rfl⟩:=mP1 (bs.symm▸ha);obtain ⟨cx,a1,rfl⟩:=mP1 (bs.symm▸hc);have c0:Bi Z0 d' ax.w.tt cx.w.tt S S':=cb.rel λ_ _ _ _=>U5 _ _ _;have e1:ax.w.r=0\/cx.w.r=0:=(by obtain ⟨_,_,_,_,e3⟩:=cb;rcases e3 with h1|h1;{rcases cm ax.w ha with h2|h2;exact lI h2;exact lI (h2.trans h1)};{rcases cm cx.w hc with h2|h2;exact lR h2;exact lR (h2.trans h1)});have e2:ax≠cx:=λe'=>cb.1 (congrArg (λu:XS=>u.w.tt) e')
 set j:B0:=@rec (λ_=>B0)
   (W7 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e v.length v1 v2 z v xs)
   (W6 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e v.length v1 v2 z v xs)
   (beq ls0 0)
 have ca:∀a' c' oa oc d tt,e6 (j a' c' oa oc d tt):=by
   cases c5:beq ls0 0<;>simp only[j,c5]
   {exact λa' c' oa oc d tt=>S9 cc g e v.length v1 v2 z v xs a' c' oa oc d tt};{exact λa' c' oa oc d tt=>S8 cc g e v.length v1 v2 z v xs a' c' oa oc d tt}
 have t:∀ {u1 u2:WS} {oa oc:O} {c1:ℕ} {w1:J ℕ} {k1:ℕ->J ℕ->O}, (ls0=0\/u1.tt=ls0\/u2.tt=ls0\/ls0<op d' u1.tt u2.tt) -> j u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true -> M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1)
      (f (op d' u1.tt u2.tt)) g e v.length v1 v2 z v xs u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true:=by
   intro u1 u2 oa oc c1 w1 k1 q a0;simp only[j] at a0;cases c5:beq ls0 0<;>simp only[c5] at a0
   {unfold W7 at a0;simp only[b8,bw q] at a0;exact a0};{unfold W6 at a0;simp only[b8] at a0;exact a0}
 have b0:∀{fP:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O},(∀u1 u2,e6 (fP u1 u2))->E0 fP xs ret cur ws=true->(∃c1 w1 k1,fP ax cx c1 w1 k1=true)\/(∃c1 w1 k1,fP cx ax c1 w1 k1=true):=λhC q=>ay hC q a2 a1 e2 e1
 have bh:(∃c1 w1 k1,(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 j) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 j) (N2 j) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃c1 w1 k1,(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 j) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 j) (N2 j) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   have q:C3 j e v.length xs ret cur ws=true:=(by unfold y9 at hp;cases c5:beq ls0 0<;>simp only[j,c5] at hp ⊢<;>exact hp)
   unfold C3 at q;cases b1:ble v.length e<;>simp only[b1] at q ⊢
   {exact b0 (S6 ca) q}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at q ⊢
     {exact b0 (S5 ca) q};{exact b0 (S4 ca) q}
 rcases bh with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,d0⟩:=t7 Xctx hs hm cd c0 hl ha hc (m ax a2) (m cx a1);obtain ⟨c2,w2,k2,h2⟩:=M0 Xctx ca h0 d0 h1;exact t8 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0 hl ha hc (m ax a2) (m cx a1) fa fc (t ch h2)}
 · have cs:ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0<op d' cx.w.tt ax.w.tt:=by
     rw[r9];rcases ch with h'|h'|h'|h';exacts [lI h',lR (lR (lI h')),lR (lI h'),lR (lR (lR h'))]
   obtain ⟨fc,fa,h0,d0⟩:=t7 Xctx hs hm cd c0.symm hl hc ha (m cx a1) (m ax a2);obtain ⟨c2,w2,k2,h2⟩:=M0 Xctx ca h0 d0 h1;obtain ⟨z',r,c3,w3,k3,e0,d1,c4⟩:=t8 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0.symm hl hc ha (m cx a1) (m ax a2) fc fa (t cs h2);rw[r9] at e0 c4;exact ⟨z',r,c3,w3,k3,e0,d1,c4⟩
lemma N5{R:ℕ->ℕ}{lb H:ℕ}{f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O}(cc:∀nl z v,e6 (f nl z v)){e n v1 v2 z k k':ℕ}{v:J WS}{xs:J XS}{S S':I ℕ}{x y:ℕ}{d':O}(hs:F3 mz tm fm P (k+1) z v S)(hm:H7 Z0 mz tm (k'+1) S)(hk:k'≤k)(hn:n=v.length)(b0:xs.map XS.w=v)(h:∀a∈xs,Q3 tm fm S a)(c4:S'.card≤e)(d1:n=e->n=k+1/\∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)(d0:n<e->e=k+1)(a2:Bi Z0 d' x y S S')(hl:k6 Z0 mz tm k' S')(j:∀w∈v,w.r=R w.tt)(e0:R x≠0)(dm:R y≠0)(e1:lb≤j8 (R x) (R y) d')(e2:hb H (j8 (R x) (R y) d')=true){cur:ℕ}{ws:J ℕ}{ret:ℕ->J ℕ->O}(hp:v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H f g e n v1 v2 z v xs ret cur ws=true) : ∃z' r c1 w1 k1,f (j8 (R x) (R y) d'+1) z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
     ∀w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 a2.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 a2.sub.2.1;obtain ⟨ax,t,rfl⟩:=mP1 (b0.symm▸ha);obtain ⟨cx,q,rfl⟩:=mP1 (b0.symm▸hc);have ch:ax.w.r≠0:=(by rw[j ax.w ha];exact e0);have cd:cx.w.r≠0:=(by rw[j cx.w hc];exact dm);have cb:ax≠cx:=λe'=>a2.1 (congrArg (λu:XS=>u.w.tt) e');have c5:lb≤j8 ax.w.r cx.w.r d':=(by rw[j ax.w ha,j cx.w hc];exact e1);have ca:hb H (j8 ax.w.r cx.w.r d')=true:=(by rw[j ax.w ha,j cx.w hc];exact e2);set m:x7:=λnl=>M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) (f nl) g e v.length v1 v2 z v xs;have bs:∀nl a' c' oa oc d tt,e6 (m nl a' c' oa oc d tt):=λnl a' c' oa oc d tt=>G4 (cc nl) g e v.length v1 v2 z v xs a' c' oa oc d tt
 have a1:(∃c1 w1 k1,(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H m) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H m) (C6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃c1 w1 k1,(@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H m) (@rec (λ_=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H m) (C6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   unfold v8 at hp;cases b1:ble v.length e<;>simp only[b1] at hp ⊢
   {exact J9 (M3 bs) hp t q cb ch cd}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at hp ⊢
     {exact J9 (M2 bs) hp t q cb ch cd};{exact J9 (M1 bs) hp t q cb ch cd}
 rcases a1 with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,cm⟩:=t7 Xctx hs hm c4 a2 hl ha hc (h ax t) (h cx q);obtain ⟨c2,w2,k2,h2⟩:=H0 Xctx bs c5 ca h0 cm h1;obtain ⟨z',r,c3,w3,k3,c0,bh,a0⟩:=t8 Xctx (cc _) hs hm hk rfl b0 h c4 d1 d0 a2 hl ha hc (h ax t) (h cx q) fa fc h2;rw[j ax.w ha,j cx.w hc] at c0;exact ⟨z',r,c3,w3,k3,c0,bh,a0⟩}
 · have cs:lb≤j8 cx.w.r ax.w.r d':=by rw[L5];exact c5
   have d2:hb H (j8 cx.w.r ax.w.r d')=true:=(by rw[L5];exact ca);obtain ⟨fc,fa,h0,cm⟩:=t7 Xctx hs hm c4 a2.symm hl hc ha (h cx q) (h ax t);obtain ⟨c2,w2,k2,h2⟩:=H0 Xctx bs cs d2 h0 cm h1;obtain ⟨z',r,c3,w3,k3,c0,bh,a0⟩:=t8 Xctx (cc _) hs hm hk rfl b0 h c4 d1 d0 a2.symm hl hc ha (h cx q) (h ax t) fc fa h2;rw[L5,j ax.w ha,j cx.w hc] at c0;rw[r9] at a0;exact ⟨z',r,c3,w3,k3,c0,bh,a0⟩
theorem ba:∀(a0:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  H3 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k ls0 z v cur ws ret=true ->
  F3 mz tm fm P k z v S->jc R v ->
  ∀k'≤k,X7 mz tm R ls0 k' S->(∀q<k',¬x9 Z0 mz tm q (C mz S))->False:=by
 intro a0;induction a0 with
 | zero=>intro _ _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ a0 ih=>
  intro R k ls0 z v S cur ws ret c h hs bs k' hk hc a2;have c3:H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (a0+1) k ls0 z v cur ws ret = st (E9 v) (λn=>@rec (λ_=>O) (m8 c v cur ws ret λxs=>B1 c 2 (Nat.succ k) n xs cur ws ret λy v1 v2 c1 w1=>st (Nat.sub k 1) λk1=>st (Nat.sub k y) λe=>y9 c 2 (a7 (a3 tm) (a3 fm) P 1) ls0 (H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k1) g e n v1 v2 z v xs ret c1 w1) false (ble n 1)):=rfl;rw[c3,b8,P5] at h;cases h0:ble v.length 1
  · rw[h0] at h;have eb:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have cm:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f ca=>hc.live.cov ca.1 (c8 Xctx.htm (Xctx.hfm▸ca.2));obtain ⟨xs,d1,ax,bh⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) cm (cur:=cur) (ws:=ws) (ret:=ret);rw[d1] at h;have c5:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,d0,c0,Pi0,a1,hj⟩:=H7.ks (fun _ h=>h) c5 hc.live a2
    have cd:(xs.map (λe=>e.w.tt)).Nodup:=by
     have:xs.map (λe=>e.w.tt)=v.map WS.tt:=(by rw[<- ax,BZ];rfl)
     rw[this];exact hs.rep.1
    have b1:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,bh e he⟩;have b2:KS tm fm S (j+(k-k')) f0 d0 c0 Pi0:=⟨a1.own,a1.fk,a1.fp,a1.s1,a1.s2,a1.fq,a1.s3,λx hx=>lTr (a1.lab x hx) (Nat.le_add_right _ _)⟩;refine C1 b2 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) cd (λe he=>b9.of_XOk b2 (b1 e he).1 (b1 e he).2) (λx hx=>by obtain ⟨w,d2,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,e3,rfl⟩:=mP1 (ax.symm▸d2);exact ⟨e,e3,rfl⟩) (λy v1 v2 c1 w1 hy dm hF=>?_) h;simp only[b8] at hF
    cases hc with
    | stop hcard1 _=>have:=hs.rep.card;omega
    | @bi ls0' k0 d a b S S1 cs cc hc1=>
     obtain ⟨k,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩;have b0:Bi Z0 d a b S S1:=cs.rel λ_ _ _ _=>U5 _ _ _;have ea:=C4 (y:=y) Xctx hs.rep.card ⟨b0.live hc1.live,a2⟩ hk b0 hc1.live b1 (by rcases hy with rfl|⟨rfl,ch,cx⟩;exact lI rfl;exact lR ⟨rfl,by omega,cx⟩);have e1:v.length=k+1-y->v.length=k+1/\∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=λe4=>(by rcases hy with rfl|⟨rfl,ch,_⟩;exact ⟨by omega,dm⟩;omega)
     have e0:v.length<k+1-y->k+1-y=k+1:=λe4=>by rcases hy with rfl|⟨rfl,ch,_⟩<;>omega
     obtain ⟨z',r,c2,w2,k2,e2,cb,c4⟩:=Y8 Xctx (G5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k) hs ⟨b0.live hc1.live,a2⟩ (by omega) rfl ax bh ea e1 e0 cs hc1.live bs cc hF;exact ih R k (op d a b) z' r S1 c2 w2 k2 e2 cb (λw hw=>(c4 w hw).elim (λe=>lI e.2) (bs w)) k0 (by omega) hc1 (b0.min hc1.live a2).2
  {rw[h0] at h;exact bN h}
lemma E8 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:J WS} {t:J XS} {S:I ℕ} (hs:F3 mz tm fm P k z v S) (ax:∀w∈v,w.r=R w.tt) (d0:2≤v.length) (a2:t.map XS.w=v) (a1:∀a∈t,Q3 tm fm S a) {k':ℕ} (hk:k'≤k) (d1:k'≤K) (cc:k6 R mz tm k' S) (cb:∀q<k',¬x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+1=k+1/\∀u,∃a∈t,∃b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) (c4:∀u,g1 v1 v2 u=false->∃a∈t,∃b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
  (ca:let c3:=fM tm fm
   y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0
    (H3 c3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v t ret cur ws=true):False:=by
 have c:∀q<k',¬x9 Z0 mz tm q (C mz S):=λq hq c5=>cb q hq (c5.mono le_rfl (R7 Set.subset_union_right));have a0:=Z7 k' R 0 S ⟨cc,c⟩ (gm R mz tm k' S);have b1:∀e∈t,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,a2▸mM he,rfl⟩,a1 e he⟩
 cases a0 with
 | stop hcard1 _=>have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 c0 bh hc1=>
  obtain ⟨k,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩;have j:Bi Z0 d a b S S1:=c0.rel λ_ _ _ _=>U5 _ _ _;have cx:=C4 (y:=y) Xctx hs.rep.card ⟨j.live hc1.live,c⟩ hk j hc1.live b1 (by rcases hy with rfl|⟨rfl,bs,c1⟩;exact lI rfl;exact lR ⟨rfl,by omega,c1⟩);have ch:v.length=k+1-y->v.length=k+1/\∀u,g1 v1 v2 u=false->∃a∈t,∃b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=λcs=>(by rcases hy with rfl|⟨rfl,bs,_⟩;exact ⟨by omega,c4⟩;omega)
  have cd:v.length<k+1-y->k+1-y=k+1:=λcs=>by rcases hy with rfl|⟨rfl,bs,_⟩<;>omega
  obtain ⟨z',r,c2,w2,k2,cm,b2,b0⟩:=Y8 Xctx (G5 (fM tm fm) (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K k) hs ⟨j.live hc1.live,c⟩ (by omega) rfl a2 a1 cx ch cd c0 hc1.live (λw hw=>lR (ax w hw)) bh ca;exact ba Xctx K R k (op d a b) z' r S1 c2 w2 k2 cm b2 (λw hw=>(b0 w hw).elim (λe=>lI e.2) (λh=>lR (ax w h))) k0 (by omega) hc1 (j.min hc1.live c).2
theorem Z8{R:ℕ->ℕ}(fx:∀x,R x≤MAXR)(e4:MAXR≤15)(c3:∀x y,R x≠0->R x=R y->x=y){K:ℕ} : ∀(a0 k lb z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  K5 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k lb z v cur ws ret=true ->
  F3 mz tm fm P k z v S->(∀w∈v,w.r=R w.tt) ->
  ∀k'≤k,k'≤K->B7 R lb mz tm k' S ->
  (∀q<k',¬x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 have cc:∀x,R x≤15:=λx=>lTr (fx x) e4
 intro a0;induction a0 with
 | zero=>intro _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ a0 ih=>
  intro k lb z v S cur ws ret c h hs bh k' hk ex hl b2;have cd:K5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K (a0+1) k lb z v cur ws ret = st (E9 v) (λn=>@rec (λ_=>O) (m8 c v cur ws ret λxs=>B1 c 2 (Nat.succ k) n xs cur ws ret λy v1 v2 c1 w1=>st (Nat.sub k 1) λk1=>st (Nat.sub k y) λe=>v8 c 2 (a7 (a3 tm) (a3 fm) P 1) lb FF (K5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k1) g e n v1 v2 z v xs (y9 c 2 (a7 (a3 tm) (a3 fm) P 1) 0 (H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K k1) g e n v1 v2 z v xs ret) c1 w1) false (ble n 1)):=rfl;rw[cd,b8,P5] at h;cases h0:ble v.length 1
  · rw[h0] at h;have dm:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have b1:H7 Z0 mz tm k' S:=⟨hl.toZ0,fun q hq ef=>b2 q hq (ef.mono le_rfl (R7 Set.subset_union_right))⟩;have e0:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f cx=>hl.toZ0.cov cx.1 (c8 Xctx.htm (Xctx.hfm▸cx.2));obtain ⟨xs,eb,a1,b0⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) e0 (cur:=cur) (ws:=ws) (ret:=ret);rw[eb] at h;have cm:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,ea,c0,Pi0,a2,hj⟩:=H7.ks (fun _ h=>h) cm hl.toZ0 b1.2
    have d1:(xs.map (λe=>e.w.tt)).Nodup:=by
      have:xs.map (λe=>e.w.tt)=v.map WS.tt:=(by rw[<- a1,BZ];rfl)
      rw[this];exact hs.rep.1
    have ax:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,a1▸mM he,rfl⟩,b0 e he⟩;have c4:KS tm fm S (j+(k-k')) f0 ea c0 Pi0:=⟨a2.own,a2.fk,a2.fp,a2.s1,a2.s2,a2.fq,a2.s3,λx hx=>lTr (a2.lab x hx) (Nat.le_add_right _ _)⟩;refine C1 c4 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) d1 (λe he=>b9.of_XOk c4 (ax e he).1 (ax e he).2) (λx hx=>by obtain ⟨w,ec,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,fa,rfl⟩:=mP1 (a1.symm▸ec);exact ⟨e,fa,rfl⟩) (λy v1 v2 c1 w1 hy cs hF=>?_) h;simp only[b8] at hF;rcases dg cc c3 hl b2 with hlR|⟨k0,d,a,b,S1,rfl,ha,ff,ew,bs,ca⟩;{obtain ⟨c2,w2,eq⟩:=v7 (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 (k-1)) g (k-y) v.length v1 v2 z v xs c1 w1 _ hF;exact E8 Xctx hs bh dm a1 b0 hk ex hlR b2 hy cs eq}
    · obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have fn:=C4 (y:=y) Xctx hs.rep.card b1 hk bs ca.toZ0 ax (by rcases hy with rfl|⟨rfl,d2,e3⟩;exact lI rfl;exact lR ⟨rfl,by omega,e3⟩);have f1:v.length=k+1-y->v.length=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun fc=>(by rcases hy with rfl|⟨rfl,d2,_⟩;exact ⟨by omega,cs⟩;omega)
      have ey:v.length<k+1-y->k+1-y=k+1:=λfc=>by rcases hy with rfl|⟨rfl,d2,_⟩<;>omega
      have c5:R a≠R b:=λe=>bs.1 (c3 a b ha e);have cb:hb FF (j8 (R a) (R b) d)=true:=du _ (z5 (by omega) (fx a) (by omega) (fx b) c5);obtain ⟨z',r,c2,w2,k2,f3,d0,ch⟩:=N5 Xctx (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k) hs b1 (by omega) rfl a1 b0 fn f1 ey bs ca.toZ0 bh ha ff ew cb hF;have f2:R (op d a b)=0:=(by by_contra es;refine b2 k0 (by omega) (ca.toZ0.sol.mono le_rfl λx hx=>?_);have hx':=bs.sub.2.2 hx;rcases fI1 hx' with rfl|hx';exact lI (lI es);exact lI (lR hx'));exact ih k (j8 (R a) (R b) d+1) z' r S1 c2 w2 k2 f3 d0 (λw hw=>(ch w hw).elim (λ⟨e1,e2⟩=>by rw[e1,e2,f2]) (bh w)) k0 (by omega) (by omega) ca (W9 bs b2)
  {rw[h0] at h;exact bN h}
lemma L7 {K H2 ph2 k lb z:ℕ} {v:J WS} {S:I ℕ} {k' cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
   (c:let q:=fM tm fm
    M9 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K H2 ph2 k lb z v cur ws ret=true)
   (hs:F3 mz tm fm P k z v S) (hk:k'≤k) (a0:H7 Z0 mz tm k' S) :
   let q:=fM tm fm
   ∃xs y v1 v2 c1 w1,2≤v.length/\xs.map XS.w=v/\(∀a∈xs,Q3 tm fm S a) /\
    (y=0\/(y=1/\v.length+1=k+1/\∀u,∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) /\
    (∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\
    v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H2
     (K5 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K K (k-1)) g (k-y) v.length v1 v2 z v xs
     (@rec (λ_=>ℕ->J ℕ->O) ret (y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 (H3 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v xs ret) (beq ph2 1))
     c1 w1=true:=by
 intro q;unfold M9 at c;dsimp only at c;rw[b8,P5] at c;cases h0:ble v.length 1
 · rw[h0] at c;have bh:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have bs:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f b1=>a0.1.cov b1.1 (c8 Xctx.htm (Xctx.hfm▸b1.2));obtain ⟨xs,c3,r,ax⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) bs (cur:=cur) (ws:=ws) (ret:=ret);rw[c3] at c;have b0:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,c2,c0,Pi0,m,hj⟩:=H7.ks (fun _ h=>h) b0 a0.1 a0.2
   have b2:(xs.map (λe=>e.w.tt)).Nodup:=by
    have:xs.map (λe=>e.w.tt)=v.map WS.tt:=(by rw[<- r,BZ];rfl)
    rw[this];exact hs.rep.1
   have a2:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,r▸mM he,rfl⟩,ax e he⟩;have a1:KS tm fm S (j+(k-k')) f0 c2 c0 Pi0:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,λx hx=>lTr (m.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact C1 a1 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) b2 (λe he=>b9.of_XOk a1 (a2 e he).1 (a2 e he).2) (λx hx=>by obtain ⟨w,c4,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,ca,rfl⟩:=mP1 (r.symm▸c4);exact ⟨e,ca,rfl⟩) (λy v1 v2 c1 w1 hy c5 hF=>by simp only[b8] at hF;exact hno ⟨xs,y,v1,v2,c1,w1,bh,r,ax,hy,c5,hF⟩) c
 {rw[h0] at c;exact bN c}
lemma X9 {R:ℕ->ℕ} (fx:∀x,R x≤MAXR) (gk:MAXR≤15) (b0:∀x y,R x≠0->R x=R y->x=y) {K z:ℕ} {v:J WS} {S G:I ℕ} {M:J Shard} (hv:M≠[]) (ff:∀k1∈p9,(∃hG:G.Nonempty,k1=G.min' hG)->∃p∈M,hb p.h1 k1=true/\beq p.ph2 1=true) (hz:∀k1∈p9,∀k2∈p9,k1<k2->(∃hG:G.Nonempty,k1=G.min' hG/\∃j1:(G.erase k1).Nonempty,k2=(G.erase k1).min' j1)->∃p∈M,hb p.h1 k1=true/\hb p.h2 k2=true) (h:∀p∈M,∃cur ws ret,
     let c:=fM tm fm
     R9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h1 p.h2 p.ph2 z v cur ws ret=true)
   (hs:F3 mz tm fm P K z v S) (gc:∀w∈v,w.r=R w.tt) (f1:∀x∈S,R x≠0)
   {k':ℕ} (hk:k'≤K) (hr:B8 R mz tm k' S G)
   (fa:∀q<k',¬x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 set c:=fM tm fm;have ec:∀x,R x≤15:=λx=>lTr (fx x) gk;have hl:k6 Z0 mz tm k' S:=hr.toZ0;have ew:H7 Z0 mz tm k' S:=⟨hl,λq hq h7=>fa q hq (h7.mono le_rfl (R7 Set.subset_union_right))⟩
 have un:∀ p∈M,∃ xs y v1 v2 c1 w1 ret,2≤v.length/\xs.map XS.w=v/\(∀ a∈xs,Q3 tm fm S a) /\ (y=0\/(y=1/\v.length+1=K+1/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) /\ (∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\ v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 p.h1
      (M9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h2 p.ph2 (K-1)) g (K-y) v.length v1 v2 z v xs ret c1 w1=true:=by
   intro p hp;obtain ⟨cur,ws,ret,cm⟩:=h p hp;unfold R9 at cm;dsimp only at cm;rw[b8,P5] at cm;cases h0:ble v.length 1
   · rw[h0] at cm;have g0:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have jn:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f j2=>hl.cov j2.1 (c8 Xctx.htm (Xctx.hfm▸j2.2));obtain ⟨xs,ju,ax,cd⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) jn (cur:=cur) (ws:=ws) (ret:=ret);rw[ju] at cm;have ht:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,jt,c0,Pi0,e3,hj⟩:=H7.ks (fun _ h=>h) ht hl ew.2
     have je:(xs.map (λe=>e.w.tt)).Nodup:=by
      have:xs.map (λe=>e.w.tt)=v.map WS.tt:=(by rw[<- ax,BZ];rfl)
      rw[this];exact hs.rep.1
     have ea:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,cd e he⟩;have f3:KS tm fm S (j+(K-k')) f0 jt c0 Pi0:=⟨e3.own,e3.fk,e3.fp,e3.s1,e3.s2,e3.fq,e3.s3,λx hx=>lTr (e3.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact C1 f3 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) je (λe he=>b9.of_XOk f3 (ea e he).1 (ea e he).2) (λx hx=>by obtain ⟨w,jv,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,kc,rfl⟩:=mP1 (ax.symm▸jv);exact ⟨e,kc,rfl⟩) (λy v1 v2 c1 w1 hy h6 hF=>by simp only[b8] at hF;exact hno ⟨xs,y,v1,v2,c1,w1,ret,g0,ax,cd,hy,h6,hF⟩) cm
   {rw[h0] at cm;exact bN cm}
 by_cases js:G=∅
 · cases hr.toR js with
   | stop =>
     have ⟨p0,jw⟩:∃p,p∈M:=(by cases M with|nil=>exact absurd rfl hv|cons p _=>exact ⟨p,by simp⟩);obtain ⟨_,_,_,_,_,_,_,g0,_,_,_,_,_⟩:=un p0 jw;have h1:({tm}:I ℕ).card=1:=(by simp)
     have:=hs.rep.card;omega
   | @bi k0 d a b U _ kf _=>rcases kf with ha0|hb0;exact f1 a (by simp) ha0;exact f1 b (by simp) hb0
 · have hG:G.Nonempty:=Finset.nonempty_iff_ne_empty.2 js;obtain ⟨k0,d1,a1,b1,S1,rfl,jq,ke,fc,e0,bh⟩:=T2 ec b0 hr fa hG;obtain ⟨K,rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have jd:R a1≠R b1:=fun e=>e0.1 (b0 a1 b1 jq e);have cx:j8 (R a1) (R b1) d1∈p9:=z5 (by omega) (fx a1) (by omega) (fx b1) jd;have jm:R (op d1 a1 b1)=0:=(by by_contra hd;refine fa k0 (by omega) (bh.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (e0.sub.2.2 hx) with rfl|hx';exact lI (lI hd);exact lI (lR hx'));have cs:=W9 e0 fa;have c5:H7 Z0 mz tm k0 S1:=⟨bh.toZ0,fun q hq h7=>cs q hq (h7.mono le_rfl (R7 Set.subset_union_right))⟩
   have step1:∀p∈M,hb p.h1 (j8 (R a1) (R b1) d1)=true->∃z1 r1 c1 w1 ret1,M9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K (j8 (R a1) (R b1) d1+1) z1 r1 c1 w1 ret1=true /\
       F3 mz tm fm P K z1 r1 S1/\∀w∈r1,w.r=R w.tt:=by
     intro p hp d0;obtain ⟨xs,y,v1,v2,c1,w1,ret,_,ax,cd,h4,h6,ha⟩:=un p hp;have ea:∀e∈xs,e.w.tt∈S/\Q3 tm fm S e:=λe he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,cd e he⟩;have kg:=C4 (y:=y) Xctx hs.rep.card ew hk e0 bh.toZ0 ea (by rcases h4 with rfl|⟨rfl,es,f2⟩;exact lI rfl;exact lR ⟨rfl,by omega,f2⟩);have jy:v.length=K+1-y->v.length=K+1/\∀u,g1 v1 v2 u=false->∃a∈xs,∃b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=λhu=>(by rcases h4 with rfl|⟨rfl,es,_⟩;exact ⟨by omega,h6⟩;omega)
     have jx:v.length<K+1-y->K+1-y=K+1:=λhu=>by rcases h4 with rfl|⟨rfl,es,_⟩<;>omega
     obtain ⟨z1,r1,c2,w2,k2,kb,a0,hm⟩:=N5 Xctx (S3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K) hs ew (by omega) rfl ax cd kg jy jx e0 bh.toZ0 gc jq ke (Nat.zero_le _) d0 ha;exact ⟨z1,r1,c2,w2,k2,kb,a0,λw hw=>(hm w hw).elim (λ⟨e1,e2⟩=>by rw[e1,e2,jm]) (gc w)⟩
   by_cases gs:G.erase (G.min' hG)=∅;{obtain ⟨p,h8,d0,ey⟩:=ff _ cx ⟨hG,fc⟩;obtain ⟨z1,r1,c1,w1,ret1,eq,a0,cb⟩:=step1 p h8 d0;obtain ⟨xs1,y1,v1',v2',c2,w2,hn,ca,bs,cc,ef,c4⟩:=L7 Xctx eq a0 (by omega) c5;obtain ⟨c3,w3,fr⟩:=v7 (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) (K+1) (K-1)) g (K-y1) r1.length v1' v2' z1 r1 xs1 c2 w2 _ c4;rw[ey] at fr;exact E8 Xctx a0 cb hn ca bs (by omega) (by omega) (bh.toR gs) cs cc ef fr}
   · have fn:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 gs;obtain ⟨k1,d2,a2,b2,S2,rfl,jp,kd,jz,dm,eb⟩:=T2 ec b0 bh cs fn;have e4:j8 (R a1) (R b1) d1<j8 (R a2) (R b2) d2:=(by have ft:=Finset.min'_mem _ fn;rw[CK] at ft;have:=min'_le G _ ft.2;omega);have j4:R a2≠R b2:=fun e=>dm.1 (b0 a2 b2 jp e);have ex:j8 (R a2) (R b2) d2∈p9:=z5 (by omega) (fx a2) (by omega) (fx b2) j4;obtain ⟨K',rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have jk:R (op d2 a2 b2)=0:=(by by_contra hd;refine cs k1 (by omega) (eb.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (dm.sub.2.2 hx) with rfl|hx';exact lI (lI hd);exact lI (lR hx'));have jf:=W9 dm cs;have jg:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' fn),j8 (R a2) (R b2) d2+1≤g:=fun g hg=>(by rw[CK] at hg;have:=min'_le _ g hg.2;omega);have ch:∃ hG:G.Nonempty,j8 (R a1) (R b1) d1=G.min' hG /\ ∃ j1:(G.erase (j8 (R a1) (R b1) d1)).Nonempty,j8 (R a2) (R b2) d2=(G.erase (j8 (R a1) (R b1) d1)).min' j1:=⟨hG,fc,fc▸fn,by rw[jz];congr 1;exact congrArg G.erase fc.symm⟩;obtain ⟨p,h8,d0,ey⟩:=hz _ cx _ ex e4 ch;obtain ⟨z1,r1,c1,w1,ret1,eq,a0,cb⟩:=step1 p h8 d0;obtain ⟨xs1,y1,v1',v2',c2,w2,_,ca,bs,cc,ef,c4⟩:=L7 Xctx eq a0 (by omega) c5;have h5:∀ e∈xs1,e.w.tt∈S1/\Q3 tm fm S1 e:=fun e he=>⟨a0.rep.mem.2 ⟨e.w,ca▸mM he,rfl⟩,bs e he⟩;have jr:=C4 (k:=K'+1) (y:=y1) Xctx a0.rep.card c5 (by omega) dm eb.toZ0 h5 (by rcases cc with rfl|⟨rfl,es,f2⟩;exact lI rfl;exact lR ⟨rfl,by omega,f2⟩);have jj:r1.length=K'+1-y1->r1.length=K'+1/\∀ u,g1 v1' v2' u=false->∃ a∈xs1,∃ b∈xs1,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun hu=>(by rcases cc with rfl|⟨rfl,es,_⟩;exact ⟨by omega,ef⟩;omega)
     have jh:r1.length<K'+1-y1->K'+1-y1=K'+1:=λhu=>by rcases cc with rfl|⟨rfl,es,_⟩<;>omega
     obtain ⟨z2,r2,c3,w3,k3,ka,j3,hh⟩:=N5 Xctx (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K'+2) (K'+2) K') a0 c5 (by omega) rfl ca bs jr jj jh dm eb.toZ0 cb jp kd (by omega) ey c4;exact Z8 Xctx fx gk b0 (K'+2) K' (j8 (R a2) (R b2) d2+1) z2 r2 S2 c3 w3 k3 ka j3 (λw hw=>(hh w hw).elim (λ⟨e1,e2⟩=>by rw[e1,e2,jk]) (cb w)) k1 (by omega) (by omega) (eb.toLiveL jg) jf
end SoundSearch
lemma E5(L:J ℕ)(m s k:ℕ):m3 L m s k=0\/(k≤m3 L m s k/\m3 L m s k<k+L.length):=by
 induction L generalizing k with
 | nil=>simp[m3]
 | cons w ws ih=>unfold m3;cases beq (land w m) s;{simp only[AG,CC];rcases ih (k+1) with h|⟨h1,h2⟩;{exact lI h};{exact lR ⟨by omega,by omega⟩}};{simp only[AH,CC];exact lR ⟨le_rfl,by omega⟩}
lemma aw(L:J ℕ)(m:ℕ):∀{s s' k:ℕ},1≤k->m3 L m s k≠0->m3 L m s k=m3 L m s' k->s=s':=by
 induction L with
 | nil=>intro s s' k _ h1;simp[m3] at h1
 | cons w ws ih=>
  intro s s' k q h1 c;unfold m3 at h1 c;cases j:beq (land w m) s<;>cases h:beq (land w m) s'<;>simp only[j,h,AH,AG] at h1 c
  {exact ih (by omega) h1 c};{rcases E5 ws m s (k+1) with e|⟨hb,_⟩;exact absurd e h1;omega};{rcases E5 ws m s' (k+1) with e|⟨hb,_⟩;rw[c] at h1;exact absurd e h1;omega};{exact (qE j).symm.trans (qE h)}
lemma au(L:J ℕ)(m s:ℕ):∀{k:ℕ},1≤k->(∃w∈L,w&&&m=s)->m3 L m s k≠0:=by
 induction L with
 | nil=>rintro k _ ⟨w,h,_⟩;simp at h
 | cons w ws ih=>intro k hk ⟨w',hw',c⟩;unfold m3;cases e:beq (land w m) s;{simp only[AG];refine ih (by omega) ⟨w',?_,c⟩;rcases mC1 hw' with rfl|hw';{rw[nl,c,AS] at e;simp at e};{exact hw'}};{simp only[AH];omega}
lemma av(L:J ℕ)(m s:ℕ):∀{k:ℕ},m3 L m s k≠0->∃w∈L,w&&&m=s:=by
 induction L with
 | nil=>intro k h;simp[m3] at h
 | cons w ws ih=>
  intro k h;unfold m3 at h;cases e:beq (land w m) s<;>simp only[e,AH,AG] at h
  {obtain ⟨w',c,j⟩:=ih h;exact ⟨w',by simp[c],j⟩};{exact ⟨w,by simp,qE e⟩}
lemma db:rankP.length=MAXR:=by decide
lemma Y7:∀x,x∈rankP↔x∈rawP:=by have h1:∀x∈rankP,x∈rawP:=(by decide);have h2:∀x∈rawP,x∈rankP:=(by decide);exact λx=>⟨h1 x,h2 x⟩
lemma eh(m s:ℕ):T6 m s≤MAXR:=by rcases E5 rankP m s 1 with h|⟨_,h⟩;{change T6 m s=0 at h;omega};{have c:rankP.length=MAXR:=db;change T6 m s<1+rankP.length at h;omega}
lemma dq(m x y:ℕ)(c:T6 m x≠0)(e:T6 m x=T6 m y):x=y:=aw rankP m (by omega) c e
lemma ar(m s:ℕ):T6 m s≠0↔∃w∈rawP,w&&&m=s:=by constructor;{intro h;obtain ⟨w,c,e⟩:=av rankP m s h;exact ⟨w,(Y7 w).1 c,e⟩};{rintro ⟨w,c,e⟩;exact au rankP m s (by omega) ⟨w,(Y7 w).2 c,e⟩}
lemma em{tm fm:ℕ}(c:tm<2^NCELLS)(e:fm<2^NCELLS)(P:J ℕ)(mz s:ℕ) :
   ga tm fm P (dc (a3 tm) (a3 fm) (a7 (a3 tm) (a3 fm) P 1) mz fm s):=by
 refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
 · change er P.length (n5 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1));rw[H4]
   exact cu λj _=>by cases (_||_)<;>simp[x2]
 {intro j m h;change (n5 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1)).testBit (4*j)=true at h;rw[H4,y8 m,AF] at h;rcases h with h1|h2;{rw[n6 c] at h1;exact lI h1};{change beq (land (a4 (a3 fm) (fm^^^(s&&&fm))) (a4 (a3 fm) (P.getD j 0))) 0=true at h2;rw[t5 e] at h2;exact lR h2}}
lemma cn(o w:WS)(t:J WS) :
  H6 o (w::t)=bif ble w.tt o.tt then (bif beq o.tt w.tt then w::t else o::w::t) else w::H6 o t:=by
 change @rec (λ_=>J WS) (w::H6 o t) (@rec (λ_=>J WS) (o::w::t) (w::t) (beq o.tt w.tt)) (ble w.tt o.tt)=_;cases ble w.tt o.tt<;>cases beq o.tt w.tt<;>rfl
def gw(v:J WS):Prop:=v.Pairwise (λa b=>b.tt<a.tt)
lemma ck{o:WS}{v:J WS}(c:gw v):gw (H6 o v)/\(∀w∈H6 o v,w=o\/w∈v) /\
  (∃w∈H6 o v,w.tt=o.tt)/\∀w∈v,w∈H6 o v:=by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp[H6],⟨o,by simp[H6],rfl⟩,by simp⟩
 | cons x t ih=>
  have j:=List.pairwise_cons.1 c;obtain ⟨i1,i2,i3,i4⟩:=ih j.2;rw[cn]
  cases h1:ble x.tt o.tt with
  | true=>
   have r:=bL h1
   cases h2:beq o.tt x.tt with
   | true=>exact ⟨c,λw hw=>lR hw,⟨x,by simp,(qE h2).symm⟩,λw hw=>hw⟩
   | false=>
    have q:o.tt≠x.tt:=λe=>by rw[e,AS] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨λw hw=>?_,c⟩,λw hw=>by simpa using hw,⟨o,by simp,rfl⟩,λw hw=>by simp at hw ⊢;tauto⟩;rcases mC1 hw with rfl|hw;omega;have:=j.1 w hw;omega
  | false=>
   have m:o.tt<x.tt:=(by by_contra hc;rw[bT (by omega)] at h1;simp at h1)
   refine ⟨List.pairwise_cons.2 ⟨λw hw=>(i2 w hw).elim (λe=>e▸m) (j.1 w),i1⟩,
    λw hw=>by simp only[AG,BK] at hw ⊢;rcases hw with rfl|hw;simp;rcases i2 w hw with h|h<;>simp[h],
    by obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp[hw],e⟩,
    λw hw=>by simp only[AG,BK] at hw ⊢;rcases hw with rfl|hw;simp;exact lR (i4 w hw)⟩
lemma dk(c j:J ℕ)(Pc:J J0)(mz tm fm:ℕ)(L:J ℕ) : gw (X6 c j Pc mz tm fm L)/\(∀w∈X6 c j Pc mz tm fm L,∃x∈L,w=dc c j Pc mz fm (x&&&mz)) /\
  ∀x∈L,(x&&&mz)&&&tm≠0->(x&&&mz)&&&fm≠fm->∃w∈X6 c j Pc mz tm fm L,w.tt=x&&&mz:=by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp[X6],by simp⟩
 | cons y L ih=>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:X6 c j Pc mz tm fm (y::L) = bif beq (land (land y mz) tm) 0 then X6 c j Pc mz tm fm L else bif beq (land (land y mz) fm) fm then X6 c j Pc mz tm fm L
    else H6 (dc c j Pc mz fm (land y mz)) (X6 c j Pc mz tm fm L):=by
   change @rec (λ_=>J WS)
    (@rec (λ_=>J WS) (H6 _ _) _ (beq (land (land y mz) fm) fm))
    _ (beq (land (land y mz) tm) 0)=_
   cases beq (land (land y mz) tm) 0<;>cases beq (land (land y mz) fm) fm<;>rfl
  have old:∀w∈X6 c j Pc mz tm fm L,∃x∈y::L,w=dc c j Pc mz fm (x&&&mz):=λw m=>(by obtain ⟨x,hx,e'⟩:=i2 w m;exact ⟨x,by simp[hx],e'⟩);rw[e]
  cases h1:beq (land (land y mz) tm) 0 with
  | true=>refine ⟨i1,old,λx hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE h1) h2};{exact i3 x hx h2 h3}
  | false=>
   cases q:beq (land (land y mz) fm) fm with
   | true=>refine ⟨i1,old,λx hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE q) h3};{exact i3 x hx h2 h3}
   | false=>obtain ⟨t,r,j3,j4⟩:=ck (o:=dc c j Pc mz fm (land y mz)) i1;refine ⟨t,λw m=>(r w m).elim (λh=>⟨y,by simp,h⟩) (old w),λx hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact j3};{obtain ⟨w,m,e'⟩:=i3 x hx h2 h3;exact ⟨w,j4 w m,e'⟩}
lemma H7.no_domCst_self{mz tm fm:ℕ}(m:tm=T&&&mz)(q:fm=mz^^^tm)(fz:tm≠0)(b0:tm≠mz) : ∀{k:ℕ} {S:I ℕ},(∀y∈S,y&&&mz=y)->H7 Z0 mz tm k S ->
   ∀x∈S,x&&&tm≠0/\x&&&fm≠fm:=by
 have e:tm&&&mz=tm:=(by rw[m,AQ,AR]);have j:fm&&&mz=fm:=(by apply tE;intro i;rw[q,m,AA,AC,AA];cases mz.testBit i<;>cases T.testBit i<;>rfl)
 intro k S c ⟨hl,hm⟩
 induction hl with
 | stop=>
  intro x hx;rw[Finset.mem_singleton] at hx;rw[hx];refine ⟨by rwa[AR],λh1=>b0 ?_⟩;have a1:tm&&&fm=0:=(by apply tE;intro i;rw[q,m,AA,AA,AC,AA,AD];cases mz.testBit i<;>cases T.testBit i<;>rfl)
  rw[a1] at h1;apply tE;intro i;have h0:=congrArg (λv=>v.testBit i) h1.symm;rw[q,m,AC,AA,AD] at h0;rw[m,AA];revert h0;cases mz.testBit i<;>cases T.testBit i<;>decide
 | @bi k d a b U ax a2 hl ih=>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨ax,U,rfl,rfl,a2⟩;have a0:∀y∈insert (op d a b) U,y&&&mz=y:=λy hy=>(by rcases fI1 hy with rfl|hy;{rw[G8,c a (by simp),c b (by simp)]};{exact c y (by simp[hy])});have h:∀z,(z=a\/z=b)->¬m7 tm fm mz z:=(by intro z hz t;have r:∃u∈C mz ((insert a (insert b U):I ℕ):Set ℕ),V0 tm fm u (op d a b):=(by have w:C mz (Im mz (insert a (insert b U))) ⊆ C mz ((insert a (insert b U):I ℕ):Set ℕ):=(by rintro u (⟨y,hy,rfl⟩|hu);{refine lI ?_;rw[mem_coe] at hy ⊢;change y&&&mz∈insert a (insert b U);rw[c y hy];exact hy};{exact lR hu});rcases hz with hza|hzb;{rw[hza] at t;obtain ⟨u,hu,hd⟩:=k5 (S:=insert a (insert b U)) (b:=b) d m q (Nat.and_self mz) t (by simp);rw[e,j,G8,c a (by simp),c b (by simp)] at hd;exact ⟨u,w hu,hd⟩};{rw[hzb] at t;obtain ⟨u,hu,hd⟩:=k5 (S:=insert a (insert b U)) (b:=a) d m q (Nat.and_self mz) t (by simp);rw[r9,e,j,G8,c a (by simp),c b (by simp)] at hd;exact ⟨u,w hu,hd⟩});obtain ⟨u,hu,hd⟩:=r;exact hb.no_dom m q c hl hm hu hd);intro x hx;rcases fI1 hx with hxa|hx;{rw[hxa];exact ⟨λh0=>h a (lI rfl) (lI (e.symm▸h0)),λh1=>h a (lI rfl) (lR (j.symm▸h1))⟩};{rcases fI1 hx with hxb|hx;{rw[hxb];exact ⟨λh0=>h b (lR rfl) (lI (e.symm▸h0)),λh1=>h b (lR rfl) (lR (j.symm▸h1))⟩};{exact ih a0 (hb.min hl hm).2 x (by simp[hx])}}
lemma ad{L:J ℕ}{mz tm:ℕ}(h:E6 L mz tm=false):∀w∈L,w&&&mz≠tm:=by
 induction L with
 | nil=>simp
 | cons a t ih=>change (@rec (λ_=>O) (E6 t mz tm) true (beq (land a mz) tm))=false at h;rw[bR] at h;intro w hw;rcases mC1 hw with rfl|hw;{intro c;rw[nl,c,AS] at h;simp at h};{refine ih ?_ w hw;revert h;cases beq (land a mz) tm<;>simp}
lemma bp{L:J ℕ}{mz tm:ℕ}(h:E6 L mz tm=true):∃w∈L,w&&&mz=tm:=by
 induction L with
 | nil=>simp[E6] at h
 | cons a t ih=>change (@rec (λ_=>O) (E6 t mz tm) true (beq (land a mz) tm))=true at h;rw[bR] at h;cases c:beq (land a mz) tm;{rw[c,AG] at h;obtain ⟨w,e,j⟩:=ih h;exact ⟨w,by simp[e],j⟩};{exact ⟨a,by simp,qE c⟩}
def WZ(m:ℕ):Set ℕ:=(λw=>w&&&m) '' {w|w∈rawP}
def Imp(m L:ℕ):Prop:=T&&&m≠0/\T&&&m≠m/\∀q<L,¬x9 Z0 m (T&&&m) q (C m (WZ m))
lemma x9.project{m n tg q:ℕ}{S:Set ℕ}(c:n&&&m=n)(h:x9 Z0 m tg q (C m S)) :
  x9 Z0 n (tg&&&n) q (C n ((λx=>x&&&n) '' S)):=by
 have sub_C_img:∀{A:Set ℕ} {x:ℕ},x∈C m A->x&&&n∈C n ((λy=>y&&&n) '' A):=(by intro A x hx;rcases hx with hx|(rfl|rfl);{exact lI ⟨x,hx,rfl⟩};{simp[C]};{rw[Nat.and_comm,c];simp[C]})
 have aux:∀{q:ℕ} {U:Set ℕ},x9 Z0 m tg q U->x9 Z0 n (tg&&&n) q ((λx=>x&&&n) '' U):=by
  intro q U e;induction e with
  | done h=>exact .done ⟨tg,h,rfl⟩
  | @bi q U d a b j hb _ _ ih=>refine .bi (d:=d) ⟨a,j,rfl⟩ ⟨b,hb,rfl⟩ (U5 _ _ _) (ih.mono le_rfl ?_);rintro y ⟨x,hx,rfl⟩;rcases Set.mem_insert_iff.1 hx with rfl|hx;{dsimp only;rw[G8];exact lI rfl};{exact lR ⟨x,hx,rfl⟩}
 exact (aux h).mono le_rfl (by rintro y ⟨x,hx,rfl⟩;exact sub_C_img hx)
lemma imp_inherit{m m' L:ℕ}(c:m'&&&m=m')(h0:T&&&m≠0)(h1:T&&&m≠m)(t:Imp m' L):Imp m L:=by refine ⟨h0,h1,λq r j=>?_⟩;have h:=j.project c;have z:(T&&&m)&&&m'=T&&&m':=(by rw[AQ,Nat.and_comm m m',c]);have v:(λx=>x&&&m') '' WZ m=WZ m':=(by ext y;simp only[Set.mem_image,WZ,Set.mem_ofPred_eq];constructor;{rintro ⟨_,⟨w,e,rfl⟩,rfl⟩;exact ⟨w,e,by rw[AQ,Nat.and_comm m m',c]⟩};{rintro ⟨w,e,rfl⟩;exact ⟨w&&&m,⟨w,e,rfl⟩,by rw[AQ,Nat.and_comm m m',c]⟩});rw[z,v] at h;exact t.2.2 q r h
lemma U4(g K:ℕ)(xs:J XS) : ∀n z (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀v a0,e6 (h v a0)) ->
    e6 (g7 g K xs n z h):=by
 induction xs with
 | nil=>
  intro n z h hh cur ws ret j;change @rec (λ_=>O) (ret cur ws) (h z [] cur ws ret) (ble 2 n)=true at j;cases hb:ble 2 n<;>simp only[hb] at j
  {exact ⟨cur,ws,j⟩};{exact hh z [] cur ws ret j}
 | cons e t ih=>
  intro n z h hh cur ws ret j
  have q:∀c w,(@rec (λ_=>O) (ret c w) (g7 g K t n z h c w ret) (beq e.x 0))=true->∃c' w',ret c' w'=true:=λc w h1=>by
    cases hx:beq e.x 0<;>simp only[hx] at h1
    {exact ⟨c,w,h1⟩};{exact ih n z h hh c w ret h1}
  have m:g7 g K (e::t) n z h cur ws ret = x5 e g K n z (g7 g K t) h (λc w=>@rec (λ_=>O) (ret c w) (g7 g K t n z h c w ret) (beq e.x 0)) cur ws:=rfl;rw[m] at j;unfold x5 at j;cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at j
  {exact q cur ws j}
  · cases h2:beq (land (Nat.sub z e.w.c) g) g<;>simp only[h2] at j
    {exact q cur ws j};{obtain ⟨c1,w1,h3⟩:=ih (Nat.succ n) _ (λv r=>h v (e.w::r)) (λv r=>hh v (e.w::r)) cur ws _ j;exact q c1 w1 h3}
lemma R4{tm fm g K:ℕ}{P:J ℕ}(hg:g=pk P.length (λ_=>8)) : ∀(xs:J XS) (n:ℕ) (b:ℕ->ℕ) (m:J WS) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (_:∀z0 m,e6 (h z0 m)) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),(∀e∈xs,ga tm fm P e.w)->(∀j<P.length,b j≤7)->g7 g K xs n (pk P.length (λj=>8+b j-cnt m j)) h cur ws ret=true->∀r:J WS,r.Sublist (xs.map XS.w)->(∀e∈xs,e.x≠0->e.w∈r)->(xs.map (λe=>e.w.tt)).Nodup->2≤n+r.length->n+r.length≤K+1->(∀j<P.length,cnt m j+cnt r j≤b j) ->
   ∃c1 z k1,h (pk P.length (λj=>8+b j-(cnt m j+cnt r j))) r c1 z k1=true:=by
 intro xs;induction xs with
 | nil=>intro n b m h _ cur ws ret _ _ v r hr _ _ h2 _ _;rcases List.sublist_nil.1 hr with rfl;change @rec (λ_=>O) (ret cur ws) (h _ [] cur ws ret) (ble 2 n)=true at v;rw[bT (by simpa using h2)] at v;exact ⟨cur,ws,ret,by simpa[cnt] using v⟩
 | cons e t ih=>
  intro n b m h c2 cur ws ret b1 hb v r hr a2 a1 h2 hK q;rw[BM,BU] at a1;have cc:=b1 e (by simp);have c5:∀u∈t,ga tm fm P u.w:=λu hu=>b1 u (by simp[hu]);have bs:g7 g K (e::t) n (pk P.length (λj=>8+b j-cnt m j)) h cur ws ret = x5 e g K n (pk P.length (λj=>8+b j-cnt m j)) (g7 g K t) h (λc w=>@rec (λ_=>O) (ret c w) (g7 g K t n (pk P.length (λj=>8+b j-cnt m j)) h c w ret) (beq e.x 0)) cur ws:=rfl;rw[bs] at v;unfold x5 at v
  cases hr with
  | cons _ hr'=>
   have a0:e.w∉r:=λhm=>(by obtain ⟨u,hu,cm⟩:=mP1 (hr'.subset hm);exact a1.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt cm⟩));have ca:e.x=0:=(by by_contra cd;exact a0 (a2 e (by simp) cd))
   have c0:∃c1 z,g7 g K t n (pk P.length (λj=>8+b j-cnt m j)) h c1 z ret=true:=by
    have c3:∀c w,(@rec (λ_=>O) (ret c w) (g7 g K t n (pk P.length (λj=>8+b j-cnt m j)) h c w ret) (beq e.x 0))=true->∃c1 z,g7 g K t n (pk P.length (λj=>8+b j-cnt m j)) h c1 z ret=true:=λc w h1=>by rw[ca] at h1;exact ⟨c,w,h1⟩
    cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at v
    {exact c3 cur ws v}
    · cases cx:beq (land (Nat.sub (pk P.length (fun j=>8+b j-cnt m j)) e.w.c) g) g<;>simp only[cx] at v
      {exact c3 cur ws v};{obtain ⟨c1,z,h3⟩:=U4 g K t (Nat.succ n) _ (λz0 r=>h z0 (e.w::r)) (λz0 r=>c2 z0 (e.w::r)) cur ws _ v;exact c3 c1 z h3}
   obtain ⟨c1,z,b0⟩:=c0;exact ih n b m h c2 c1 z ret c5 hb b0 r hr' (λu hu bh=>a2 u (by simp[hu]) bh) a1.2 h2 hK q
  | cons_cons _ hr'=>
   rename_i r';rw[bT (by simp at hK;omega),b8] at v
   have ax:Nat.sub (pk P.length (λj=>8+b j-cnt m j)) e.w.c=pk P.length (λj=>8+b j-cnt (e.w::m) j):=by
    change pk P.length (λj=>8+b j-cnt m j)-e.w.c=_;rw[bk cc,V8 (λj hj=>by have hc:=q j hj;simp only[r6] at hc;omega)]
    exact A2 λj hj=>by have hc:=q j hj;simp only[r6] at hc ⊢;omega
   have ch:beq (land (pk P.length (λj=>8+b j-cnt (e.w::m) j)) g) g=true:=(by rw[nl,AT,hg,J8 (λj hj=>by have:=hb j hj;omega)];intro j hj;have hc:=q j hj;simp only[r6] at hc ⊢;omega);rw[ax,ch] at v;have c4:∀u∈t,u.x≠0->u.w∈r':=λu hu bh=>(by rcases mC1 (a2 u (by simp[hu]) bh) with cs|hm;{exfalso;exact a1.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt cs⟩)};{exact hm})
   obtain ⟨c1,z,k1,b2⟩:=ih (Nat.succ n) b (e.w::m) (λz0 r=>h z0 (e.w::r)) (λz0 r=>c2 z0 (e.w::r)) cur ws _ c5 hb v r' hr' c4 a1.2
    (by simp at h2;omega) (by simp at hK;omega) (λj hj=>by have hc:=q j hj;simp only[r6] at hc ⊢;omega)
   have cb:pk P.length (λj=>8+b j-(cnt (e.w::m) j+cnt r' j))=pk P.length (λj=>8+b j-(cnt m j+cnt (e.w::r') j)):=A2 λj _=>by simp only[r6];omega
   rw[cb] at b2;exact ⟨c1,z,k1,b2⟩
lemma G6(x k:ℕ):hb x k=x.testBit k:=by
 unfold hb;change ((x>>>k)&&&1==1)=x.testBit k;rw[AZ,AX,AY]
 cases h:(x/2^k) %2 with
 | zero=>rfl
 | succ m=>have e:(x/2^k) %2<2:=mod_lt _ (by decide);have c:m=0:=(by omega);rw[c];rfl
lemma dt{c e:ℕ}:∀{M:J Shard},hb (Y9 c M) e=true ->
  ∃p∈M,hb p.h1 c=true/\hb p.h2 e=true:=by
 intro M;induction M with
 | nil=>intro h;rw[Y9,G6,AD] at h;simp at h
 | cons p ps ih=>
  intro h;change hb (@rec (λ_=>ℕ) (Y9 c ps) (lor p.h2 (Y9 c ps)) (hb p.h1 c)) e=true at h
  cases h1:hb p.h1 c with
  | false=>rw[h1] at h;obtain ⟨q,m,j⟩:=ih h;exact ⟨q,by simp[m],j⟩
  | true=>rw[h1] at h;rw[G6] at h;change (p.h2|||Y9 c ps).testBit e=true at h;rw[AB,AF,<- G6,<- G6] at h;rcases h with r|hps;exact ⟨p,by simp,h1,r⟩;obtain ⟨q,m,j⟩:=ih hps;exact ⟨q,by simp[m],j⟩
theorem imp_of_chk{Q:J (ℕ×ℕ)}{mz K:ℕ}{M:J Shard}(hmz:mz<2^NCELLS)(_hK31:K≤31)(fx:(a5 (T&&&mz)).length≤24)(fy:(a5 (mz^^^(T&&&mz))).length≤GC)(cm:∀e∈Q,e.1&&&mz=e.1/\K-e.2≤7)(eq:∀e∈Q,Imp e.1 e.2)(hM:mFull M=true)(ft:∀p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.orc=true) :
  Imp mz (K+1):=by
 classical
 have es:M≠[]:=(by rintro rfl;exact absurd hM (by decide));have ⟨p0,jv⟩:∃p,p∈M:=(by cases M with|nil=>exact absurd rfl es|cons p _=>exact ⟨p,by simp⟩);set tm:=T&&&mz;set fm:=mz^^^tm;have a0:=ft p0 jv;unfold chk chkK at a0;simp only[bR] at a0;have fz:tm≠0:=(by intro e;change T&&&mz=0 at e;rw[nl,e,AS] at a0;simp at a0);have dm:tm≠mz:=(by intro e;change T&&&mz=mz at e;rw[nl,y3 fz,AG,e,AS] at a0;simp at a0);have fr:∀w∈rawP,w&&&mz≠tm:=(by rw[nl,y3 fz,y3 dm,AG,AG] at a0;refine ad ?_;revert a0;cases E6 rawP mz (T&&&mz)<;>simp)
 refine ⟨fz,dm,λq hq j2=>?_⟩;obtain ⟨k',kc,jm,b1,cc⟩:=j2.live;have je:k'≤K:=(by omega);have d0:∃r,x9 Z0 mz tm r (C mz (WZ mz)):=⟨k',cc.sol.mono le_rfl b1⟩;obtain ⟨k0,cs,ec,ax⟩:∃k0≤K,x9 Z0 mz tm k0 (C mz (WZ mz))/\∀r<k0,¬x9 Z0 mz tm r (C mz (WZ mz)):=⟨Nat.find d0,lTr (Nat.find_min' d0 (cc.sol.mono le_rfl b1)) je,Nat.find_spec d0,λr hr=>Nat.find_min d0 hr⟩;obtain ⟨k1,ff,S0,bs,c0⟩:=ec.live;have fc:k0=k1:=(by by_contra h5;exact ax k1 (by omega) (c0.sol.mono le_rfl bs));subst fc
 have b0:∀r<k0,¬x9 Z0 mz tm r (C mz S0):=λr hr gs=>
  ax r hr (gs.mono le_rfl (by rintro x (hx|hx);exact bs hx;exact lR hx))
 have b2:∀x∈S0,x&&&mz=x:=λx hx=>(by rcases bs hx with ⟨w,_,rfl⟩|(rfl|rfl);rw[AQ,AR];simp;rw[AR]);have hh:tm&&&mz=tm:=(by change (T&&&mz)&&&mz=T&&&mz;rw[AQ,AR]);have ea:=H7.proper hh fz dm b2 ⟨c0,b0⟩;have a1:(S0:Set ℕ) ⊆ WZ mz:=λx hx=>(by rcases bs hx with hw|(rfl|rfl);exact hw;exact absurd hx ea.1;exact absurd hx ea.2);obtain ⟨G0,j4⟩:=c0.toG (R:=T6 mz);simp only[mFull,b8,AE,AF,List.all_eq_true,List.any_eq_true] at hM;have fn:∀k1∈p9,(∃hG:G0.Nonempty,k1=G0.min' hG)->∃p∈M,hb p.h1 k1=true/\beq p.ph2 1=true:=(by rintro k1 ff _;rcases hM _ ff with ⟨p,eb,⟨h1,_⟩,h2⟩|⟨⟨p,eb,h1,h2⟩,_⟩;{exact ⟨p,eb,h1,h2⟩};{exact ⟨p,eb,h1,h2⟩})
 have hn:∀k1∈p9,∀k2∈p9,k1<k2->(∃hG:G0.Nonempty,k1=G0.min' hG/\∃k3:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' k3) ->
    ∃p∈M,hb p.h1 k1=true/\hb p.h2 k2=true:=by
  rintro k1 ff k2 jd jx _;rcases hM _ ff with ⟨p,eb,⟨h1,h2⟩,_⟩|⟨_,h2⟩;{exact ⟨p,eb,h1,by rw[qE h2];exact du _ jd⟩}
  · rcases h2 _ jd with hble|hu2
    . have:=bL hble;omega
    {exact dt hu2}
 have e0:=H7.no_domCst_self rfl rfl fz dm b2 ⟨c0,b0⟩
 have hm:2≤S0.card:=by
  by_contra hc;have ka:0<S0.card:=(by cases c0<;>simp)
  obtain ⟨x,e2⟩:=Finset.card_eq_one.1 (by omega:S0.card=1)
  have gk:x9 Z0 mz tm 0 (C mz (WZ mz)):=by
    cases c0 with
    | stop=>exact .done (u6 _ _ (a1 (by simp)))
    | @bi k2 d a b U jz _ _=>have ha:a∈({x}:I ℕ):=(by rw[<- e2];simp);have hb:b∈({x}:I ℕ):=(by rw[<- e2];simp);simp at ha hb;exact absurd (ha.trans hb.symm) jz
  have d2:k0=0:=(by by_contra h5;exact ax 0 (by omega) gk);subst d2
  cases c0 with
  | stop=>obtain ⟨w,hw,he⟩:=a1 (by simp:tm∈({tm}:I ℕ));exact fr w hw he
 set P:=Q.map fst;set Pc:=a7 (a3 tm) (a3 fm) P 1;set g:=pL (Q.map λ_=>8);set v:=X6 (a3 tm) (a3 fm) Pc mz tm fm rawP
 have c:gh mz tm fm g P:=by
  refine ⟨hmz,rfl,rfl,fz,dm,fx,fy,?_,?_⟩;{intro j hj;rw[BY] at hj;have jg:P.getD j 0=(Q[j]).1:=(by rw[CG,CH,List.getElem?_eq_getElem hj];rfl);rw[jg];have cb:Q[j]∈Q:=gM hj;have ca:=(cm _ cb).1;have cx:=eq _ cb;have ef:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,ca]);rw[ef];exact ⟨ca,cx.1,cx.2.1⟩}
  · change pL (Q.map fun _=>8)=_;rw[gd,BY,BY]
    exact A2 λj hj=>by rw[CG,CH,List.getElem?_eq_getElem hj];rfl
 obtain ⟨f0,c4,f1⟩:=dk (a3 tm) (a3 fm) Pc mz tm fm rawP
 have c3:(v.map WS.tt).Nodup:=by
  change (v.map WS.tt).Pairwise (·≠·);rw[List.pairwise_map];exact f0.imp λh=>ne_of_gt h
 let r:=v.filter (λw=>decide (w.tt∈S0));have m:r.Sublist v:=filter_sublist;have a2:dn r S0:=(by refine ⟨c3.sublist (m.map _),Finset.ext λx=>?_⟩;simp only[r,CW,BL,CD,CL];constructor;{rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS};{intro hx;obtain ⟨w0,jq,rfl⟩:=a1 hx;obtain ⟨h1,h2⟩:=e0 _ hx;obtain ⟨w,jn,hy⟩:=f1 w0 jq h1 h2;exact ⟨w,⟨jn,hy.symm▸hx⟩,hy⟩});let b:ℕ->ℕ:=λj=>K-(Q.getD j (0,0)).2;have jj:∀j<P.length,b j≤7:=λj hj=>(by rw[BY] at hj;have ch:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CG,List.getElem?_eq_getElem hj];rfl);simp only[b,ch];exact (cm _ (gM hj)).2);have jh:Cl P tm K b S0:=(by intro j hj q hq hsol';rw[BY] at hj;have h6:P.getD j 0=(Q[j]).1:=(by rw[CG,CH,List.getElem?_eq_getElem hj];rfl);have ch:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CG,List.getElem?_eq_getElem hj];rfl);rw[h6] at hsol';simp only[b,ch] at hq;have cb:Q[j]∈Q:=gM hj;have ca:=(cm _ cb).1;have cx:=eq _ cb;have ef:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,ca]);have ew:Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1:=(by rintro y ⟨x,hx,rfl⟩;obtain ⟨w,hw,rfl⟩:=a1 hx;exact ⟨w,hw,by dsimp only;rw[AQ,Nat.and_comm mz,ca]⟩);rw[ef] at hsol';exact cx.2.2 q (by omega) (hsol'.mono le_rfl (R7 ew)));have bh:∀w∈v,ga tm fm P w:=λw hw=>(by obtain ⟨x,_,rfl⟩:=c4 w hw;exact em c.htm_lt c.hfm_lt P mz (x&&&mz));have fa:∀j<P.length,cnt r j≤b j:=cj c a2 (λw hw=>bh w (m.subset hw)) jh ⟨c0,b0⟩ cs;have jk:r.length=S0.card:=a2.card.symm;have h0:F3 mz tm fm P K (pk P.length (λj=>8+b j-cnt r j)) r S0:=(by refine ⟨a2,λw hw=>?_,λw hw=>bh w (m.subset hw),b,jj,jh,rfl⟩;obtain ⟨x,_,rfl⟩:=c4 w (m.subset hw);change (x&&&mz)&&&mz=x&&&mz;rw[AQ,AR])
 have f3:∀w∈r,w.r=T6 mz w.tt:=λw hw=>by obtain ⟨x,_,rfl⟩:=c4 w (m.subset hw);rfl
 have hd:∀x∈S0,T6 mz x≠0:=λx hx=>(ar mz x).2 (a1 hx)
 have jw:∀r'<k0,¬x9 Z0 mz tm r' (C mz ({x|T6 mz x≠0} ∪ (S0:Set ℕ))):=λr' ju gs=>
  ax r' ju (gs.mono le_rfl (R7 (by rintro x (hx|hx);exact (ar mz x).1 hx;exact a1 hx)))
 have hu:pL (Q.map λe=>8+(K-e.2))=pk P.length (λj=>8+b j-cnt [] j):=(by rw[gd,BY,BY];refine A2 λj hj=>?_;rw[CG,CH,List.getElem?_eq_getElem hj];simp only[b,cnt,BN,List.sum_nil,AU];rw[CG,List.getElem?_eq_getElem hj];rfl);have c2:S0 ⊆ (v.map WS.tt).toFinset:=λx hx=>(by obtain ⟨w,ey,rfl⟩:=a2.mem.1 hx;exact List.mem_toFinset.2 (mM (m.subset ey)));have d1:∀t f,TF tm fm t f->∃w∈(v.map WS.tt).toFinset,x6 w t f:=λt f j1=>(by obtain ⟨u,f2,e4⟩:=c0.cov j1.1 (c8 c.htm (c.hfm▸j1.2));exact ⟨u,c2 f2,e4⟩);have e3:dn v (v.map WS.tt).toFinset:=⟨c3,rfl⟩
 have hz:∀p∈M,∃cur ws ret,
    let cd:=fM tm fm
    R9 cd (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 (pk P.length (λj=>8+b j-cnt r j)) r cur ws ret=true:=by
  intro p hp;have hc:=ft p hp;unfold chk chkK at hc;have jf:E6 rawP mz tm=false:=(by cases h':E6 rawP mz tm;rfl;exfalso;obtain ⟨w,hw,he⟩:=bp h';exact fr w hw he);change @rec (λ_=>O) (@rec (λ_=>O) (@rec (λ_=>O) (cz v λv=>eu Pc λPc=>st _ λcd=>st g λg=>st (pL (Q.map λe=>8+(K-e.2))) λB=>m8 cd v 1 (unpackOrc p.orc) (λ_ _=>true) λxs=>g7 g K xs 0 B (λz ex=>R9 cd cd 2 Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (λ_ _=>true)) false (E6 rawP mz tm)) false (beq tm mz)) false (beq tm 0)=true at hc;rw[bR,bR,bR,y3 fz,y3 dm,jf,AG,AG,AG,dw,et,b8,b8,b8,hu] at hc;obtain ⟨xsV,hv,c5,gc⟩:=v4 c.hmz c.htm c.hfm c.fx c.fy e3 (λw hw=>(bh w hw).ws) d1 (cur:=1) (ws:=unpackOrc p.orc) (ret:=λ_ _=>true)
  change m8 (fM tm fm) v 1 (unpackOrc p.orc) (λ_ _=>true)
    (λxs=>g7 g K xs 0 (pk P.length (λj=>8+b j-cnt [] j)) (λz ex=>R9 (fM tm fm) (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (λ_ _=>true))=true at hc
  rw[hv] at hc
  have e1:(xsV.map (λe=>e.w.tt)).Nodup:=by
    have:xsV.map (λe=>e.w.tt)=v.map WS.tt:=(by rw[<- c5,BZ];rfl)
    rw[this];exact c3
  have h7:∀e∈xsV,e.x≠0->e.w∈r:=λe he jy=>(by obtain ⟨ri,jt⟩:∃ri,e.x.testBit ri=true:=(by by_contra g0;push Not at g0;exact jy (tE λri=>by rw[AD];cases h':e.x.testBit ri;rfl;exact absurd h' (g0 ri)));obtain ⟨h4,ci,h8,jr⟩:=((gc e he).2.2.1 ri).1 jt;have ht:=((b7 tm _).1 (gM h4)).2;have hf:=((b7 fm _).1 (gM h8)).2;obtain ⟨u,f2,e4⟩:=c0.cov ht (c8 c.htm (by rwa[<- c.hfm]));have js:u=e.w.tt:=(by by_contra h5;exact jr.2 u (c2 f2) h5 e4);obtain ⟨w,ey,jp⟩:=a2.mem.1 (js▸f2);exact (Y2 c3 w (m.subset ey) e.w (c5▸mM he) jp)▸ey);have kb:=H7.size ⟨c0,b0⟩
  obtain ⟨c1,w1,k1,j3⟩:=R4 c.hg xsV 0 b [] _ (λz ex=>bu _ _ _ Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (λ_ _=>true)
    (λe he=>bh e.w (c5▸mM he)) jj hc r
    (c5.symm▸m) h7 e1 (by omega) (by omega) (λj hj=>by simpa[cnt] using fa j hj)
  exact ⟨c1,w1,k1,by simpa[cnt] using j3⟩
 exact X9 c (eh mz) (by decide) (dq mz) es fn hn hz h0 f3 hd cs j4 jw
theorem imp_sub{mz K:ℕ}{o:J ℕ}(h1:mz<2^NCELLS)(h2:K≤31)(h3:(a5 (T&&&mz)).length≤24)(m:(a5 (mz^^^(T&&&mz))).length≤GC)(j:chk [] mz K FF FF 1 o=true):Imp mz (K+1):=
 imp_of_chk (Q:=[]) (M:=[⟨FF,FF,1,o⟩]) h1 h2 h3 m (by simp) (by intro _ h;cases h)
  (by simp only[mFull,List.all_eq_true,List.any_eq_true,AF,AE,BW,exists_eq_left];intro k c;exact lI ⟨⟨du k c,Nat.beq_refl _⟩,rfl⟩)
  (by intro e h;simp at h;subst h;exact j)
end Soundness
section Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def dy(k:ℕ)(z:ℕ):O:=z.testBit k
def step(w:J O)(g:Gate):J O:=w++[g.op.eval (g.inputs.map λi=>w.getD i false)]
lemma ap(w:J ℕ)(i k:ℕ) :
  (w.map (dy k)).getD i false=dy k (w.getD i 0):=by
 by_cases h:i<w.length;{simp[CG,CH,List.getElem?_eq_getElem h]};{simp[CG,CH,List.getElem?_eq_none (nNG h),dy]}
def cw(g:Gate):Prop:=(g.op=.and\/g.op=.or)/\g.inputs.length≤2
def N8(w:J ℕ)(g:Gate):ℕ:=match g.op with
 | .and=>(g.inputs.map λi=>w.getD i 0).foldr (·&&&·) FULL
 | .or =>(g.inputs.map λi=>w.getD i 0).foldr (·|||·) 0
 | _   =>0
lemma ab(k:ℕ)(c:k<NCELLS):FULL.testBit k=true:=by have h:∀j:Fin NCELLS,FULL.testBit j.val=true:=(by decide);exact h ⟨k,c⟩
lemma P9(k:ℕ)(e:NCELLS≤k):FULL.testBit k=false:=by have c:FULL<2^NCELLS:=(by decide);exact nLT (lTL c (nPL (by omega) e))
lemma cp(w:J ℕ)(g:Gate)(z:cw g)(t:∀u∈w,u&&&FULL=u) :
  N8 w g&&&FULL=N8 w g:=by
 have c:∀i,w.getD i 0&&&FULL=w.getD i 0:=λi=>(by by_cases h:i<w.length;{exact t _ (by simp[CG,List.getElem?_eq_getElem h])};{rw[List.getD_eq_default _ _ (nNG h)];simp});obtain ⟨op,e⟩:=g;obtain ⟨m,q⟩:=z;change op=.and\/op=.or at m;change e.length≤2 at q;rcases e with _|⟨i,_|⟨j,_|⟨u,r⟩⟩⟩<;>simp at q
 all_goals rcases m with rfl|rfl<;>simp only[N8,BN,BM,List.foldr_nil,List.foldr_cons,Nat.or_zero,Nat.zero_and,AR]
 {rw[c i,c i]};{exact c i};{apply tE;intro k;have x:=congrArg (λn=>n.testBit k) (c i);have v:=congrArg (λn=>n.testBit k) (c j);simp only[AA] at x v ⊢;cases FULL.testBit k<;>simp_all}
 {exact (G8 true (w.getD i 0) (w.getD j 0) FULL).trans (by rw[c i,c j];rfl)}
lemma br(w:J ℕ)(g:Gate)(r:cw g)(k:ℕ)(q:k<NCELLS) :
  step (w.map (dy k)) g=(w++[N8 w g]).map (dy k):=by
 obtain ⟨op,c⟩:=g;obtain ⟨e,h⟩:=r;change op=.and\/op=.or at e;change c.length≤2 at h;rcases c with _|⟨i,_|⟨j,_|⟨u,m⟩⟩⟩<;>simp at h
 all_goals rcases e with rfl|rfl <;>
  simp only[step,BM,BN,ap,CF] <;>
  simp only[N8,GateOp.eval,List.foldr_cons,List.foldr_nil,List.all_cons,List.all_nil,List.any_cons,List.any_nil,BM,BN,id_eq,CP,Bool.or_false,dy,AA,AB,AD,ab k q]
lemma ev(gs:J Gate)(out:ℕ)(hg:∀g∈gs,cw g)(a2:T&&&FULL=T)(w:J ℕ)(S:Set ℕ)(h0:0∈S)(hF:FULL∈S)(hw:∀u∈w,u∈S/\u&&&FULL=u)(he:∀k<NCELLS,(gs.foldl step (w.map (dy k))).getD out false=T.testBit k) :
  x9 Z0 FULL T gs.length S:=by
 induction gs generalizing w S with
 | nil=>
  have hv:w.getD out 0=T:=by
    have m:w.getD out 0&&&FULL=w.getD out 0:=(by by_cases h:out<w.length;{exact (hw _ (by simp[CG,List.getElem?_eq_getElem h])).2};{rw[List.getD_eq_default _ _ (nNG h)];simp});apply tE;intro k;by_cases hk:k<NCELLS;{simpa only[List.foldl_nil,ap,dy] using he k hk}
    · have h1:(w.getD out 0).testBit k=false:=by
        rw[<- m,AA,P9 k (by omega),AM]
      have h2:T.testBit k=false:=(by rw[<- a2,AA,P9 k (by omega),AM]);rw[h1,h2]
  refine .done ?_;rw[<- hv];by_cases h:out<w.length;{exact (hw _ (by simp[CG,List.getElem?_eq_getElem h])).1};{rw[List.getD_eq_default _ _ (nNG h)];exact h0}
 | cons g gs ih=>
  let z:=N8 w g;have a1:=hg g (by simp);have e:∀i,w.getD i 0∈S/\w.getD i 0&&&FULL=w.getD i 0:=λi=>(by by_cases h:i<w.length;{exact hw _ (by simp[CG,List.getElem?_eq_getElem h])};{rw[List.getD_eq_default _ _ (nNG h)];exact ⟨h0,by simp⟩});have r:z&&&FULL=z:=cp w g a1 (λu hu=>(hw u hu).2);have a0:∀k<NCELLS,(gs.foldl step ((w++[z]).map (dy k))).getD out false=T.testBit k:=λk hk=>(by simpa only[List.foldl_cons,br w g a1 k hk] using he k hk)
  have cont:∀{S':Set ℕ},S ⊆ S'->z∈S'->x9 Z0 FULL T gs.length S':=λ{S'} q b1=>
    ih (λt ht=>hg t (by simp[ht])) (w++[z]) S' (q h0) (q hF) (λu hu=>by
      rcases mA1 hu with hu|hu;{exact ⟨q (hw u hu).1,(hw u hu).2⟩}
      . rw[List.mem_singleton.1 hu];exact ⟨b1,r⟩) a0
  obtain ⟨ax,x⟩:=g;obtain ⟨v,b0⟩:=a1;change ax=.and\/ax=.or at v;change x.length≤2 at b0;rcases x with _|⟨i,_|⟨j,_|⟨u,b2⟩⟩⟩<;>simp at b0
  {rcases v with rfl|rfl;{exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl};{exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl}}
  · rcases v with rfl|rfl
    · have c:z=w.getD i 0:=by change w.getD i 0&&&FULL=w.getD i 0;exact (e i).2
      exact (cont subset_rfl (c▸(e i).1)).mono (Nat.le_succ _) subset_rfl
    · have c:z=w.getD i 0:=by change w.getD i 0|||0=w.getD i 0;simp
      exact (cont subset_rfl (c▸(e i).1)).mono (Nat.le_succ _) subset_rfl
  · rcases v with rfl|rfl
    · have c:z=op false (w.getD i 0) (w.getD j 0):=by
        change w.getD i 0&&&(w.getD j 0&&&FULL)=w.getD i 0&&&w.getD j 0;rw[(e j).2]
      exact .bi (d:=false) (e i).1 (e j).1 (U5 _ _ _) (cont (Set.subset_insert _ _) (by rw[c];simp))
    · have c:z=op true (w.getD i 0) (w.getD j 0):=by simp[z,N8,op]
      exact .bi (d:=true) (e i).1 (e j).1 (U5 _ _ _) (cont (Set.subset_insert _ _) (by rw[c];simp))
lemma Y1:∀(u:Fin NR) (v:Fin NC),
 rawP.map (dy (NC*u.val+v.val))=PEqualNP.Represents.oneEach u v:=(by decide)
lemma aq:∀w∈rawP,w&&&FULL=w:=by decide
lemma gf:T&&&FULL=T:=by decide
theorem no_rep(s:ℕ)(hi:Imp FULL (s+1)) : ¬(∃C:Circuit,Monotone2 C/\C.size≤s /\
   PEqualNP.Represents.Represents (λ(u:Fin NR) (v:Fin NC)=>T.testBit (NC*u.val+v.val)) C):=by
 rintro ⟨Cir,j,e,r⟩;have hg:∀g∈Cir.gates,cw g:=λg z=>(by obtain ⟨x,t⟩:=j g z;exact ⟨by simpa using x,t⟩);have he:∀k<NCELLS,(Cir.gates.foldl step (rawP.map (dy k))).getD Cir.output false=T.testBit k:=(by intro k hk;have m:k/NC<NR:=(by unfold NR NC NCELLS at *;omega);have hv:k %NC<NC:=mod_lt k (by decide);have w:NC*(k/NC)+k %NC=k:=(by unfold NC at *;omega);have h:=r ⟨k/NC,m⟩ ⟨k %NC,hv⟩;rw[<- Y1 ⟨k/NC,m⟩ ⟨k %NC,hv⟩] at h;dsimp only at h;rw[w] at h;exact h)
 have hw:∀u∈rawP,u∈C FULL (WZ FULL)/\u&&&FULL=u:=λu m=>
  ⟨lI ⟨u,m,aq u m⟩,aq u m⟩
 have q:=ev Cir.gates Cir.output hg gf rawP (C FULL (WZ FULL)) (lR (lI rfl)) (lR (lR rfl)) hw he;have c:=hi.2.2 Cir.gates.length (by change Cir.gates.length≤s at e;omega);rw[gf] at c;exact c q
end Bridge
lemma zA {α:Type} {P:α->Prop}:∀x∈([]:J α),P x:=λ_ h=>nomatch h
lemma zB {α:Type} {P:α->Prop} {a:α} {l:J α} (h:P a) (t:∀x∈l,P x):∀x∈a::l,P x:=λx m=>(List.mem_cons.1 m).elim (λe=>e▸h) (t x)
theorem zI {Q:J (ℕ×ℕ)} {mz K:ℕ} {M:J Shard} (a:mz<2^NCELLS) (b:K≤31) (c:(a5 (T&&&mz)).length≤24) (d:(a5 (mz^^^(T&&&mz))).length≤GC) (e:∀e∈Q,e.1&&&mz=e.1/\K-e.2≤7) (f:∀e∈Q,Imp e.1 e.2) (g:mFull M=true) (h:∀p∈M,zK Q mz K p=true):Imp mz (K+1):=imp_of_chk a b c d e f g (λp hp=>h p hp)
theorem zL {mz K:ℕ} {o:J ℕ} (a:mz<2^NCELLS) (b:K≤31) (c:(a5 (T&&&mz)).length≤24) (d:(a5 (mz^^^(T&&&mz))).length≤GC) (j:zK [] mz K ⟨FF,FF,1,o⟩=true):Imp mz (K+1):=imp_sub a b c d j
theorem i0:Imp 0x7df01f7c0 11:=zL (by decide) (by decide) (by decide) (by decide) c0_0
theorem i1:Imp 0x7c07df7c0 11:=zL (by decide) (by decide) (by decide) (by decide) c1_0
theorem i2:Imp 0x1f7df7c0 11:=zL (by decide) (by decide) (by decide) (by decide) c2_0
theorem i3:Imp 0x7df7c07c0 10:=zL (by decide) (by decide) (by decide) (by decide) c3_0
theorem i4:Imp 0x79e79e780 10:=zL (by decide) (by decide) (by decide) (by decide) c4_0
theorem i5:Imp 0x1b6db6c0 10:=zL (by decide) (by decide) (by decide) (by decide) c5_0
theorem i6:Imp 0x6db6db6c0 10:=imp_inherit (m:=0x6db6db6c0) (m':=0x1b6db6c0) (by decide) (by decide) (by decide) i5
theorem i7:Imp 0x5c05d75c0 10:=zL (by decide) (by decide) (by decide) (by decide) c7_0
theorem i8:Imp 0x5d75d75c0 10:=imp_inherit (m:=0x5d75d75c0) (m':=0x5c05d75c0) (by decide) (by decide) (by decide) i7
theorem i9:Imp 0x3cf00f3c0 10:=zL (by decide) (by decide) (by decide) (by decide) c9_0
theorem i10:Imp 0x3cf3cf3c0 10:=imp_inherit (m:=0x3cf3cf3c0) (m':=0x3cf00f3c0) (by decide) (by decide) (by decide) i9
theorem i11:Imp 0x7df7df000 8:=zL (by decide) (by decide) (by decide) (by decide) c11_0
theorem i12:Imp 0x7df7df7c0 13:=zI (Q:=q12) (M:=l12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i0 (zB i1 (zB i2 (zB i3 (zB i4 (zB i6 (zB i8 (zB i10 (zB i11 (zA)))))))))) f12 (zB c12_0 (zB c12_1 (zB c12_2 (zB c12_3 (zB c12_4 (zB c12_5 (zB c12_6 (zB c12_7 (zB c12_8 (zB c12_9 (zB c12_10 (zB c12_11 (zB c12_12 (zB c12_13 (zB c12_14 (zB c12_15 (zB c12_16 (zB c12_17 (zB c12_18 (zB c12_19 (zB c12_20 (zB c12_21 (zB c12_22 (zB c12_23 (zB c12_24 (zB c12_25 (zA)))))))))))))))))))))))))))
theorem i13:Imp 0xfffffffc0 14:=zI (Q:=q13) (M:=l13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i12 (zA)) f13 (zB c13_0 (zA))
theorem i14:Imp 0xfff03ffc0 12:=zI (Q:=q14) (M:=l14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i0 (zA)) f14 (zB c14_0 (zA))
theorem i15:Imp 0xfc003ffff 12:=zL (by decide) (by decide) (by decide) (by decide) c15_0
theorem i16:Imp 0x3f03ffff 12:=zL (by decide) (by decide) (by decide) (by decide) c16_0
theorem i17:Imp 0x3e03efbe 10:=zL (by decide) (by decide) (by decide) (by decide) c17_0
theorem i18:Imp 0x79e01e79e 10:=zL (by decide) (by decide) (by decide) (by decide) c18_0
theorem i19:Imp 0xfbe03efbe 12:=zI (Q:=q19) (M:=l19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i17 (zB i18 (zA))) f19 (zB c19_0 (zB c19_1 (zB c19_2 (zB c19_3 (zB c19_4 (zA))))))
theorem i20:Imp 0x3cf00f3cf 11:=zL (by decide) (by decide) (by decide) (by decide) c20_0
theorem i21:Imp 0xbef02fbef 12:=zI (Q:=q21) (M:=l21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i20 (zA)) f21 (zB c21_0 (zA))
theorem i22:Imp 0x7df01f7df 12:=zL (by decide) (by decide) (by decide) (by decide) c22_0
theorem i23:Imp 0xfff000fff 11:=zL (by decide) (by decide) (by decide) (by decide) c23_0
theorem i24:Imp 0x3b03befb 11:=zL (by decide) (by decide) (by decide) (by decide) c24_0
theorem i25:Imp 0xefb03befb 11:=imp_inherit (m:=0xefb03befb) (m':=0x3b03befb) (by decide) (by decide) (by decide) i24
theorem i26:Imp 0xdc0037df7 11:=zL (by decide) (by decide) (by decide) (by decide) c26_0
theorem i27:Imp 0xdf7037df7 11:=imp_inherit (m:=0xdf7037df7) (m':=0xdc0037df7) (by decide) (by decide) (by decide) i26
theorem i28:Imp 0xfff03ffff 14:=zI (Q:=q28) (M:=l28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i14 (zB i15 (zB i16 (zB i19 (zB i21 (zB i22 (zB i23 (zB i25 (zB i27 (zA)))))))))) f28 (zB c28_0 (zB c28_1 (zB c28_2 (zB c28_3 (zB c28_4 (zB c28_5 (zB c28_6 (zB c28_7 (zB c28_8 (zB c28_9 (zB c28_10 (zB c28_11 (zB c28_12 (zA))))))))))))))
theorem i29:Imp 0x9c09e79e7 11:=zL (by decide) (by decide) (by decide) (by decide) c29_0
theorem i30:Imp 0xdc0df7df7 13:=zI (Q:=q30) (M:=l30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i29 (zA)) f30 (zB c30_0 (zB c30_1 (zB c30_2 (zB c30_3 (zB c30_4 (zA))))))
theorem i31:Imp 0xfc0ffffff 14:=zI (Q:=q31) (M:=l31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i30 (zA)) f31 (zB c31_0 (zA))
theorem i32:Imp 0x2fbefbc0 11:=zL (by decide) (by decide) (by decide) (by decide) c32_0
theorem i33:Imp 0x2f02fbef 11:=zL (by decide) (by decide) (by decide) (by decide) c33_0
theorem i34:Imp 0xbefbef 11:=zL (by decide) (by decide) (by decide) (by decide) c34_0
theorem i35:Imp 0x2fbc0bef 10:=zL (by decide) (by decide) (by decide) (by decide) c35_0
theorem i36:Imp 0x2ebaebae 10:=zL (by decide) (by decide) (by decide) (by decide) c36_0
theorem i37:Imp 0x2baebac0 10:=zL (by decide) (by decide) (by decide) (by decide) c37_0
theorem i38:Imp 0x2baebaeb 10:=imp_inherit (m:=0x2baebaeb) (m':=0x2baebac0) (by decide) (by decide) (by decide) i37
theorem i39:Imp 0x9e79e7 10:=zL (by decide) (by decide) (by decide) (by decide) c39_0
theorem i40:Imp 0x279e79e7 10:=imp_inherit (m:=0x279e79e7) (m':=0x9e79e7) (by decide) (by decide) (by decide) i39
theorem i41:Imp 0xf00f3cf 10:=zL (by decide) (by decide) (by decide) (by decide) c41_0
theorem i42:Imp 0xf3cf3cf 10:=imp_inherit (m:=0xf3cf3cf) (m':=0xf00f3cf) (by decide) (by decide) (by decide) i41
theorem i43:Imp 0x2fbef02f 8:=zL (by decide) (by decide) (by decide) (by decide) c43_0
theorem i44:Imp 0x2fbefbef 13:=zI (Q:=q44) (M:=l44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i32 (zB i33 (zB i34 (zB i35 (zB i36 (zB i38 (zB i40 (zB i42 (zB i43 (zA)))))))))) f44 (zB c44_0 (zB c44_1 (zB c44_2 (zB c44_3 (zB c44_4 (zB c44_5 (zB c44_6 (zB c44_7 (zB c44_8 (zB c44_9 (zB c44_10 (zB c44_11 (zB c44_12 (zB c44_13 (zB c44_14 (zB c44_15 (zB c44_16 (zB c44_17 (zB c44_18 (zB c44_19 (zB c44_20 (zB c44_21 (zA)))))))))))))))))))))))
theorem i45:Imp 0x3fffffff 14:=zI (Q:=q45) (M:=l45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i44 (zA)) f45 (zB c45_0 (zA))
theorem i46:Imp 0xd80d80db6 9:=zL (by decide) (by decide) (by decide) (by decide) c46_0
theorem i47:Imp 0xf80fbe 8:=zL (by decide) (by decide) (by decide) (by decide) c47_0
theorem i48:Imp 0xb80b80bae 8:=zL (by decide) (by decide) (by decide) (by decide) c48_0
theorem i49:Imp 0xd00d00034 7:=zL (by decide) (by decide) (by decide) (by decide) c49_0
theorem i50:Imp 0xf00f0003c 7:=imp_inherit (m:=0xf00f0003c) (m':=0xd00d00034) (by decide) (by decide) (by decide) i49
theorem i51:Imp 0xf80f8003e 7:=imp_inherit (m:=0xf80f8003e) (m':=0xf00f0003c) (by decide) (by decide) (by decide) i50
theorem i52:Imp 0xe80e80eba 7:=zL (by decide) (by decide) (by decide) (by decide) c52_0
theorem i53:Imp 0xf80f80fbe 11:=zI (Q:=q53) (M:=l53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i46 (zB i47 (zB i48 (zB i51 (zB i52 (zA)))))) f53 (zB c53_0 (zB c53_1 (zB c53_2 (zB c53_3 (zB c53_4 (zA))))))
theorem i54:Imp 0xf80fbefbe 13:=zI (Q:=q54) (M:=l54) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i53 (zA)) f54 (zB c54_0 (zA))
theorem i55:Imp 0xfbefbefbe 14:=zI (Q:=q55) (M:=l55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i54 (zA)) f55 (zB c55_0 (zA))
theorem i56:Imp 0xbefbefbef 14:=zI (Q:=q56) (M:=l56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i44 (zA)) f56 (zB c56_0 (zA))
theorem i57:Imp 0x7df7df7df 14:=zI (Q:=q57) (M:=l57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i12 (zA)) f57 (zB c57_0 (zA))
theorem i58:Imp 0xfbef80fbe 12:=zI (Q:=q58) (M:=l58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i53 (zA)) f58 (zB c58_0 (zA))
theorem i59:Imp 0xffffc0fff 13:=zI (Q:=q59) (M:=l59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i58 (zA)) f59 (zB c59_0 (zA))
theorem i60:Imp 0xdf7df7df7 13:=imp_inherit (m:=0xdf7df7df7) (m':=0xdc0df7df7) (by decide) (by decide) (by decide) i30
theorem i61:Imp 0xfffffffff 16:=zI (Q:=q61) (M:=l61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (zB i13 (zB i28 (zB i31 (zB i45 (zB i55 (zB i56 (zB i57 (zB i59 (zB i60 (zA)))))))))) f61 (zB c61_0 (zB c61_1 (zB c61_2 (zB c61_3 (zB c61_4 (zB c61_5 (zB c61_6 (zB c61_7 (zB c61_8 (zB c61_9 (zB c61_10 (zB c61_11 (zB c61_12 (zB c61_13 (zB c61_14 (zB c61_15 (zB c61_16 (zB c61_17 (zB c61_18 (zB c61_19 (zB c61_20 (zB c61_21 (zB c61_22 (zB c61_23 (zB c61_24 (zB c61_25 (zB c61_26 (zB c61_27 (zB c61_28 (zB c61_29 (zB c61_30 (zB c61_31 (zB c61_32 (zB c61_33 (zB c61_34 (zB c61_35 (zB c61_36 (zB c61_37 (zB c61_38 (zB c61_39 (zB c61_40 (zB c61_41 (zB c61_42 (zB c61_43 (zB c61_44 (zB c61_45 (zB c61_46 (zB c61_47 (zB c61_48 (zB c61_49 (zB c61_50 (zB c61_51 (zB c61_52 (zB c61_53 (zB c61_54 (zB c61_55 (zB c61_56 (zB c61_57 (zB c61_58 (zB c61_59 (zB c61_60 (zB c61_61 (zB c61_62 (zB c61_63 (zB c61_64 (zB c61_65 (zB c61_66 (zB c61_67 (zB c61_68 (zB c61_69 (zB c61_70 (zB c61_71 (zB c61_72 (zB c61_73 (zB c61_74 (zB c61_75 (zB c61_76 (zB c61_77 (zB c61_78 (zB c61_79 (zB c61_80 (zB c61_81 (zB c61_82 (zB c61_83 (zB c61_84 (zB c61_85 (zB c61_86 (zB c61_87 (zB c61_88 (zB c61_89 (zB c61_90 (zB c61_91 (zB c61_92 (zB c61_93 (zA)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem impAll:Imp FULL 16:=i61
theorem lower:∀ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i:Fin 6) (j:Fin 6)=>Nat.testBit 4441784148 (6*i.val+j.val)) C →
  16≤C.size:=by
  intro C mono _ rep;by_contra hlt;exact no_rep 15 impAll ⟨C,mono,by omega,rep⟩
end PEqualNP.Outside.V_meta_124187__k16_aux

namespace PEqualNP.Outside.V_meta_124187__k16_aux.Witness
private def witnessCircuit:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[11,10]⟩,⟨.or,[3,1]⟩,⟨.or,[5,7]⟩,⟨.or,[6,0]⟩,⟨.and,[12,13]⟩,⟨.or,[1,10]⟩,⟨.or,[9,15]⟩,⟨.or,[8,2]⟩,⟨.and,[4,9]⟩,⟨.or,[17,20]⟩,⟨.or,[14,1]⟩,⟨.or,[15,22]⟩,⟨.and,[21,18]⟩,⟨.and,[19,23]⟩,⟨.or,[16,24]⟩,⟨.or,[26,25]⟩],27⟩
private theorem witnessMono:PEqualNP.MetaComplexity.Monotone2 witnessCircuit:=by
  intro g hg;simp only [witnessCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
private theorem witnessReadsBack:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit:=by
  have h:∀ j:Fin witnessCircuit.gates.length,∀ i∈(PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs,i<12+j.val:=by decide +kernel
  intro j hj;exact h ⟨j,hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper:∃ C:PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i:Fin 6) (j:Fin 6)=>Nat.testBit 4441784148 (6*i.val+j.val)) C:=by
  refine ⟨witnessCircuit,witnessMono,witnessReadsBack,by decide,?_⟩;decide +kernel
end PEqualNP.Outside.V_meta_124187__k16_aux.Witness

theorem PEqualNP.Outside.V_meta_124187__k16 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4441784148 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4441784148 (6 * i.val + j.val)) C →
  16 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124187__k16_aux.Witness.upper, PEqualNP.Outside.V_meta_124187__k16_aux.lower⟩
