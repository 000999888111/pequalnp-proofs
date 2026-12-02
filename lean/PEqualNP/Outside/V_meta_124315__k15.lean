import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124315__k15_aux
open Nat (beq land lor xor ble shiftLeft shiftRight add mul two_pow_pos mod_lt mul_add_div zero_lt_succ)
open Finset (min'_le card_insert_of_notMem insert_eq_of_mem card_insert_le mem_coe insert_comm coe_insert)
open List (Perm filter_sublist mem_flatMap mem_iff_getElem mem_filter mem_append range getElem_of_mem nodup_cons)
open Bool (rec)
open Prod (fst)
abbrev O:=Bool
abbrev J:=List
abbrev I:=Finset
abbrev lI {a b:Prop}:=@Or.inl a b
abbrev lR {a b:Prop}:=@Or.inr a b
abbrev bN {P:Prop} {a b:Bool} (h:a=b):=@Bool.noConfusion P a b h
lemma mM {α β:Type} {f:α->β} {a:α} {l:List α} (h:a∈l):f a∈l.map f:=List.mem_map_of_mem h
lemma mC {α:Type} {a:α} (b:α) {l:List α} (h:a∈l):a∈b :: l:=List.mem_cons_of_mem b h
lemma mL {α:Type} {a:α} {l₁:List α} (l₂:List α) (h:a∈l₁):a∈l₁++l₂:=List.mem_append_left l₂ h
lemma mR {α:Type} {a:α} (l₁:List α) {l₂:List α} (h:a∈l₂):a∈l₁++l₂:=List.mem_append_right l₁ h
lemma gM {α:Type} {l:List α} {i:Nat} (h:i<l.length):l[i]∈l:=List.getElem_mem h
lemma tE {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma qE {x y:Nat} (h:Nat.beq x y=true):x=y:=Nat.eq_of_beq_eq_true h
lemma bT {x y:Nat} (h:x≤y):Nat.ble x y=true:=Nat.ble_eq_true_of_le h
lemma bL {x y:Nat} (h:Nat.ble x y=true):x≤y:=Nat.le_of_ble_eq_true h
lemma dT {p:Prop} [Decidable p] (h:p):decide p=true:=decide_eq_true h
lemma mC1 {α:Type} {a b:α} {l:List α} (h:a∈b :: l):a=b\/a∈l:=List.mem_cons.1 h
lemma mA1 {α:Type} {a:α} {l₁ l₂:List α} (h:a∈l₁++l₂):a∈l₁\/a∈l₂:=List.mem_append.1 h
lemma mP1 {α β:Type} {f:α->β} {b:β} {l:List α} (h:b∈l.map f):∃ a∈l,f a=b:=List.mem_map.1 h
lemma fI1 {α:Type} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈insert b s):a=b\/a∈s:=Finset.mem_insert.1 h
lemma lTL {a b c:Nat} (h1:a<b) (h2:b≤c):a<c:=lt_of_lt_of_le h1 h2
lemma lLT {a b c:Nat} (h1:a≤b) (h2:b<c):a<c:=lt_of_le_of_lt h1 h2
lemma lTr {a b c:Nat} (h1:a≤b) (h2:b≤c):a≤c:=le_trans h1 h2
lemma pAC {α:Type} {l₁ l₂:List α}:(l₁++l₂).Perm (l₂++l₁):=List.perm_append_comm
lemma nNG {a b:Nat} (h:¬ a>b):a≤b:=Nat.le_of_not_gt h
lemma nPL {n i j:Nat} (h:0<n) (hij:i≤j):n^i≤n^j:=Nat.pow_le_pow_right h hij
lemma iL {p:Prop} [Decidable p] {α:Type} {a b:α} (h:p):(if p then a else b)=a:=if_pos h
lemma iR {p:Prop} [Decidable p] {α:Type} {a b:α} (h:¬ p):(if p then a else b)=b:=if_neg h
lemma fIo {α:Type} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma nLT {x i:Nat} (h:x<2^i):x.testBit i=false:=Nat.testBit_lt_two_pow h
lemma nML {a b:Nat} (h:a<b):a %b=a:=Nat.mod_eq_of_lt h
lemma nDL {a b:Nat} (h:a<b):a/b=0:=Nat.div_eq_of_lt h
lemma nDM (m k:Nat):k*(m/k)+m %k=m:=Nat.div_add_mod m k
lemma pMd {α:Type} {a:α} {l₁ l₂:List α}:(l₁++a :: l₂).Perm (a :: (l₁++l₂)):=List.perm_middle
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
abbrev CE:=@List.mem_range
abbrev CF:=@List.mem_flatMap
abbrev CG:=@List.filter_cons
abbrev CH:=@List.map_append
abbrev CJ:=@List.getD_eq_getElem?_getD
abbrev CK:=@List.getElem?_map
abbrev CL:=@Finset.mem_insert
abbrev CM:=@Finset.mem_erase
abbrev CN:=@Finset.image_insert
abbrev CP:=@decide_eq_true_eq
abbrev CQ:=@false_or
abbrev CR:=@Nat.shiftLeft_eq
abbrev CS:=@Bool.and_true
abbrev CT:=@Bool.or_eq_false_iff
abbrev CU:=@Bool.and_eq_false_iff
abbrev CV:=@Bool.not_true
abbrev CW:=@Bool.not_false
abbrev CX:=@List.flatMap_nil
abbrev CY:=@List.flatMap_cons
abbrev CZ:=@List.mem_toFinset
abbrev DA:=@List.getElem_cons_zero
abbrev DB:=@Finset.filter_insert
abbrev DC:=@Set.mem_insert_iff
def NR:ℕ:=6
def NC:ℕ:=6
def NCELLS:ℕ:=36
def FULL:ℕ:=0xfffffffff
def T:ℕ:=8882701836
def rawInputs:J (ℕ×ℕ):=
 [(1,0x3f),(2,0xfc0),(3,0x3f000),(4,0xfc0000),(5,0x3f000000),(6,0xfc0000000), (7,0x41041041),(8,0x82082082),(9,0x104104104),(10,0x208208208),(11,0x410410410),(12,0x820820820)]
def rawP:J ℕ:=rawInputs.map Prod.snd
def rankP:J ℕ:=[0x3f,0xfc0,0x3f000,0xfc0000,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
def MAXR:ℕ:=12
def FF:ℕ:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
section CoreTheory
variable {R:ℕ->ℕ}
def op (d:O) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma t6 (d:O) (a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,Nat.and_comm,Nat.or_comm]
lemma X8 (d:O) (a b i:ℕ):(op d a b).testBit i =
  bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp[op]
lemma gh (d:O) (a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ) (_:O) (a b:ℕ):Prop:=R a=0\/R b=0
lemma Al.symm {d:O} {a b:ℕ} (h:Al R d a b):Al R d b a:=Or.symm h
def Z0:ℕ->ℕ:=fun _=>0
lemma V3 (d:O) (a b:ℕ):Al Z0 d a b:=lI rfl
def k5 (ra rb:ℕ) (d:O):ℕ:=
 bif ble ra rb then ra*32+rb*2+(bif d then 1 else 0)
 else rb*32+ra*2+(bif d then 1 else 0)
lemma G3 (ra rb:ℕ) (d:O):k5 ra rb d=k5 rb ra d:=by
 unfold k5;cases h1:ble ra rb<;>cases h2:ble rb ra
 · have:rb<ra:=by by_contra hc;rw[bT (by omega)] at h1;simp at h1
   have:ra<rb:=(by by_contra hc;rw[bT (by omega)] at h2;simp at h2)
   omega
 {simp};{simp}
 · have:ra=rb:=le_antisymm (bL h1) (bL h2)
   subst this;simp
lemma cj {ra rb ra' rb':ℕ} {d d':O} (q:ra≤15) (hb:rb≤15) (m:ra'≤15) (j:rb'≤15) (h:k5 ra rb d=k5 ra' rb' d') :
    d=d'/\((ra=ra'/\rb=rb')\/(ra=rb'/\rb=ra')):=by
  unfold k5 at h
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
inductive w7 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:tg∈S->w7 R m tg q S
 | bi {q:ℕ} {S:Set ℕ} {d:O} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
  w7 R m tg q (insert (op d a b) S)->w7 R m tg (q+1) S
lemma w7.mono {m tg q:ℕ} {S:Set ℕ} (h:w7 R m tg q S) :
  ∀ {q':ℕ} {e:Set ℕ},q≤q'->S ⊆ e->w7 R m tg q' e:=by
 induction h with
 | done h => intro q' e _ c;exact .done (c h)
 | bi h1 h2 ha _ ih => intro q' e j c;obtain ⟨r,rfl⟩:∃ r,q'=r+1:=⟨q'-1,by omega⟩;exact .bi (c h1) (c h2) ha (ih (by omega) (Set.insert_subset_insert c))
lemma w7.rel {R':ℕ->ℕ} {m tg q:ℕ} {S:Set ℕ} (h:w7 R m tg q S)
  (e:∀ d a b,Al R d a b->Al R' d a b):w7 R' m tg q S:=by
 induction h with
 | done h => exact .done h
 | bi h1 h2 c _ ih => exact .bi h1 h2 (e _ _ _ c) ih
inductive m3 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->I ℕ->Prop
 | stop:m3 R m tg 0 {tg}
 | bi {k:ℕ} {d:O} {a b:ℕ} {U:I ℕ}:a≠b->Al R d a b ->
  m3 R m tg k (insert (op d a b) U)->m3 R m tg (k+1) (insert a (insert b U))
inductive C8 (R : ℕ->ℕ) (lb m tg : ℕ) : ℕ->I ℕ->Prop
 | stop:C8 R lb m tg 0 {tg}
 | bi {k:ℕ} {d:O} {a b:ℕ} {U:I ℕ}:a≠b ->
  (R a=0\/R b=0\/lb≤k5 (R a) (R b) d) ->
  C8 R lb m tg k (insert (op d a b) U)->C8 R lb m tg (k+1) (insert a (insert b U))
lemma C8.rel {R:ℕ->ℕ} {lb lb' m tg k:ℕ} {S:I ℕ}
  (h:C8 R lb m tg k S) (c:lb'≤lb):C8 R lb' m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun e => lTr c e)) ih
lemma C8.toZ0 {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:C8 R lb m tg k S):m3 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (V3 _ _ _) ih
lemma C8.ofR {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:m3 R m tg k S):C8 R lb m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id lI) ih
lemma m3.toZ0 {R:ℕ->ℕ} {m tg k:ℕ} {S:I ℕ}
  (h:m3 R m tg k S):m3 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (V3 _ _ _) ih
lemma m3.sol {m tg k:ℕ} {S:I ℕ} (h:m3 R m tg k S):w7 Z0 m tg k (S:Set ℕ):=by
 induction h with
 | stop => exact .done (by simp)
 | @bi k d a b U _ _ _ ih => refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (V3 _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx ⊢;tauto
lemma w7.live {m tg q:ℕ} {S:Set ℕ} (h:w7 R m tg q S) :
  ∃ k≤q,∃ z:I ℕ,(z:Set ℕ) ⊆ S/\m3 R m tg k z:=by
 induction h with
 | @done q S h => exact ⟨0,by omega,{tg},by simpa using h,.stop⟩
 | @bi q S d a b w hb hal _ ih => obtain ⟨k,hk,s,r,t⟩:=ih;by_cases v:op d a b∈s;{by_cases j:a=b;{subst j;rw[gh] at r;exact ⟨k,by omega,s,fun x c=>(r c).elim (fun e=>e▸w) id,t⟩};refine ⟨k+1,by omega,insert a (insert b (s.erase (op d a b))),?_,.bi j hal (by rwa[Finset.insert_erase v])⟩;intro x c;simp at c;rcases c with rfl|rfl|⟨h1,h2⟩;{exact w};{exact hb};{exact (r h1).resolve_left h2}};{exact ⟨k,by omega,s,fun x c=>(r c).resolve_left (fun e=>v (e▸c)),t⟩}
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma Q5 {m:ℕ} {S c:Set ℕ} (h:S ⊆ c):C m S ⊆ C m c:=Set.union_subset_union_left _ h
lemma v7 (m:ℕ) (S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Bi (R:ℕ->ℕ) (d:O) (a b:ℕ) (S c:I ℕ):Prop:=a≠b/\∃ U,S=insert a (insert b U)/\c=insert (op d a b) U/\Al R d a b
lemma Bi.live {m tg a b k:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j) (q:m3 R m tg k j) :
 m3 R m tg (k+1) S:=(by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact .bi e c q)
lemma Bi.symm {a b:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j):Bi R d b a S j:=by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact ⟨e.symm,U,insert_comm _ _ _,by rw[t6],c.symm⟩
lemma Bi.sub {a b:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) :
  a∈S/\b∈S/\c ⊆ insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h;refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def J9 (R:ℕ->ℕ) (m tg k:ℕ) (S:I ℕ):Prop:=m3 R m tg k S/\∀ q<k,¬ w7 Z0 m tg q (C m S)
lemma Bi.sol {m tg a b q:ℕ} {d:O} {S e:I ℕ} (h:Bi R d a b S e)
   (j:w7 Z0 m tg q (C m e)):w7 Z0 m tg (q+1) (C m S):=by
 obtain ⟨r,hb,c⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (v7 _ _ (by simpa using r)) (v7 _ _ (by simpa using hb)) (V3 _ _ _) (j.mono le_rfl ?_);intro x hx;rcases hx with hx|hx
 · have:=c hx;simp at this
   rcases this with rfl|h';{exact lI rfl};{exact lR (lI h')}
 {exact lR (lR hx)}
lemma Bi.min {m tg a b k:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) (r:m3 R m tg k c) (j:∀ q<k+1,¬ w7 Z0 m tg q (C m S)):J9 R m tg k c:=⟨r,fun q s e=>j (q+1) (by omega) (h.sol e)⟩
lemma Bi.fresh {m tg a b k:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c)
  (r:m3 R m tg k c) (j:∀ q<k+1,¬ w7 Z0 m tg q (C m S)):op d a b∉C m S:=by
 intro s;apply j k (by omega);refine r.sol.mono le_rfl fun x e=>?_
 have:=h.sub.2.2 e;simp at this
 rcases this with rfl|h';{exact s};{exact lI h'}
lemma J9.size {m tg:ℕ}:∀ {k:ℕ} {S:I ℕ},J9 R m tg k S->S.card≤k+1:=by
 intro k S ⟨c,s⟩
 induction c with
 | stop => simp
 | @bi k d a b U q j c e => have r:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨q,U,rfl,rfl,j⟩;have e:=e (r.min c s).2;have t:op d a b∉U:=fun h=>r.fresh c s (v7 _ _ (by simp[h]));have h1:=card_insert_le a (insert b U);have h2:=card_insert_le b U;rw[card_insert_of_notMem t] at e;omega
inductive Z5 (m tg : ℕ) (R : ℕ->ℕ) : ℕ->ℕ->I ℕ->Prop
 | stop {ls k:ℕ} {S:I ℕ}:S.card≤1->m3 Z0 m tg k S->Z5 m tg R ls k S
 | bi {ls k:ℕ} {d:O} {a b:ℕ} {S S1:I ℕ} :
  Bi R d a b S S1->(ls=0\/a=ls\/b=ls\/ls<op d a b) ->
  Z5 m tg R (op d a b) k S1->Z5 m tg R ls (k+1) S
lemma Z5.live {m tg:ℕ} {R:ℕ->ℕ} {ls k:ℕ} {S:I ℕ}
  (e:Z5 m tg R ls k S):m3 Z0 m tg k S:=by
 induction e with
 | stop _ hl => exact hl
 | bi hb _ _ ih => obtain ⟨c,U,rfl,rfl,_⟩:=hb;exact .bi c (V3 _ _ _) ih
lemma dy {R:ℕ->ℕ} {m tg k:ℕ} {j d2:O} {a b c e:ℕ} {S S1 S2:I ℕ} (bh:Bi R j a b S S1) (b2:Bi R d2 c e S1 S2) (hl:m3 R m tg k S2) (hm:∀ q<k+2,¬ w7 Z0 m tg q (C m S)) (hc:c≠op j a b) (he:e≠op j a b) :
  ∃ S1',Bi R d2 c e S S1'/\Bi R j a b S1' S2:=by
 obtain ⟨ax,U1,rfl,rfl,v⟩:=bh;obtain ⟨a2,U2,e1,rfl,t⟩:=b2
 have a1:op j a b∉insert a (insert b U1):=fun h =>
  (Bi.fresh (⟨ax,U1,rfl,rfl,v⟩:Bi R j a b _ _) (Bi.live ⟨a2,U2,e1,rfl,t⟩ hl) hm) (v7 _ _ (by simpa using h))
 have z:op j a b∉U1:=fun h=>a1 (by simp[h]);have r:op j a b∈insert c (insert e U2):=(by rw[← e1];simp);have w:op j a b∈U2:=(by simp only[CL] at r;rcases r with h|h|h;{exact absurd h.symm hc};{exact absurd h.symm he};{exact h});set U:=U2.erase (op j a b) with hU;have b0:U2=insert (op j a b) U:=(Finset.insert_erase w).symm;have a0:op j a b∉U:=Finset.notMem_erase _ _
 have s:U1=insert c (insert e U):=by
  have h1:(insert (op j a b) U1).erase (op j a b)=(insert c (insert e U2)).erase (op j a b):=congrArg (·.erase (op j a b)) e1
  rw[Finset.erase_insert z,b0] at h1;rw[h1];ext x;simp only[CM,CL];constructor;{rintro ⟨b1,rfl|rfl|rfl|hx⟩;{exact lI rfl};{exact lR (lI rfl)};{exact absurd rfl b1};{exact lR (lR hx)}};{rintro (rfl|rfl|hx);{exact ⟨hc,lI rfl⟩};{exact ⟨he,lR (lI rfl)⟩};{exact ⟨fun h=>a0 (h▸hx),lR (lR (lR hx))⟩}}
 refine ⟨insert (op d2 c e) (insert a (insert b U)),⟨a2,insert a (insert b U),?_,rfl,t⟩, ⟨ax,insert (op d2 c e) U,?_,?_,v⟩⟩;{rw[s];ext x;simp only[CL];tauto};{ext x;simp only[CL];tauto};{rw[b0];ext x;simp only[CL];tauto}
def gd (R:ℕ->ℕ) (m tg ls k:ℕ) (S:I ℕ):Prop:=∀ k0 d a b S1,k=k0+1->Bi R d a b S S1->m3 R m tg k0 S1->(ls=0\/a=ls\/b=ls\/ls<op d a b)
lemma jf (R:ℕ->ℕ) (m tg k:ℕ) (S:I ℕ):gd R m tg 0 k S:=fun _ _ _ _ _ _ _ _=>lI rfl
lemma aq {m tg:ℕ} : ∀ (k:ℕ) (R:ℕ->ℕ) (ls:ℕ) (S:I ℕ),
  J9 R m tg k S->gd R m tg ls k S->Z5 m tg R ls k S:=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro R ls S z ax;by_cases r:2≤S.card
  · classical
    have a2:∃ o,∃ q d a b t,k=q+1/\Bi R d a b S t/\m3 R m tg q t/\op d a b=o:=by
     cases c2:z.1 with
     | stop => simp at r
     | @bi q d a b U bs bh j => exact ⟨op d a b,q,d,a,b,insert (op d a b) U,rfl,⟨bs,U,rfl,rfl,bh⟩,j,rfl⟩
    obtain ⟨q,d,a,b,t,rfl,hb,j,b0⟩:=Nat.find_spec a2;have v:=ax q d a b t rfl hb j;have w:gd R m tg (op d a b) q t:=(by intro k1 d2 c e S2 b1 s h;by_cases hc:c=op d a b;{exact lR (lI hc)};{by_cases he:e=op d a b;{exact lR (lR (lI he))};{subst b1;obtain ⟨S1',a0,a1⟩:=dy hb s h z.2 hc he;have c1:op d a b≤op d2 c e:=(by rw[b0];exact Nat.find_min' a2 ⟨k1+1,d2,c,e,S1',rfl,a0,a1.live h,rfl⟩);have c0:op d2 c e≠op d a b:=(by intro b2;have x:op d a b∈t:=(by obtain ⟨_,U,_,rfl,_⟩:=hb;simp);exact s.fresh h (hb.min (s.live h) z.2).2 (b2▸v7 _ _ x));exact lR (lR (lR (by omega)))}});exact .bi hb v (ih q (by omega) R (op d a b) t (hb.min j z.2) w)
  {exact .stop (by omega) z.1.toZ0}
lemma ee {R:ℕ->ℕ} (fx:∀ x,R x≤15) (j:∀ x y,R x≠0->R x=R y->x=y) {m tg lb k:ℕ} {S:I ℕ} (hl:C8 R lb m tg k S) (hm:∀ q<k,¬ w7 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) : m3 R m tg k S \/ ∃ k0 d a b S1,k=k0+1/\R a≠0/\R b≠0/\lb≤k5 (R a) (R b) d/\Bi Z0 d a b S S1 /\
    C8 R (k5 (R a) (R b) d+1) m tg k0 S1:=by
 induction hl with
 | stop => exact lI .stop
 | @bi k d0 a b U w a0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have b2:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl fun x hx=>?_;simp only[coe_insert,DC,mem_coe] at hx;rcases hx with rfl|hx;{exact hg};{exact lI (lR (by simp[hx]))});have c1:op d0 a b∉U:=fun h=>b2 (lI (lR (by simp[h])));have bh:R (op d0 a b)=0:=(by by_contra h;exact b2 (lI (lI h)));have a2:∀ q<k,¬ w7 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (V3 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,DC,mem_coe] at hx;rcases hx with rfl|hx;{exact lI rfl};{exact lR (lI (lR (by simp[hx])))}};{exact lR (lR hx)});rcases ih a2 with h|⟨k0,d,x,y,S1,rfl,hx,hy,v,⟨b0,V,e1,rfl,_⟩,t⟩
  · by_cases r:R a≠0/\R b≠0
    · have s:lb≤k5 (R a) (R b) d0:=by
        rcases a0 with h'|h'|h';{exact absurd h' r.1};{exact absurd h' r.2};{exact h'}
      refine lR ⟨k,d0,a,b,_,rfl,r.1,r.2,s,⟨w,U,rfl,rfl,V3 _ _ _⟩,C8.ofR h⟩
    · have ax:Al R d0 a b:=by
        by_contra hc;simp only[Al,not_or] at hc;exact r hc
      exact lI (.bi w ax h)
  · have swap_xy:∀ (c:R a=0\/R b=0\/k5 (R x) (R y) d+1≤k5 (R a) (R b) d0),
        ∃ k1 d1 a1 b1 S1',k0+1+1=k1+1/\R a1≠0/\R b1≠0/\lb≤k5 (R a1) (R b1) d1/\Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' /\
          C8 R (k5 (R a1) (R b1) d1+1) m tg k1 S1':=by
      intro c;set o:=op d0 a b with ho;have nx:x≠o:=fun e=>hx (e▸bh);have ny:y≠o:=fun e=>hy (e▸bh)
      have bs:o∈V:=by
        have:o∈insert x (insert y V):=(by rw[← e1];simp)
        simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
      have eU:U=insert x (insert y (V.erase o)):=by
        ext z;by_cases hz:z=o;{subst hz;simp[c1,Ne.symm nx,Ne.symm ny]}
        · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
          simp only[CL,hz,CQ,CM,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
      refine ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,v, ⟨b0,insert a (insert b (V.erase o)),?_,?_,V3 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CL];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
      {ext z;simp only[CL];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
      · refine .bi w c ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,← ho,Finset.insert_erase bs])
        rw[this];exact t
    by_cases r:R a≠0/\R b≠0
    · have s:lb≤k5 (R a) (R b) d0:=by
        rcases a0 with h'|h'|h';{exact absurd h' r.1};{exact absurd h' r.2};{exact h'}
      rcases Nat.lt_trichotomy (k5 (R a) (R b) d0) (k5 (R x) (R y) d) with c0|heq|hgt;{refine lR ⟨k0+1,d0,a,b,_,rfl,r.1,r.2,s,⟨w,U,rfl,rfl,V3 _ _ _⟩,?_⟩;rw[e1];exact .bi b0 (lR (lR (Nat.succ_le_of_lt c0))) (t.rel (by omega))}
      · exfalso;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=cj (fx a) (fx b) (fx x) (fx y) heq
        · have e1a:a=x:=j a x r.1 e1';have e2b:b=y:=j b y r.2 e2';subst e1a e2b;refine a2 k0 (by omega) (t.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,DC,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
        · have e1a:a=y:=j a y r.1 e1';have e2b:b=x:=j b x r.2 e2';subst e1a e2b;rw[t6 d0 b a] at t;refine a2 k0 (by omega) (t.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,DC,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
      {exact lR (swap_xy (lR (lR (Nat.succ_le_of_lt hgt))))}
    · have ax:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact r hc
      exact lR (swap_xy (ax.imp id lI))
lemma F7 (d:O) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by apply tE;intro i;cases d<;>simp[X8]<;>grind
abbrev ah (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:I ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma z3 {n x:ℕ} {S:I ℕ} (h:x∈S):x&&&n∈C n (Im n S):=lI ⟨x,by simpa using h,rfl⟩
lemma dc {n a b:ℕ} (d:O) (c:ah n a) :
  op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw[F7];rcases c with h|h<;>rw[h]<;>cases d
 {left;simp[op]};{right;right;simp[op]};{right;right;apply tE;intro i;simp[op]};{right;left;apply tE;intro i;simp[op]}
lemma gj {n a b:ℕ} (d:O) (c:ah n a) (hb:ah n b):ah n (op d a b):=by rcases dc (b:=b) d c with h|h|h;{exact lI h};{exact lR h};{unfold ah at hb ⊢;rw[h];exact hb}
lemma db {n a b:ℕ} {S:I ℕ} (d:O) (h:ah n a\/ah n b) (c:a∈S) (hb:b∈S) :
   op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases dc (b:=b) d h with e|e|e<;>rw[e]
   {simp[C]};{simp[C]};{exact z3 hb}
 · rw[t6];rcases dc (b:=a) d h with e|e|e<;>rw[e]
   {simp[C]};{simp[C]};{exact z3 c}
lemma cu {n g:ℕ} {S e:I ℕ} {Q:Set ℕ} (h:e ⊆ insert g S) (m:g&&&n∈Q)
   (c:C n (Im n S) ⊆ Q):C n (Im n e) ⊆ Q:=by
 rintro x (⟨y,j,rfl⟩|hx)
 · have:=h j;simp at this
   rcases this with rfl|h';{exact m};{exact c (z3 h')}
 {exact c (lR hx)}
lemma Bi.im {tg n a b q:ℕ} {d:O} {S e:I ℕ} (h:Bi R d a b S e) (j:w7 Z0 n (tg&&&n) q (C n (Im n e))) :
  w7 Z0 n (tg&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨m,hb,c⟩:=h.sub;refine .bi (d:=d) (z3 m) (z3 hb) (V3 _ _ _) (j.mono le_rfl (cu c ?_ (Set.subset_insert _ _)));rw[F7];exact lI rfl
lemma Bi.kill {tg n a b q:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) (j:ah n a\/ah n b) (e:w7 Z0 n (tg&&&n) q (C n (Im n c))) : w7 Z0 n (tg&&&n) q (C n (Im n S)):=e.mono le_rfl (cu h.sub.2.2 (db d j h.sub.1 h.sub.2.1) subset_rfl)
lemma J9.const {m tg n:ℕ} (fz:tg&&&n≠0) (w:tg&&&n≠n) {k:ℕ} {S:I ℕ} (h:J9 R m tg k S) :
  ∃ q,q+(S.filter (ah n)).card≤k/\w7 Z0 n (tg&&&n) q (C n (Im n S)):=by
 obtain ⟨r,hm⟩:=h
 induction r with
 | stop =>
  refine ⟨0,?_,.done (z3 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x z;simp at z;subst z;rintro (h|h);exacts [fz h,w h]
 | @bi k d a b U v t r ih =>
  have j:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨v,U,rfl,rfl,t⟩;obtain ⟨q,hq,s⟩:=ih (j.min r hm).2;have hf:op d a b∉U:=fun h=>j.fresh r hm (v7 _ _ (by simp[h]));have h1:(U.filter (ah n)).card≤((insert (op d a b) U).filter (ah n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (ah n));have cb:=card_insert_le b (U.filter (ah n));by_cases e:ah n a
  · refine ⟨q,?_,j.kill (lI e) s⟩;rw[DB,iL e,DB];by_cases c:ah n b
    · rw[iL c];rw[DB,iL (gj d e c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (ah n)));omega
    {rw[iR c];omega}
  {rw[DB,iR e,DB];by_cases c:ah n b;{refine ⟨q,?_,j.kill (lR c) s⟩;rw[iL c];omega};{refine ⟨q+1,?_,j.im s⟩;rw[iR c];omega}}
lemma J9.proper {m tg k:ℕ} (e:tg&&&m=tg) (fz:tg≠0) (w:tg≠m)
  {S:I ℕ} (s:∀ x∈S,x&&&m=x) (h:J9 R m tg k S):0∉S/\m∉S:=by
 obtain ⟨q,hq,r⟩:=h.const (n:=m) (by rwa[e]) (by rwa[e]);have t:Im m S=(S:Set ℕ):=(by ext x;constructor;{rintro ⟨y,j,rfl⟩;simp only;rw[s y j];exact j};{intro c;exact ⟨x,c,s x c⟩});rw[t,e] at r
 have key:∀ x∈S,¬ ah m x:=by
  intro x c v
  have:0<(S.filter (ah m)).card:=Finset.card_pos.2 ⟨x,by simp[c,v]⟩
  exact h.2 q (by omega) r
 exact ⟨fun z=>key 0 z (lI (by simp)),fun h1=>key m h1 (lR (by simp))⟩
def y8 (w t f:ℕ):Prop:=w.testBit t=true/\w.testBit f=false
lemma je {d:O} {a b t f:ℕ} (h:y8 (op d a b) t f):y8 a t f\/y8 b t f:=by unfold y8 at h ⊢;rw[X8,X8] at h;cases d<;>cases j:a.testBit t<;>cases hb:b.testBit t<;>cases e:a.testBit f<;>cases c:b.testBit f<;>simp_all
lemma m3.cov {m tg k:ℕ} {S:I ℕ} (j:m3 R m tg k S) {t f:ℕ} (e:tg.testBit t=true) (q:tg.testBit f=false) :
  ∃ w∈S,y8 w t f:=by
 induction j with
 | stop => exact ⟨tg,by simp,e,q⟩
 | @bi k d a b U _ _ _ ih => obtain ⟨w,hw,c⟩:=ih;simp only[CL] at hw;rcases hw with rfl|hw;{rcases je c with h|h;{exact ⟨a,by simp,h⟩};{exact ⟨b,by simp,h⟩}};{exact ⟨w,by simp[hw],c⟩}
def Uq (S:I ℕ) (w t f:ℕ):Prop:=y8 w t f/\∀ x∈S,x≠w->¬ y8 x t f
def TF (tm fm t f:ℕ):Prop:=tm.testBit t=true/\fm.testBit f=true
def Ht (tm fm:ℕ) (S:I ℕ) (a b:ℕ):Prop:=
 (∃ t h e,TF tm fm t h/\TF tm fm t e/\Uq S a t h/\Uq S b t e) /\
 (∃ f c t2,TF tm fm c f/\TF tm fm t2 f/\Uq S a c f/\Uq S b t2 f)
lemma Ht.symm {tm fm:ℕ} {S:I ℕ} {a b:ℕ} (h:Ht tm fm S a b):Ht tm fm S b a:=by obtain ⟨⟨t,q,m,tf1,tf2,e,c⟩,⟨f,j,t2,tf3,tf4,u3,u4⟩⟩:=h;exact ⟨⟨t,m,q,tf2,tf1,c,e⟩,⟨f,t2,j,tf4,tf3,u4,u3⟩⟩
def W6 (tm fm u o:ℕ):Prop:=
 (∀ t,tm.testBit t=true->o.testBit t=true->u.testBit t=true) /\
 (∀ f,fm.testBit f=true->o.testBit f=false->u.testBit f=false)
lemma W6.refl (tm fm x:ℕ):W6 tm fm x x:=⟨fun _ _ h=>h,fun _ _ h=>h⟩
lemma W6.op {tm fm a a' b b':ℕ} (d:O) (j:W6 tm fm a' a) (hb:W6 tm fm b' b) :
  W6 tm fm (op d a' b') (op d a b):=by
 constructor;{intro t c h;rw[X8] at h ⊢;cases d;{simp only[AG,AE] at h ⊢;exact ⟨j.1 t c h.1,hb.1 t c h.2⟩};{simp only[AH,AF] at h ⊢;exact h.imp (j.1 t c) (hb.1 t c)}};{intro f e h;rw[X8] at h ⊢;cases d;{simp only[AG,CU] at h ⊢;exact h.imp (j.2 f e) (hb.2 f e)};{simp only[AH,CT] at h ⊢;exact ⟨j.2 f e h.1,hb.2 f e h.2⟩}}
lemma eg {mz tm fm y:ℕ} (r:tm=T&&&mz) (s:fm=mz^^^tm)
  (v:y&&&mz=y) (t:W6 tm fm y tm):y=tm:=by
 apply tE;intro i;have c:y.testBit i=true->mz.testBit i=true:=fun h=>(by rw[← v,AA,AE] at h;exact h.2);have j:tm.testBit i=true->mz.testBit i=true:=fun h=>(by rw[r,AA,AE] at h;exact h.2)
 cases m:tm.testBit i with
 | true => exact t.1 i m m
 | false =>
  cases e:mz.testBit i with
  | false =>
   cases q:y.testBit i with
   | false => rfl
   | true => exact absurd (c q) (by simp[e])
  | true => have w:fm.testBit i=true:=(by rw[s,AC,e,m];rfl);exact t.2 i w m
lemma w7.dom_replace {mz tm fm q:ℕ} {V:Set ℕ} (v:tm=T&&&mz) (w:fm=mz^^^tm) (h:w7 Z0 mz tm q V) :
  ∀ {W:Set ℕ},(∀ x∈V,∃ y∈W,W6 tm fm y x)->(∀ y∈W,y&&&mz=y)->w7 Z0 mz tm q W:=by
 induction h with
 | done ht => intro W e c;obtain ⟨y,hyW,r⟩:=e tm ht;rw[eg v w (c y hyW) r] at hyW;exact .done hyW
 | @bi q V d a b ha hb _ _ ih => intro W e c;obtain ⟨a',m,t⟩:=e a ha;obtain ⟨b',j,s⟩:=e b hb;refine .bi (d:=d) m j (V3 _ _ _) (ih ?_ ?_);{intro x hx;rcases Set.mem_insert_iff.1 hx with rfl|hxV;{exact ⟨op d a' b',Set.mem_insert _ _,W6.op d t s⟩};{obtain ⟨y,hyW,r⟩:=e x hxV;exact ⟨y,Set.mem_insert_of_mem _ hyW,r⟩}};{intro y z;rcases Set.mem_insert_iff.1 z with rfl|hyW;{rw[F7,c a' m,c b' j]};{exact c y hyW}}
lemma Bi.no_dom {mz tm fm a b k:ℕ} {d:O} {S t:I ℕ} (r:tm=T&&&mz) (s:fm=mz^^^tm) (e:∀ x∈S,x&&&mz=x) (h:Bi R d a b S t) (hl:m3 R mz tm k t) (hm:∀ q<k+1,¬ w7 Z0 mz tm q (C mz S))
  {u:ℕ} (z:u∈C mz S) (j:W6 tm fm u (op d a b)):False:=by
 refine hm k (by omega) (hl.sol.dom_replace r s (W:=C mz S) ?_ ?_);{intro x w;have c:=h.sub.2.2 w;rw[CL] at c;rcases c with rfl|hxS;{exact ⟨u,z,j⟩};{exact ⟨x,v7 _ _ (by simpa using hxS),W6.refl tm fm x⟩}};{intro y v;rcases v with m|(rfl|rfl);{exact e y (by simpa using m)};{simp};{rw[AR]}}
abbrev n9 (tm fm n x:ℕ):Prop:=x&&&(tm&&&n)=0\/x&&&(fm&&&n)=fm&&&n
lemma gf {mz tm n:ℕ} (c:tm=T&&&mz) (e:n&&&mz=n):tm&&&n=T&&&n:=by rw[c,AQ,Nat.and_comm mz n,e]
lemma ay {mz tm fm n:ℕ} (_htm:tm=T&&&mz) (j:fm=mz^^^tm) (m:n&&&mz=n) :
  fm&&&n=n^^^(tm&&&n):=by
 apply tE;intro i;have c:n.testBit i=true->mz.testBit i=true:=fun h=>(by rw[← m,AA,AE] at h;exact h.2);rw[j,AA,AC,AC,AA];cases e:n.testBit i;{simp};{rw[c e];simp}
lemma A7 {mz tm fm n x:ℕ} {S:I ℕ} (m:tm=T&&&mz) (q:fm=mz^^^tm) (s:n&&&mz=n) (z:n9 tm fm n x) :
  ∃ u∈C n (Im n S),W6 (tm&&&n) (fm&&&n) u (x&&&n):=by
 have w:=ay m q s;rcases z with h0|h1;{refine ⟨0,lR (lI rfl),fun t j h=>?_,fun _ _ _=>by simp⟩;have e:=congrArg (fun v=>v.testBit t) h0;rw[AA,AD,j,CS] at e;rw[AA,e,AP] at h;exact bN h};{refine ⟨n,lR (lR rfl),fun t j _=>?_,fun f r h=>?_⟩;{rw[AA,AE] at j;exact j.2};{have c:=congrArg (fun v=>v.testBit f) h1;rw[AA,r,CS] at c;rw[AA,AE] at r;rw[AA,c,r.2] at h;exact bN h}}
lemma n9.op2 {tm fm n a b:ℕ} (d:O) (ha:n9 tm fm n a) (hb:n9 tm fm n b) :
   n9 tm fm n (op d a b):=by
 cases d
 · rcases ha with ha|ha;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;rw[op,AG,AA,AA,AD];rw[AA,AD] at h1;revert h1;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   · rcases hb with hb|hb;{left;apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AG,AA,AA];rw[AA] at h1 h2;revert h1 h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
 · rcases ha with ha|ha
   · rcases hb with hb|hb;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AH,AA,AB,AD];rw[AA,AD] at h1 h2;revert h1 h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {right;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;rw[op,AH,AA,AB];rw[AA] at h1;revert h1;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
lemma m6 {mz tm fm n a b:ℕ} {S:I ℕ} (d:O) (e:tm=T&&&mz) (h:fm=mz^^^tm) (r:n&&&mz=n) (z:n9 tm fm n a) (hb:b∈S) :
   ∃ u∈C n (Im n S),W6 (tm&&&n) (fm&&&n) u (op d a b&&&n):=by
 rcases z with s|h1
 · cases d;{refine A7 e h r (lI ?_);apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) s;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {refine ⟨b&&&n,z3 hb,fun t w c=>?_,fun f _ c=>?_⟩;{have m:=congrArg (fun v=>v.testBit t) s;rw[AA,AD,w,CS] at m;simp only[op,AH,AA,AB,m,AK] at c ⊢;exact c};{simp only[op,AH,AA,AB,CU,CT] at c ⊢;rcases c with ⟨_,q⟩|hnf;{exact lI q};{exact lR hnf}}}
 {cases d;{refine ⟨b&&&n,z3 hb,fun t _ c=>?_,fun f x c=>?_⟩;{simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.2,c.2⟩};{have j:=congrArg (fun v=>v.testBit f) h1;rw[AA,x,CS] at j;simp only[op,AG,AA,j,AN] at c ⊢;exact c}};{refine A7 e h r (lR ?_);apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) h1;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}}
lemma G5 {tm fm n a b:ℕ} (h:∀ t,(tm&&&n).testBit t=true->b.testBit t=true->a.testBit t=true) :
  W6 (tm&&&n) (fm&&&n) (a&&&n) (op true a b&&&n):=by
 constructor;{intro t j c;simp only[op,AH,AA,AB,AE,AF] at c ⊢;exact ⟨c.1.elim id (h t j),c.2⟩};{intro f _ c;simp only[op,AH,AA,AB,CU,CT] at c ⊢;rcases c with ⟨e,_⟩|hnf;{exact lI e};{exact lR hnf}}
lemma F3 {tm fm n a b:ℕ} (h:∀ f,(fm&&&n).testBit f=true->b.testBit f=false->a.testBit f=false) :
  W6 (tm&&&n) (fm&&&n) (a&&&n) (op false a b&&&n):=by
 constructor;{intro t _ c;simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.1,c.2⟩};{intro f e c;simp only[op,AG,AA,CU] at c ⊢;rcases c with (haf|hbf)|hnf;{exact lI haf};{exact lI (h f e hbf)};{exact lR hnf}}
lemma Bi.kill_dom {mz tm fm n a b q:ℕ} {d:O} {S v:I ℕ} (e:tm=T&&&mz) (s:fm=mz^^^tm) (t:n&&&mz=n) (h:Bi R d a b S v) {u:ℕ} (hu:u∈C n (Im n S)) (j:W6 (tm&&&n) (fm&&&n) u (op d a b&&&n)) (hs:w7 Z0 n (tm&&&n) q (C n (Im n v))) :
  w7 Z0 n (tm&&&n) q (C n (Im n S)):=by
 have m:=gf e t;have r:=ay e s t;refine hs.dom_replace m r (W:=C n (Im n S)) ?_ ?_;{rintro x (⟨y,w,rfl⟩|hx);{have c:=h.sub.2.2 w;rw[CL] at c;rcases c with rfl|hyS;{exact ⟨u,hu,j⟩};{exact ⟨y&&&n,z3 hyS,W6.refl _ _ _⟩}};{exact ⟨x,lR hx,W6.refl _ _ _⟩}};{rintro y (⟨z,_,rfl⟩|(rfl|rfl));{rw[AQ,AR]};{simp};{rw[AR]}}
lemma J9.const_dom {mz tm fm n:ℕ} (j:tm=T&&&mz) (m:fm=mz^^^tm) (w:n&&&mz=n) (fz:tm&&&n≠0) (b1:tm&&&n≠n) {k:ℕ} {S:I ℕ} (h:J9 R mz tm k S) :
  ∃ q,q+(S.filter (n9 tm fm n)).card≤k/\w7 Z0 n (tm&&&n) q (C n (Im n S)):=by
 obtain ⟨z,hm⟩:=h
 induction z with
 | stop =>
  refine ⟨0,?_,.done (z3 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;rw[hx];rintro (h0|h1);{exact fz (by rwa[← AQ,AR] at h0)};{apply b1;have a2:=ay j m w;apply tE;intro i;have a1:=congrArg (fun v=>v.testBit i) h1;have a0:=congrArg (fun v=>v.testBit i) a2;rw[AA] at a1 ⊢;rw[AA,AC,AA] at a0;cases bh:n.testBit i<;>cases b2:tm.testBit i<;>cases bs:fm.testBit i<;>simp_all}
 | @bi k d a b U b0 ax z ih =>
  have t:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨b0,U,rfl,rfl,ax⟩;obtain ⟨q,hq,hs⟩:=ih (t.min z hm).2;have hf:op d a b∉U:=fun h=>t.fresh z hm (v7 _ _ (by simp[h]));have h1:(U.filter (n9 tm fm n)).card≤((insert (op d a b) U).filter (n9 tm fm n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (n9 tm fm n));have cb:=card_insert_le b (U.filter (n9 tm fm n));by_cases r:n9 tm fm n a
  · obtain ⟨u,s,e⟩:=m6 (S:=insert a (insert b U)) d j m w r (fIo (Finset.mem_insert_self b U));refine ⟨q,?_,t.kill_dom j m w s e hs⟩;rw[DB,iL r,DB];by_cases c:n9 tm fm n b
    · rw[iL c];rw[DB,iL (n9.op2 d r c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (n9 tm fm n)));omega
    {rw[iR c];omega}
  {rw[DB,iR r,DB];by_cases c:n9 tm fm n b;{obtain ⟨u,s,e⟩:=m6 (S:=insert a (insert b U)) d j m w c (Finset.mem_insert_self a (insert b U));rw[t6] at e;refine ⟨q,?_,t.kill_dom j m w s e hs⟩;rw[iL c];omega};{refine ⟨q+1,?_,t.im hs⟩;rw[iR c];omega}}
def S4 (P:ℕ->ℕ->Prop):Prop:=∀ t f t' f':ℕ,P t f->P t' f'->P t f'
lemma X1 (x:ℕ):S4 (y8 x):=fun _ _ _ _ h1 h2=>⟨h1.1,h2.2⟩
def KS (tm fm:ℕ) (D:I ℕ) (j:ℕ) (f:ℕ->ℕ->ℕ) (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ)
  (Pi:ℕ->ℕ->ℕ->Prop):Prop:=
 (∀ t i,TF tm fm t i->f t i∈D/\e (f t i) t i) /\
 (∀ x∈D,S4 (e x)) /\
 (∀ x∈D,∀ t i,e x t i->y8 x t i) /\
 (∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,e x t i->e y t i->False) /\
 (∀ x∈D,1≤c x->∀ t i,e x t i->Pi (c x) t i) /\
 (∀ n,S4 (Pi n)) /\
 (∀ n t i,1≤n->Pi n t i->∃ y∈D,1≤c y/\c y≤n/\e y t i) /\
 (∀ x∈D,c x≤j)
lemma KS.own {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ t i,TF tm fm t i->f t i∈D/\e (f t i) t i:=h.1
lemma KS.fk {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,S4 (e x):=h.2.1
lemma KS.fp {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,∀ t i,e x t i->y8 x t i:=h.2.2.1
lemma KS.s1 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,e x t i->e y t i->False:=h.2.2.2.1
lemma KS.s2 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ x∈D,1≤c x->∀ t i,e x t i->Pi (c x) t i:=h.2.2.2.2.1
lemma KS.fq {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ n,S4 (Pi n):=h.2.2.2.2.2.1
lemma KS.s3 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ n t i,1≤n->Pi n t i->∃ y∈D,1≤c y/\c y≤n/\e y t i:=h.2.2.2.2.2.2.1
lemma KS.lab {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,c x≤j:=h.2.2.2.2.2.2.2
lemma KS.uq_env {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {r:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f r c Pi) {x t i:ℕ}
  (s:TF tm fm t i) (w:Uq D x t i):r x t i:=by
 obtain ⟨q,m⟩:=h.own t i s;have e:=h.fp _ q t i m;have v:f t i=x:=(by by_contra hne;exact w.2 _ q hne e);rwa[v] at m
lemma gn {tg tm fm:ℕ} (e:∀ t,tm.testBit t=true->tg.testBit t=true) (j:∀ i,fm.testBit i=true->tg.testBit i=false) :
  KS tm fm {tg} 0 (fun _ _=>tg) (fun _ t i=>y8 tg t i) (fun _=>0) (fun _ _ _=>False):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i htf;exact ⟨by simp,e t htf.1,j i htf.2⟩};{intro x _;exact X1 tg};{intro x c t i h;rw[Finset.mem_singleton.1 c];exact h};{intro x c y m hxy;exact absurd ((Finset.mem_singleton.1 c).trans (Finset.mem_singleton.1 m).symm) hxy};{intro x _ h;simp at h};{intro n t i t' i' h;exact h.elim};{intro n t i _ h;exact h.elim};{intro x _;exact le_rfl}
def t9 (c:ℕ->ℕ) (x y:ℕ):ℕ:=if y=x then 1 else if c y=0 then 0 else c y+1
lemma m4 (c:ℕ->ℕ) (x:ℕ):t9 c x x=1:=by unfold t9;exact iL rfl
lemma j9 (c:ℕ->ℕ) (x y:ℕ) (h:y≠x) :
  (c y=0/\t9 c x y=0)\/(1≤c y/\t9 c x y=c y+1):=by
 unfold t9;rw[iR h];by_cases e:c y=0;{rw[iL e];exact lI ⟨e,rfl⟩};{rw[iR e];exact lR ⟨by omega,rfl⟩}
lemma KS.promote {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {w:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f w c Pi) (x:ℕ) (a0:x∈D) : KS tm fm D (j+1) f (fun y t i=>(y=x/\y8 x t i)\/(y≠x/\w y t i)) (t9 c x)
     (fun n t i=>(n=1/\y8 x t i)\/(2≤n/\Pi (n-1) t i)):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i a1;obtain ⟨h1,h2⟩:=h.own t i a1;refine ⟨h1,?_⟩;by_cases m:f t i=x;{exact lI ⟨m,m▸h.fp _ h1 t i h2⟩};{exact lR ⟨m,h2⟩}}
 · intro y q t i t' i' h1 h2;rcases h1 with ⟨m,h1⟩|⟨m,h1⟩<;>rcases h2 with ⟨s,h2⟩|⟨s,h2⟩
   {exact lI ⟨m,X1 x t i t' i' h1 h2⟩};{exact absurd m s};{exact absurd s m};{exact lR ⟨m,h.fk y q t i t' i' h1 h2⟩}
 {intro y q t i h1;rcases h1 with ⟨m,h1⟩|⟨_,h1⟩;{rw[m];exact h1};{exact h.fp y q t i h1}}
 · intro y q z hz v hc t i h1 h2;by_cases e:y=x;{have r:z≠x:=fun hh=>v (e.trans hh.symm);rw[e,m4] at hc;rcases j9 c x z r with ⟨_,h3⟩|⟨_,h3⟩<;>omega}
   · by_cases r:z=x;{rw[r,m4] at hc;rcases j9 c x y e with ⟨_,h3⟩|⟨_,h3⟩<;>omega}
     · have ax:c y=c z:=by
        rcases j9 c x y e with ⟨_,h3⟩|⟨_,h3⟩ <;>
         rcases j9 c x z r with ⟨_,h4⟩|⟨_,h4⟩<;>omega
       rcases h1 with ⟨m,_⟩|⟨_,h1⟩;{exact e m};{rcases h2 with ⟨m,_⟩|⟨_,h2⟩;{exact r m};{exact h.s1 y q z hz v ax t i h1 h2}}
 {intro y q hc t i h1;rcases h1 with ⟨m,h1⟩|⟨m,h1⟩;{rw[m,m4];exact lI ⟨rfl,h1⟩};{rcases j9 c x y m with ⟨_,h3⟩|⟨h4,h3⟩;{omega};{rw[h3];refine lR ⟨by omega,?_⟩;rw[Nat.add_sub_cancel];exact h.s2 y q h4 t i h1}}}
 · intro n t i t' i' h1 h2;rcases h1 with ⟨hn,h1⟩|⟨hn,h1⟩<;>rcases h2 with ⟨a2,h2⟩|⟨a2,h2⟩
   {exact lI ⟨hn,X1 x t i t' i' h1 h2⟩};{omega};{omega};{exact lR ⟨hn,h.fq _ t i t' i' h1 h2⟩}
 {intro n t i hn h1;rcases h1 with ⟨b1,h1⟩|⟨b0,h1⟩;{exact ⟨x,a0,by rw[m4],by rw[m4];omega,lI ⟨rfl,h1⟩⟩};{obtain ⟨y,q,h3,h4,h5⟩:=h.s3 (n-1) t i (by omega) h1;by_cases e:y=x;{exact ⟨y,q,by rw[e,m4],by rw[e,m4];omega,lI ⟨e,e▸h.fp y q t i h5⟩⟩};{rcases j9 c x y e with ⟨_,h6⟩|⟨_,h6⟩;{omega};{exact ⟨y,q,by omega,by omega,lR ⟨e,h5⟩⟩}}}}
 · intro y q
   have:=h.lab y q
   by_cases e:y=x;{rw[e,m4];omega};{rcases j9 c x y e with ⟨_,h6⟩|⟨_,h6⟩<;>omega}
def T6 (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ):Prop:=(∀ t i,y8 x t i->e x t i)/\1≤c x/\(1≤c w->c x≤c w)
lemma v9 (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ) : T6 (fun y t i=>(y=x/\y8 x t i)\/(y≠x/\e y t i)) (t9 c x) w x:=⟨fun _ _ h=>lI ⟨rfl,h⟩,by rw[m4],fun h=>by rw[m4];exact h⟩
lemma X3 (j:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x y:ℕ) (e:y≠x) (m:w≠x) (h:T6 j c w y) :
   T6 (fun y t i=>(y=x/\y8 x t i)\/(y≠x/\j y t i)) (t9 c x) w y:=by
 obtain ⟨h1,h2,h3⟩:=h;refine ⟨fun t i r=>lR ⟨e,h1 t i r⟩,?_,?_⟩;{rcases j9 c x y e with ⟨_,q⟩|⟨_,q⟩<;>omega}
 · intro v
   rcases j9 c x y e with ⟨_,q⟩|⟨_,q⟩ <;>
    rcases j9 c x w m with ⟨_,s⟩|⟨_,s⟩<;>omega
lemma gp {tm fm:ℕ} {D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (r:KS tm fm D' j f e c Pi) (u v w:ℕ) (_huw:u≠w) (s:v≠w) (t:u≠v) (ka kb:O) (q:u∈D' ↔ ka=true) (m:v∈D' ↔ kb=true) : ∃ (z:ℕ) (env2:ℕ->ℕ->ℕ->Prop) (x:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop), KS tm fm D' z f env2 x Pi2/\z=j+((bif ka then 1 else 0)+(bif kb then 1 else 0)) /\
  (u∈D'->T6 env2 x w u)/\(v∈D'->T6 env2 x w v):=by
 cases ka<;>cases kb
 {exact ⟨j,e,c,Pi,r,rfl,fun h=>bN (q.1 h),fun h=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,r.promote v (m.2 rfl),rfl,fun h=>bN (q.1 h),fun _=>v9 e c w v⟩};{exact ⟨_,_,_,_,r.promote u (q.2 rfl),rfl,fun _=>v9 e c w u,fun h=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,(r.promote u (q.2 rfl)).promote v (m.2 rfl),rfl, fun _=>X3 _ _ w v u t (Ne.symm s) (v9 e c w u),fun _=>v9 _ _ w v⟩}
lemma KS.step_c {tm fm:ℕ} {D D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {bs:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f bs c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D) (cs:u≠v) (cm:w∉D) (hw:w∈D') (d0:∀ x∈D',x≠w->x∈D) (cc:ℕ->ℕ->O) (ca:∀ t i,y8 w t i->cc t i=true->y8 u t i) (c5:∀ t i,y8 w t i->cc t i=false->y8 v t i) (cx:∀ (b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b) (c2:u∈D'->T6 bs c w u) (c1:v∈D'->T6 bs c w v) : ∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop),
     KS tm fm D j f2 env2 (fun x=>if x∈D' then c x else c w) Pi:=by
 classical
 have m:∀ x,x∈D'->(if x∈D' then c x else c w)=c x:=fun x hx=>iL hx;have s:∀ x,x∉D'->(if x∈D' then c x else c w)=c w:=fun x hx=>iR hx;refine ⟨fun t i=>if f t i=w then (bif cc t i then u else v) else f t i, fun x t i=>(x∈D'/\bs x t i) \/ (x∉D'/\bs w t i/\((x=u/\cc t i=true)\/(x=v/\cc t i=false))),?_⟩;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i e0;obtain ⟨h1,h2⟩:=h.own t i e0;dsimp only;by_cases c3:f t i=w;{rw[iL c3];rw[c3] at h2;have a2:=h.fp w hw t i h2;cases b2:cc t i;{simp only[AG];refine ⟨hv,?_⟩;by_cases q:v∈D';{exact lI ⟨q,(c1 q).1 t i (c5 t i a2 b2)⟩};{exact lR ⟨q,h2,lR ⟨trivial,trivial⟩⟩}};{simp only[AH];refine ⟨hu,?_⟩;by_cases r:u∈D';{exact lI ⟨r,(c2 r).1 t i (ca t i a2 b2)⟩};{exact lR ⟨r,h2,lI ⟨trivial,trivial⟩⟩}}};{rw[iR c3];exact ⟨d0 _ h1 c3,lI ⟨h1,h2⟩⟩}}
 · intro x _ t i t' i' h1 h2;rcases h1 with ⟨hx,h1⟩|⟨hx,h1,bh⟩<;>rcases h2 with ⟨e,h2⟩|⟨e,h2,cb⟩
   {exact lI ⟨hx,h.fk x hx t i t' i' h1 h2⟩};{exact absurd hx e};{exact absurd e hx}
   · refine lR ⟨hx,h.fk w hw t i t' i' h1 h2,?_⟩;rcases bh with ⟨b1,z⟩|⟨b0,z⟩<;>rcases cb with ⟨ch,a1⟩|⟨cd,a1⟩
     {exact lI ⟨b1,cx true t i t' i' z a1⟩};{exact absurd (b1.symm.trans cd) cs};{exact absurd (ch.symm.trans b0) cs};{exact lR ⟨b0,cx false t i t' i' z a1⟩}
 {intro x _ t i h1;rcases h1 with ⟨hx,h1⟩|⟨_,h1,bh⟩;{exact h.fp x hx t i h1};{have a2:=h.fp w hw t i h1;rcases bh with ⟨b1,z⟩|⟨b0,z⟩;{rw[b1];exact ca t i a2 z};{rw[b0];exact c5 t i a2 z}}}
 · intro x hx y hy c4 hc t i h1 h2;have dm:x≠w:=fun hh=>cm (hh▸hx);have c0:y≠w:=fun hh=>cm (hh▸hy);have a0:(if x∈D' then c x else c w)=(if y∈D' then c y else c w):=hc;rcases h1 with ⟨e,h1⟩|⟨e,h1,bh⟩<;>rcases h2 with ⟨ax,h2⟩|⟨ax,h2,cb⟩
   {rw[m x e,m y ax] at a0;exact h.s1 x e y ax c4 a0 t i h1 h2};{rw[m x e,s y ax] at a0;exact h.s1 x e w hw dm a0 t i h1 h2};{rw[s x e,m y ax] at a0;exact h.s1 w hw y ax (Ne.symm c0) a0 t i h1 h2}
   · rcases bh with ⟨b1,z⟩|⟨b0,z⟩<;>rcases cb with ⟨d2,a1⟩|⟨d1,a1⟩
     {exact c4 (b1.trans d2.symm)};{rw[z] at a1;exact bN a1};{rw[z] at a1;exact bN a1};{exact c4 (b0.trans d1.symm)}
 {intro x _ hc t i h1;have a0:1≤(if x∈D' then c x else c w):=hc;dsimp only;rcases h1 with ⟨e,h1⟩|⟨e,h1,_⟩;{rw[m x e] at a0 ⊢;exact h.s2 x e a0 t i h1};{rw[s x e] at a0 ⊢;exact h.s2 w hw a0 t i h1}};{exact h.fq};{intro n t i hn h1;obtain ⟨y,hy,h3,h4,h5⟩:=h.s3 n t i hn h1;dsimp only;by_cases c0:y=w;{rw[c0] at h3 h4 h5;have a2:=h.fp w hw t i h5;cases b2:cc t i;{refine ⟨v,hv,?_,?_,?_⟩;{by_cases q:v∈D';{rw[m v q];exact (c1 q).2.1};{rw[s v q];exact h3}};{by_cases q:v∈D';{rw[m v q];exact lTr ((c1 q).2.2 h3) h4};{rw[s v q];exact h4}};{by_cases q:v∈D';{exact lI ⟨q,(c1 q).1 t i (c5 t i a2 b2)⟩};{exact lR ⟨q,h5,lR ⟨rfl,rfl⟩⟩}}};{refine ⟨u,hu,?_,?_,?_⟩;{by_cases r:u∈D';{rw[m u r];exact (c2 r).2.1};{rw[s u r];exact h3}};{by_cases r:u∈D';{rw[m u r];exact lTr ((c2 r).2.2 h3) h4};{rw[s u r];exact h4}};{by_cases r:u∈D';{exact lI ⟨r,(c2 r).1 t i (ca t i a2 b2)⟩};{exact lR ⟨r,h5,lI ⟨rfl,rfl⟩⟩}}}};{exact ⟨y,d0 y hy c0,by rw[m y hy];exact h3,by rw[m y hy];exact h4,lI ⟨hy,h5⟩⟩}};{intro x _;dsimp only;by_cases e:x∈D';{rw[m x e];exact h.lab x e};{rw[s x e];exact h.lab w hw}}
lemma KS.step {tm fm:ℕ} {D D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f e c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D) (q:u≠v) (m:w∉D) (hw:w∈D') (a2:∀ x∈D',x≠w->x∈D) (cc:ℕ->ℕ->O) (a0:∀ t i,y8 w t i->cc t i=true->y8 u t i) (z:∀ t i,y8 w t i->cc t i=false->y8 v t i) (a1:∀ (b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b) (s:u∈D'->T6 e c w u) (r:v∈D'->T6 e c w v) : ∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ),KS tm fm D j f2 env2 c2 Pi:=let ⟨f2,env2,hK⟩:=h.step_c u v w hu hv q m hw a2 cc a0 z a1 s r;⟨f2,env2,_,hK⟩
lemma J9.ks {m tg tm fm k:ℕ} {S:I ℕ} (cc:∀ t,tm.testBit t=true->tg.testBit t=true) (ch:∀ i,fm.testBit i=true->tg.testBit i=false) (hl:m3 R m tg k S) (hm:∀ q<k,¬ w7 Z0 m tg q (C m (S:Set ℕ))) : ∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (c4:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop),
    KS tm fm S j f c4 c Pi/\j+S.card=k+1:=by
 classical
 induction hl with
 | stop => exact ⟨0,_,_,_,_,gn cc ch,by simp⟩
 | @bi k d a b U ax cm hl ih =>
  have hb_bi:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨ax,U,rfl,rfl,cm⟩;obtain ⟨j,f,c4,c,Pi,hK,hj⟩:=ih (hb_bi.min hl hm).2;have a1:op d a b∉insert a (insert b U):=fun h=>hb_bi.fresh hl hm (v7 _ _ (by simpa using h));have c5:op d a b∉U:=fun h=>a1 (by simp[h]);have b1:a≠op d a b:=fun e=>a1 (by rw[← e];simp);have b0:b≠op d a b:=fun e=>a1 (by rw[← e];simp);rw[card_insert_of_notMem c5] at hj;set ka:=decide (a∈U);set kb:=decide (b∈U);have cb:a∈insert (op d a b) U ↔ ka=true:=(by simp only[CL,b1,CQ,ka,CP]);have ca:b∈insert (op d a b) U ↔ kb=true:=(by simp only[CL,b0,CQ,kb,CP]);obtain ⟨j2,env2,c2,Pi2,c0,s,bh,b2⟩:=gp hK a b (op d a b) b1 b0 ax ka kb cb ca;have c1:∀ x∈insert (op d a b) U,x≠op d a b->x∈insert a (insert b U):=fun x hx cd=>(by rcases fI1 hx with h|h;{exact absurd h cd};{simp[h]})
  have bs:∃ (f2:ℕ->ℕ->ℕ) (env3:ℕ->ℕ->ℕ->Prop) (c3:ℕ->ℕ),
      KS tm fm (insert a (insert b U)) j2 f2 env3 c3 Pi2:=by
    cases d
    · refine c0.step a b (op false a b) (by simp) (by simp) ax a1 (Finset.mem_insert_self _ _) c1 (fun _ i=>!(a.testBit i)) ?_ ?_ (fun _ _ _ _ _ _ h2=>h2) bh b2;{intro t i r a2;simp only[op,y8,AG,AA,AE,CU] at r;exact ⟨r.1.1,by cases h:a.testBit i<;>simp_all⟩}
      · intro t i r a2;simp only[op,y8,AG,AA,AE,CU] at r;have cs:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
        exact ⟨r.1.2,r.2.resolve_left (by simp[cs])⟩
    {refine c0.step a b (op true a b) (by simp) (by simp) ax a1 (Finset.mem_insert_self _ _) c1 (fun t _=>a.testBit t) ?_ ?_ (fun _ _ _ _ _ h1 _=>h1) bh b2;{intro t i r a2;simp only[op,y8,AH,AB,AF,CT] at r;exact ⟨a2,r.2.1⟩};{intro t i r a2;simp only[op,y8,AH,AB,AF,CT] at r;exact ⟨r.1.resolve_left (by simp[a2]),r.2.2⟩}}
  obtain ⟨f2,env3,c3,d0⟩:=bs;refine ⟨j2,f2,env3,c3,Pi2,d0,?_⟩;by_cases w:a∈U<;>by_cases v:b∈U
  · have a0:ka=true:=by simp[ka,w]
    have z:kb=true:=(by simp[kb,v]);have eS:insert a (insert b U)=U:=(by rw[insert_eq_of_mem v,insert_eq_of_mem w]);rw[eS];rw[a0,z] at s;simp at s;omega
  · have a0:ka=true:=by simp[ka,w]
    have z:kb=false:=(by simp[kb,v]);have eS:insert a (insert b U)=insert b U:=(by rw[insert_comm,insert_eq_of_mem w]);rw[eS,card_insert_of_notMem v];rw[a0,z] at s;simp at s;omega
  · have a0:ka=false:=by simp[ka,w]
    have z:kb=true:=(by simp[kb,v]);have eS:insert a (insert b U)=insert a U:=(by rw[insert_eq_of_mem v]);rw[eS,card_insert_of_notMem w];rw[a0,z] at s;simp at s;omega
  · have a0:ka=false:=by simp[ka,w]
    have z:kb=false:=(by simp[kb,v]);have cx:a∉insert b U:=(by simp[ax,w]);rw[card_insert_of_notMem cx,card_insert_of_notMem v];rw[a0,z] at s;simp at s;omega
def u5 (tm fm:ℕ) (S P:I ℕ) (e:O) (h:ℕ)
  (f:ℕ->ℕ->ℕ) (j:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop):Prop:=
 KS tm fm S h f j c Pi /\
 (e=true->1≤h) /\
 (∀ x∈S,x∉P->c x=0\/(e=true/\c x=h))
lemma y5 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S s:I ℕ} (cd:∀ t,tm.testBit t=true->tg.testBit t=true) (cs:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:J9 R m tg (k0+1) S) (hb:Bi R d a b S s) (hl:m3 R m tg k0 s) : ∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (w:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop) (j2:ℕ) (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop), j+s.card=k0+1 /\ KS tm fm s j f w c Pi /\ j2=j+((bif decide (a∈s) then 1 else 0)+(bif decide (b∈s) then 1 else 0)) /\ KS tm fm S j2 f2 env2 c2 Pi2 /\ (a∈s->b∉s->∀ x∈S,x≠a->c2 x=0\/2≤c2 x) /\
     (a∈s->b∈s->∀ x∈S,x≠a->x≠b->c2 x=0\/3≤c2 x):=by
 classical
 obtain ⟨c1,U,e1,e2,_⟩:=id hb;obtain ⟨j,f,w,c,Pi,hK,hj⟩:=J9.ks cd cs hl (hb.min hl hm.2).2;have b1:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));have c4:a≠op d a b:=fun e=>b1 (by rw[← e,e1];simp);have c3:b≠op d a b:=fun e=>b1 (by rw[← e,e1];simp);have ca:a∈S:=(by rw[e1];simp);have c5:b∈S:=(by rw[e1];simp);have bs:op d a b∈s:=(by rw[e2];simp);have cb:∀ x∈s,x≠op d a b->x∈S:=fun x hx ch=>(by rw[e2] at hx;rw[e1];rcases fI1 hx with h|h;exact absurd h ch;simp[h])
 have z:∀ {j2:ℕ} {env2:ℕ->ℕ->ℕ->Prop} {c2:ℕ->ℕ} {Pi2:ℕ->ℕ->ℕ->Prop}, KS tm fm s j2 f env2 c2 Pi2 -> (a∈s->T6 env2 c2 (op d a b) a)->(b∈s->T6 env2 c2 (op d a b) b) ->
     ∃ f3 env3,KS tm fm S j2 f3 env3 (fun x=>if x∈s then c2 x else c2 (op d a b)) Pi2:=by
   intro j2 env2 c2 Pi2 a0 bh b2;cases d
   · exact a0.step_c a b (op false a b) ca c5 c1 b1 bs cb (fun _ i=>!(a.testBit i))
      (fun t i q b0=>by
       simp only[op,y8,AG,AA,AE,CU] at q
       exact ⟨q.1.1,by cases h:a.testBit i<;>simp_all⟩)
      (fun t i q b0=>by
       simp only[op,y8,AG,AA,AE,CU] at q;have d0:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
       exact ⟨q.1.2,q.2.resolve_left (by simp[d0])⟩)
      (fun _ _ _ _ _ _ h2=>h2) bh b2
   · exact a0.step_c a b (op true a b) ca c5 c1 b1 bs cb (fun t _=>a.testBit t)
      (fun t i q b0=>by
       simp only[op,y8,AH,AB,AF,CT] at q
       exact ⟨b0,q.2.1⟩)
      (fun t i q b0=>by
       simp only[op,y8,AH,AB,AF,CT] at q
       exact ⟨q.1.resolve_left (by simp[b0]),q.2.2⟩)
      (fun _ _ _ _ _ h1 _=>h1) bh b2
 by_cases r:a∈s<;>by_cases v:b∈s
 · have a0:=(hK.promote a r).promote b v;let a2:ℕ->ℕ->ℕ->Prop:=fun y t i=>(y=a/\y8 a t i)\/(y≠a/\w y t i)
   have bh:a∈s->T6 (fun y t i=>(y=b/\y8 b t i)\/(y≠b/\a2 y t i)) (t9 (t9 c a) b) (op d a b) a:=fun _ =>
     X3 a2 (t9 c a) (op d a b) b a c1 (Ne.symm c3) (v9 w c (op d a b) a)
   have b2:b∈s->T6 (fun y t i=>(y=b/\y8 b t i)\/(y≠b/\a2 y t i)) (t9 (t9 c a) b) (op d a b) b:=fun _ =>
     v9 a2 (t9 c a) (op d a b) b
   obtain ⟨f3,env3,a1⟩:=z a0 bh b2;refine ⟨j,f,w,c,Pi,j+2,f3,env3,_,_,hj,hK,by simp[r,v],a1, fun _ cm=>absurd v cm,fun _ _ x _ c0 cc=>?_⟩;by_cases ax:x∈s;{rw[iL ax];rcases j9 (t9 c a) b x cc with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases j9 c a x c0 with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
   {rw[iR ax];rcases j9 (t9 c a) b (op d a b) (Ne.symm c3) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases j9 c a (op d a b) (Ne.symm c4) with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
 {have a0:=hK.promote a r;obtain ⟨f3,env3,a1⟩:=z a0 (fun _=>v9 w c (op d a b) a) (fun h=>absurd h v);refine ⟨j,f,w,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,v],a1, fun _ _ x _ c0=>?_,fun _ cx=>absurd cx v⟩;by_cases ax:x∈s;{rw[iL ax];rcases j9 c a x c0 with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}};{rw[iR ax];rcases j9 c a (op d a b) (Ne.symm c4) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}}};{have a0:=hK.promote b v;obtain ⟨f3,env3,a1⟩:=z a0 (fun h=>absurd h r) (fun _=>v9 w c (op d a b) b);exact ⟨j,f,w,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,v],a1, fun h=>absurd h r,fun h=>absurd h r⟩};{obtain ⟨f3,env3,a1⟩:=z hK (fun h=>absurd h r) (fun h=>absurd h v);exact ⟨j,f,w,c,Pi,j,f3,env3,_,_,hj,hK,by simp[r,v],a1, fun h=>absurd h r,fun h=>absurd h r⟩}
lemma y6 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (ax:∀ t,tm.testBit t=true->tg.testBit t=true) (bh:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:J9 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:m3 R m tg k0 S') (bs:S.card=k0+1) (q:a∈S') (s:b∉S') :
  ∃ f c3 c Pi,u5 tm fm S {a} false 1 f c3 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have v:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));have a2:op d a b∉U:=fun h=>v (by rw[e1];simp[h]);have a1:a≠op d a b:=fun e=>v (by rw[← e,e1];simp);have c1:a∈U:=(by rw[e2,CL] at q;exact q.resolve_left a1);have c0:b∉U:=fun h=>s (by rw[e2];simp[h]);have w:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c1]);rw[e2,eS,card_insert_of_notMem a2,card_insert_of_notMem c0]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,b2,z,b1,_⟩:=y5 ax bh hm hb hl;simp only[q,s,decide_true,decide_false,AH,AG] at b2;have r:j2=1:=(by omega);subst r;refine ⟨f2,env2,c2,Pi2,z,fun h=>bN h,fun x hx a0=>?_⟩;have b0:x≠a:=fun e=>a0 (by simp[e]);have c4:=z.lab x hx;rcases b1 q s x hx b0 with h0|hge;{exact lI h0};{omega}
lemma M5 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (b0:∀ t,tm.testBit t=true->tg.testBit t=true) (bs:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:J9 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:m3 R m tg k0 S') (c0:k0≤S.card) (s:a∈S') (w:b∉S') :
  ∃ f c4 c Pi,u5 tm fm S {a} true 2 f c4 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have z:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));have ax:op d a b∉U:=fun h=>z (by rw[e1];simp[h]);have a2:a≠op d a b:=fun e=>z (by rw[← e,e1];simp);have c3:a∈U:=(by rw[e2,CL] at s;exact s.resolve_left a2);have c1:b∉U:=fun h=>w (by rw[e2];simp[h]);have a0:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c3]);rw[e2,eS,card_insert_of_notMem ax,card_insert_of_notMem c1]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bh,q,b2,_⟩:=y5 b0 bs hm hb hl;simp only[s,w,decide_true,decide_false,AH,AG] at bh;have r:j2≤2:=(by omega);have v:KS tm fm S 2 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,fun x hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,v,fun _=>by omega,fun x hx a1=>?_⟩;have b1:x≠a:=fun e=>a1 (by simp[e]);have c5:=v.lab x hx;rcases b2 s w x hx b1 with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
lemma Z3 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (b2:∀ t,tm.testBit t=true->tg.testBit t=true) (c0:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:J9 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:m3 R m tg k0 S') (c1:S.card=k0) (r:a∈S') (q:b∈S') :
  ∃ f c5 c Pi,u5 tm fm S ({a,b}:I ℕ) false 2 f c5 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have v:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));have b1:op d a b∉U:=fun h=>v (by rw[e1];simp[h]);have b0:a≠op d a b:=fun e=>v (by rw[← e,e1];simp);have ax:b≠op d a b:=fun e=>v (by rw[← e,e1];simp);have c4:a∈U:=(by rw[e2,CL] at r;exact r.resolve_left b0);have c3:b∈U:=(by rw[e2,CL] at q;exact q.resolve_left ax);have z:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c3,insert_eq_of_mem c4]);rw[e2,eS,card_insert_of_notMem b1]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bs,a0,_,bh⟩:=y5 b2 c0 hm hb hl;simp only[r,q,decide_true,AH] at bs;have w:j2=2:=(by omega);subst w;refine ⟨f2,env2,c2,Pi2,a0,fun h=>bN h,fun x hx s=>?_⟩;have a2:x≠a:=fun e=>s (by simp[e]);have a1:x≠b:=fun e=>s (by simp[e]);have ca:=a0.lab x hx;rcases bh r q x hx a2 a1 with h0|hge;{exact lI h0};{omega}
lemma Z2 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (bh:∀ t,tm.testBit t=true->tg.testBit t=true) (c1:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:J9 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:m3 R m tg k0 S') (c3:k0≤S.card+1) (v:a∈S') (s:b∈S') :
  ∃ f ca c Pi,u5 tm fm S ({a,b}:I ℕ) true 3 f ca c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have a0:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));have b2:op d a b∉U:=fun h=>a0 (by rw[e1];simp[h]);have b1:a≠op d a b:=fun e=>a0 (by rw[← e,e1];simp);have b0:b≠op d a b:=fun e=>a0 (by rw[← e,e1];simp);have c5:a∈U:=(by rw[e2,CL] at v;exact v.resolve_left b1);have c4:b∈U:=(by rw[e2,CL] at s;exact s.resolve_left b0);have a1:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c4,insert_eq_of_mem c5]);rw[e2,eS,card_insert_of_notMem b2]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,c0,q,_,bs⟩:=y5 bh c1 hm hb hl;simp only[v,s,decide_true,AH] at c0;have r:j2≤3:=(by omega);have z:KS tm fm S 3 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,fun x hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,z,fun _=>by omega,fun x hx w=>?_⟩;have ax:x≠a:=fun e=>w (by simp[e]);have a2:x≠b:=fun e=>w (by simp[e]);have cb:=z.lab x hx;rcases bs v s x hx ax a2 with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
inductive r8 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->I ℕ->I ℕ->Prop
 | stop:r8 R m tg 0 {tg} ∅
 | bi {k:ℕ} {d:O} {a b:ℕ} {U G:I ℕ}:a≠b ->
  r8 R m tg k (insert (op d a b) U) G ->
  r8 R m tg (k+1) (insert a (insert b U))
   (if R a≠0/\R b≠0 then insert (k5 (R a) (R b) d) G else G)
lemma m3.toG {m tg k:ℕ} {S:I ℕ} (h:m3 Z0 m tg k S):∃ G,r8 R m tg k S G:=by
 induction h with
 | stop => exact ⟨∅,.stop⟩
 | bi c _ _ ih => obtain ⟨G,e⟩:=ih;exact ⟨_,.bi c e⟩
lemma r8.toZ0 {m tg k:ℕ} {S G:I ℕ} (h:r8 R m tg k S G):m3 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ ih => exact .bi hab (V3 _ _ _) ih
lemma r8.toR {m tg k:ℕ} {S G:I ℕ} (h:r8 R m tg k S G) (c:G=∅):m3 R m tg k S:=by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl q => by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;exact absurd c (Finset.insert_ne_empty _ _)};{rw[iR j] at c;have e:Al R d a b:=(by by_contra hc;simp only[Al,not_or] at hc;exact j hc);exact .bi hab e (q c)}
lemma r8.toLiveL {lb m tg k:ℕ} {S G:I ℕ} (h:r8 R m tg k S G) (c:∀ g∈G,lb≤g) :
  C8 R lb m tg k S:=by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl q => by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;refine .bi hab (lR (lR (c _ (by simp)))) (q fun g r=>c g (by simp[r]))};{rw[iR j] at c;have e:R a=0\/R b=0:=(by by_contra hc;push Not at hc;exact j hc);exact .bi hab (e.imp id lI) (q c)}
lemma r8.mem_lt {m tg k:ℕ} {S G:I ℕ} (fx:∀ x,R x≤15) (h:r8 R m tg k S G) :
  ∀ g∈G,g<512:=by
 induction h with
 | stop => simp
 | @bi k d a b U G' hab hl ih =>
  intro g hg;by_cases c:R a≠0/\R b≠0
  · rw[iL c,CL] at hg;rcases hg with rfl|hg;{unfold k5;have:=fx a;have:=fx b;cases d<;>cases ble (R a) (R b)<;>simp<;>omega}
    {exact ih g hg}
  {rw[iR c] at hg;exact ih g hg}
lemma V0 {R:ℕ->ℕ} (fx:∀ x,R x≤15) (r:∀ x y,R x≠0->R x=R y->x=y) {m tg k:ℕ} {S G:I ℕ} (hl:r8 R m tg k S G) (hm:∀ q<k,¬ w7 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) (w:G.Nonempty) : ∃ s d a b S1,k=s+1/\R a≠0/\R b≠0/\k5 (R a) (R b) d=G.min' w /\
    Bi Z0 d a b S S1/\r8 R m tg s S1 (G.erase (G.min' w)):=by
 classical
 induction hl with
 | stop => simp at w
 | @bi k d0 a b U G' b1 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have bs:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl fun x hx=>?_;simp only[coe_insert,DC,mem_coe] at hx;rcases hx with rfl|hx;exact hg;exact lI (lR (by simp[hx])));have c4:op d0 a b∉U:=fun h=>bs (lI (lR (by simp[h])));have c0:R (op d0 a b)=0:=(by by_contra h;exact bs (lI (lI h)));have a0:∀ q<k,¬ w7 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (V3 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,DC,mem_coe] at hx;rcases hx with rfl|hx;exact lI rfl;exact lR (lI (lR (by simp[hx])))};{exact lR (lR hx)})
  have swap_xy:∀ {s:ℕ} {d:O} {x y:ℕ} {V G1:I ℕ}, k=s+1->R x≠0->R y≠0->x≠y -> insert (op d0 a b) U=insert x (insert y V) -> r8 R m tg s (insert (op d x y) V) G1 -> ∃ S1',Bi Z0 d x y (insert a (insert b U)) S1' /\
        r8 R m tg (s+1) S1' (if R a≠0/\R b≠0 then insert (k5 (R a) (R b) d0) G1 else G1):=by
    intro s d x y V G1 _ hx hy t e1 j;set o:=op d0 a b with ho;have nx:x≠o:=fun e=>hx (e▸c0);have ny:y≠o:=fun e=>hy (e▸c0)
    have c2:o∈V:=by
      have:o∈insert x (insert y V):=(by rw[← e1];simp)
      simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
    have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o;{subst hz;simp[c4,Ne.symm nx,Ne.symm ny]}
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[CL,hz,CQ,CM,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
    refine ⟨insert a (insert b (insert (op d x y) (V.erase o))), ⟨t,insert a (insert b (V.erase o)),?_,?_,V3 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CL];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
    {ext z;simp only[CL];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
    · refine .bi b1 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,← ho,Finset.insert_erase c2])
      rw[this];exact j
  by_cases v:R a≠0/\R b≠0
  · simp only[iL v] at w ⊢;set g0:=k5 (R a) (R b) d0;by_cases c1:G'=∅;{subst c1;have c:({g0}:I ℕ).min' w=g0:=Finset.min'_singleton g0;refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,v.1,v.2,c.symm,⟨b1,U,rfl,rfl,V3 _ _ _⟩,?_⟩;have b0:({g0}:I ℕ).erase (({g0}:I ℕ).min' w)=∅:=(by rw[c];simp);change r8 R m tg k (insert (op d0 a b) U) (({g0}:I ℕ).erase (({g0}:I ℕ).min' w));rw[b0];exact hl}
    · have b2:G'.Nonempty:=Finset.nonempty_iff_ne_empty.2 c1;set g':=G'.min' b2;rcases Nat.lt_trichotomy g0 g' with c3|heq|hgt
      · have c:(insert g0 G').min' w=g0:=by
          apply le_antisymm;{exact min'_le _ _ (by simp)};{exact Finset.le_min' _ _ _ fun z hz=>(by rcases fI1 hz with rfl|hz;{exact le_rfl};{exact lTr (le_of_lt c3) (min'_le _ _ hz)})}
        have bh:g0∉G':=fun hm=>by have:=min'_le G' g0 hm;omega
        refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,v.1,v.2,c.symm,⟨b1,U,rfl,rfl,V3 _ _ _⟩,?_⟩;rw[c,Finset.erase_insert bh];exact hl
      · exfalso;obtain ⟨s,d,x,y,S1,rfl,hx,hy,a2,⟨t,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=cj (fx a) (fx b) (fx x) (fx y) (heq.trans a2.symm)
        · have e1a:a=x:=r a x v.1 e1';have e2b:b=y:=r b y v.2 e2';subst e1a e2b;refine a0 s (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,DC,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
        · have e1a:a=y:=r a y v.1 e1';have e2b:b=x:=r b x v.2 e2';subst e1a e2b;rw[t6 d0 b a] at j;refine a0 s (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,DC,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
      · have c:(insert g0 G').min' w=g':=by
          apply le_antisymm;{exact min'_le _ _ (fIo (Finset.min'_mem _ _))};{exact Finset.le_min' _ _ _ fun z hz=>(by rcases fI1 hz with rfl|hz;{exact le_of_lt hgt};{exact min'_le _ _ hz})}
        obtain ⟨s,d,x,y,S1,hk,hx,hy,a2,⟨t,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy t e1 j;rw[iL v] at a1;have b0:(insert g0 G').erase ((insert g0 G').min' w)=insert g0 (G'.erase g'):=(by rw[c,Finset.erase_insert_of_ne (ne_of_gt hgt)]);refine ⟨s+1,d,x,y,S1',by omega,hx,hy,a2.trans c.symm,ax,b0▸a1⟩
  {simp only[iR v] at w ⊢;obtain ⟨s,d,x,y,S1,hk,hx,hy,a2,⟨t,V,e1,rfl,_⟩,j⟩:=ih a0 w;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy t e1 j;rw[iR v] at a1;exact ⟨s+1,d,x,y,S1',by omega,hx,hy,a2,ax,a1⟩}
end CoreTheory
section Packed
def pk:ℕ->(ℕ->ℕ)->ℕ
 | 0,_ => 0
 | n+1,f => (pk n (fun j => f (j+1)))*16+f 0
lemma B2 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j<n,f j=g j):pk n f=pk n g:=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  simp only[pk,h 0 (zero_lt_succ n)]
  congr 2;exact ih fun j c=>h (j+1) (Nat.succ_lt_succ c)
lemma cz {n:ℕ} {f g:ℕ->ℕ}:pk n f+pk n g=pk n (fun j=>f j+g j):=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih => simp only[pk];rw[← ih (f:=fun j=>f (j+1)) (g:=fun j=>g (j+1))];omega
lemma X4 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j<n,g j≤f j) :
  pk n f-pk n g=pk n (fun j=>f j-g j):=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  have q:=h 0 (zero_lt_succ n);have h1:=ih (f:=fun j=>f (j+1)) (g:=fun j=>g (j+1)) (fun j c=>h (j+1) (Nat.succ_lt_succ c))
  have e:pk n (fun j=>g (j+1))≤pk n (fun j=>f (j+1)):=by
   have:=cz (n:=n) (f:=fun j=>g (j+1)) (g:=fun j=>f (j+1)-g (j+1))
   have m:pk n (fun j=>g (j+1)+(f (j+1)-g (j+1)))=pk n (fun j=>f (j+1)):=B2 fun j c=>by have:=h (j+1) (Nat.succ_lt_succ c);omega
   omega
  simp only[pk];omega
lemma Z8 (q r i:ℕ) (j:r<16) :
   (q*16+r).testBit i=if i<4 then r.testBit i else q.testBit (i-4):=by
 by_cases h:i<4
 · rw[iL h,AX,AX]
   have h1:2^i*(2*2^(3-i))=16:=by
    have:i+(3-i)=3:=(by omega)
    calc 2^i*(2*2^(3-i))=2*(2^i*2^(3-i)):=(by ring)
    _=2*2^(i+(3-i)):=(by rw[← Nat.pow_add])
    _=2*2^3:=(by rw[this])
    _=16:=(by decide)
   have c:(q*16+r)/2^i=2*(q*2^(3-i))+r/2^i:=(by rw[show q*16=2^i*(2*(q*2^(3-i))) by rw[← h1];ring];exact mul_add_div (two_pow_pos i) _ _);rw[c,BG]
 {rw[iR h,AX,AX];have e:2^i=16*2^(i-4):=(by rw[show (16:ℕ)=2^4 by rfl,← Nat.pow_add,show 4+(i-4)=i by omega]);rw[e,← Nat.div_div_eq_div_mul];have c:(q*16+r)/16=q:=(by rw[Nat.mul_comm,mul_add_div (by omega),nDL j,BA]);rw[c]}
lemma n8 {n:ℕ} {f:ℕ->ℕ} (hb:∀ j<n,f j<16) (i:ℕ) :
  (pk n f).testBit i=if i/4<n then (f (i/4)).testBit (i %4) else false:=by
 induction n generalizing f i with
 | zero => simp[pk]
 | succ n ih => have t:=hb 0 (zero_lt_succ n);simp only[pk];rw[Z8 _ _ _ t];by_cases c:i<4;{have r:i/4=0:=nDL c;have h:i %4=i:=nML c;simp[c,r,h]};{rw[iR c,ih (fun j s=>hb (j+1) (Nat.succ_lt_succ s)) (i-4)];have q:i/4=(i-4)/4+1:=(by omega);have e:i %4=(i-4) %4:=(by omega);rw[q,e];by_cases m:(i-4)/4<n<;>simp[m]}
lemma cy {n:ℕ} {f g:ℕ->ℕ} (c:∀ j<n,f j<16) (h:∀ j<n,g j<16) :
  pk n f&&&pk n g=pk n (fun j=>f j&&&g j):=by
 apply tE;intro i;rw[AA,n8 c,n8 h,n8 (fun j e=>lLT Nat.and_le_left (c j e))];split_ifs<;>simp
lemma aj {k:ℕ} (c:k<4) (h:(8:ℕ).testBit k=true):k=3:=by
 have:∀ j:Fin 4,(8:ℕ).testBit j.val=true->j.val=3:=(by decide)
 exact this ⟨k,c⟩ h
lemma L2 {n:ℕ} {f:ℕ->ℕ} (c:∀ j<n,f j<16) :
   (pk n f&&&pk n (fun _=>8)=pk n (fun _=>8)) ↔ ∀ j<n,8≤f j:=by
 rw[cy c (fun _ _=>by omega)];constructor
 · intro h j r;have hb:=congrArg (fun x=>x.testBit (4*j+3)) h
   rw[n8 (fun k q=>lLT Nat.and_le_left (c k q)),
    n8 (fun _ _=>by omega)] at hb
   have w:(4*j+3)/4=j:=(by omega);have e:(4*j+3) %4=3:=(by omega);rw[w,e,iL r,iL r] at hb;simp only[AA] at hb;have z:(8:ℕ).testBit 3=true:=(by decide);rw[z,CS] at hb;have m:=c j r;have t:(f j)/8 %2=1:=(by rw[AX] at hb;simpa using hb);omega
 · intro h;apply tE;intro i
   rw[n8 (fun k q=>lLT Nat.and_le_left (c k q)),
    n8 (fun _ _=>by omega)]
   split_ifs with s;{rw[AA];have v:=h (i/4) s;have m:=c (i/4) s;cases e:(8:ℕ).testBit (i %4);{simp};{have h3:i %4=3:=aj (mod_lt _ (by omega)) e;rw[h3,CS];rw[AX];simp only[CP];omega}};{rfl}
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
structure K1 where
 a:J XS
 b:J XS
structure P2 where
 z1:ℕ
 z2:ℕ
structure K2 where
 ptm:ℕ
 pfm:ℕ
 w:ℕ
noncomputable section FastEval
def st (n:ℕ) (f:ℕ->O):O:=Nat.rec (motive:=fun _=>O) (f 0) (fun m _=>f (Nat.succ m)) n
def dk {α:Type} (n:ℕ) (f:ℕ->α):α:=Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
def hb (H k:ℕ):O:=beq (land (shiftRight H k) 1) 1
def s8 (ra rb:ℕ) (d:O):ℕ:= rec (add (add (shiftLeft rb 5) (shiftLeft ra 1)) (rec 0 1 d)) (add (add (shiftLeft ra 5) (shiftLeft rb 1)) (rec 0 1 d)) (ble ra rb)
def bb (n:ℕ) (chunk:ℕ) (e:J ℕ):J ℕ:= Nat.rec (motive:=fun _=>ℕ->J ℕ->J ℕ) (fun _ a=>a) (fun _ h c a => rec (dk (land c 0x1fffffffffffffff) fun w => dk (shiftRight c 61) fun c' => rec (w :: h c' a) a (beq w 0)) a (beq c 0)) n chunk e
def unpackOrc (chunks:J ℕ):J ℕ:= List.rec (motive:=fun _=>J ℕ) [] (fun ch _ c=>bb 16 ch c) chunks
def S6 (cur:ℕ) (ws:J ℕ) (f:ℕ->J ℕ->O):O:= rec (f cur ws) (List.rec (motive:=fun _=>O) false (fun w ws' _=>f w ws') ws) (beq cur 1)
def dv (cur:ℕ) (ws:J ℕ) (k:O->ℕ->J ℕ->O):O:= S6 cur ws fun w ws' => st (shiftRight w 1) fun c'=>k (beq (land w 1) 1) c' ws'
def GC:ℕ:=18
def GS:ℕ:=19
def jw:ℕ:=38
def jv:ℕ:=76
def ju:ℕ:=152
def GAllX:ℕ:=0x1000020000400008000100002000040000800010000200004000080001
def GAllY:ℕ:=0x3ffff
def jk:ℕ:=0x3ffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff
def jr:ℕ:=0x40000800010000200004000080001000020000400008000100002000040000
def g3 (u:ℕ):ℕ:= dk (lor u (shiftRight u ju)) fun u => dk (lor u (shiftRight u jv)) fun u => dk (lor u (shiftRight u jw)) fun u => land (lor u (shiftRight u GS)) GAllY
def a9 (u:ℕ):ℕ:= shiftRight (land (add u jk) jr) GC
def H4 (c:ℕ) (v:J WS):ℕ->ℕ->P2:= List.rec (motive:=fun _=>ℕ->ℕ->P2) P2.mk (fun w _ j e h => dk (lor h (land e w.sp)) fun z2' => rec (dk (lor e w.sp) fun z1'=>j z1' z2') ⟨c,c⟩ (beq z2' c)) v
def n3 (o:ℕ) (v:J WS) (k:J XS->O):O:= List.rec (motive:=fun _=>(J XS->O)->O) (fun k=>k []) (fun w _ h k => st (land w.sp o) fun u => rec (st (a9 u) fun e => st (Nat.mod e GAllY) fun xc => st (g3 u) fun y => h fun c=>k (⟨w,xc,y,e⟩ :: c)) (h fun c=>k (⟨w,0,0,0⟩ :: c)) (beq u 0)) v k
def M6 (v:J WS) (k:J XS->O):O:= List.rec (motive:=fun _=>(J XS->O)->O) (fun k=>k []) (fun w _ e k=>e fun c=>k (⟨w,0,0,0⟩ :: c)) v k
def bc (n:ℕ) (f:ℕ->ℕ):ℕ:= Nat.rec (motive:=fun _=>(ℕ->ℕ)->ℕ) (fun f=>f 0) (fun k _ f=>f (Nat.succ k)) n f
def p4 (c:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (k:J XS->O):O:= P2.rec (motive:=fun _=>O) (fun e h => rec (ret cur ws) (st (xor e h) fun o => rec (n3 o v k) (M6 v k) (beq o 0)) (beq e c)) (H4 c v 0 0)
def x4 (a b:XS):O:= rec (rec true false (beq (land a.y b.y) 0)) false (beq (land a.x b.x) 0)
def dt (a b:XS):O:= rec (x4 a b) false (beq a.w.tt b.w.tt)
def C4 (a:XS) (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun u _ c=>rec c true (x4 a u)) m
def g5 (a:XS) (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun u _ c=>rec c true (dt a u)) m
def bj (e:J XS):J XS->O:= List.rec (motive:=fun _=>J XS->O) (fun _=>false) (fun a _ c m => rec (rec (c (a :: m)) true (C4 a m)) (c m) (beq a.x 0)) e
def C3 (e:J XS):J XS->O:= List.rec (motive:=fun _=>J XS->O) (fun _=>false) (fun a _ c m => rec (rec (c (a :: m)) true (g5 a m)) (c m) (beq a.x 0)) e
def b3 (c e covSP:ℕ):O:= st c fun c => rec (st (mul c e) fun R=>beq (land R covSP) R) true (beq c 0)
def j6 (x y:J XS):J XS:= List.rec (motive:=fun _=>J XS) y (fun e _ c=>e :: c) x
def ap (l:J XS):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c=>lor e.x c) l
def dr (l:J XS):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c=>lor e.y c) l
def Q8 (l:J XS):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c=>lor e.xs c) l
def r5 (l:J XS):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c=>lor e.w.sp c) l
def n5 (a c:ℕ) (h:J XS):J XS->O:= List.rec (motive:=fun _=>J XS->O) (fun _=>true) (fun u _ e m => rec (rec (rec (rec (e (u :: m)) false (C4 u m)) (e m) (beq u.x 0)) (e m) (beq u.w.tt c)) (e m) (beq u.w.tt a)) h
def v8 (a:ℕ) (h:J XS):J XS->J XS->(J XS->J XS->O)->O:= List.rec (motive:=fun _=>J XS->J XS->(J XS->J XS->O)->O) (fun p r k=>k p r) (fun e _ c p r k=>rec (c p (e :: r) k) (c (e :: p) r k) (beq e.w.tt a)) h
def E8 (a c:ℕ) (j:J XS):J XS->J XS->(J XS->J XS->O)->O:= List.rec (motive:=fun _=>J XS->J XS->(J XS->J XS->O)->O) (fun p r k=>k p r) (fun e _ h p r k => rec (rec (h p (e :: r) k) (h (e :: p) r k) (beq e.w.tt c)) (h (e :: p) r k) (beq e.w.tt a)) j
def bu (h:J XS):J XS->(J XS->O)->O:= List.rec (motive:=fun _=>J XS->(J XS->O)->O) (fun c k=>k c) (fun u _ e c k=>rec (e (u :: c) k) (e c k) (beq u.x 0)) h
def c6 (ett etc ef ex ey c:ℕ) (h:J XS):ℕ->ℕ->ℕ->ℕ:= List.rec (motive:=fun _=>ℕ->ℕ->ℕ->ℕ) (fun fB fX fY => bc (rec (lor fB (mul fX ef)) fB (beq fX 0)) fun m => bc (rec (lor m (mul GAllX fY)) m (beq fY 0)) fun j => rec (xor c (land c j)) c (beq j 0)) (fun u _ e fB fX fY => XS.rec (motive:=fun _=>ℕ) (fun uw ux uy uxs => rec (rec (rec (rec (rec 0 (e fB fX (lor fY uy)) (beq (land uy ey) 0)) (rec (e fB (lor fX uxs) fY) (e (lor fB (mul uxs uy)) fX fY) (beq (land uy ey) 0)) (beq (land ux ex) 0)) (e fB fX fY) (beq uw.tt ett)) (e fB fX fY) (beq (land uy ef) 0)) (e fB fX fY) (beq (land ux etc) 0)) u) h
def j0 (ett etc ef c:ℕ) (e:J XS):ℕ->ℕ:= List.rec (motive:=fun _=>ℕ->ℕ) (fun fB=>rec (xor c (land c fB)) c (beq fB 0)) (fun u _ h fB => XS.rec (motive:=fun _=>ℕ) (fun uw ux uy uxs => rec (rec (rec (h (lor fB (mul uxs uy))) (h fB) (beq uw.tt ett)) (h fB) (beq (land uy ef) 0)) (h fB) (beq (land ux etc) 0)) u) e
def u6 (c:J XS):ℕ->ℕ:= List.rec (motive:=fun _=>ℕ->ℕ) (fun r=>r) (fun e _ j r=>rec (bc (xor r (land r e.w.sp)) fun h=>j h) 0 (beq r 0)) c
def b5 (h j:J XS):ℕ->ℕ:= List.rec (motive:=fun _=>ℕ->ℕ) (fun r=>r) (fun e _ q r => rec (XS.rec (motive:=fun _=>ℕ) (fun ew ex ey _ => bc (land r ew.sp) fun c => rec (bc (rec (c6 ew.tt ew.tc ew.f ex ey c h 0 0 0) (j0 ew.tt ew.tc ew.f c h 0) (Bool.and (beq ex 0) (beq ey 0))) fun m => bc (xor r m) fun s=>q s) (q r) (beq c 0)) e) 0 (beq r 0)) j
def E6 (e c:J XS) (r:ℕ) (k:ℕ->O):O:= bu e [] fun d => List.rec (motive:=fun _=>O) (st (u6 c r) k) (fun _ _ _=>st (b5 d c r) k) d
def k6 (c poss1 poss2:J XS) (r:ℕ) (k:ℕ->O):O:= bu c [] fun d => List.rec (motive:=fun _=>O) (st (u6 poss2 (u6 poss1 r)) k) (fun _ _ _=>st (b5 d poss2 (b5 d poss1 r)) k) d
def r7 (m:ℕ) (h:J XS) (k:ℕ->ℕ->J (XS×ℕ)->O) : ℕ->ℕ->J (XS×ℕ)->O:= List.rec (motive:=fun _=>ℕ->ℕ->J (XS×ℕ)->O) k (fun e _ t s v j => st (land m e.w.sp) fun c => rec (st (lor v (land s c)) fun q => st (lor s c) fun r=>t r q ((e,c) :: j)) (t s v ((e,0) :: j)) (beq c 0)) h
def j5 (j:J XS) (s:ℕ) (q:J XS) (k:ℕ->ℕ->J (XS×ℕ)->O) : ℕ->ℕ->J (XS×ℕ)->O:= List.rec (motive:=fun _=>ℕ->ℕ->J (XS×ℕ)->O) k (fun e _ t r w m => XS.rec (motive:=fun _=>O) (fun ew ex ey _ => st (land s ew.sp) fun c => rec (st (rec (c6 ew.tt ew.tc ew.f ex ey c j 0 0 0) (j0 ew.tt ew.tc ew.f c j 0) (Bool.and (beq ex 0) (beq ey 0))) fun h => rec (st (lor w (land r h)) fun v => st (lor r h) fun x=>t x v ((e,h) :: m)) (t r w ((e,0) :: m)) (beq h 0)) (t r w ((e,0) :: m)) (beq c 0)) e) q
def ez (h:J XS) (e:ℕ) (c:J XS) (k:ℕ->ℕ->J (XS×ℕ)->O) (q m:ℕ) (j:J (XS×ℕ)):O:= bu h [] fun d => List.rec (motive:=fun _=>O) (r7 e c k q m j) (fun _ _ _=>j5 d e c k q m j) d
def H0 (uq:ℕ) (es:J (XS×ℕ)) (k:J XS->O->O):J XS->O->O:= List.rec (motive:=fun _=>J XS->O->O) k (fun p _ e c ch => st (land p.2 uq) fun u => rec (st (a9 u) fun rm => st (lor p.1.x (Nat.mod rm GAllY)) fun nx => st (lor p.1.y (g3 u)) fun ny => rec (st (lor p.1.xs rm) fun nxs=>e (⟨p.1.w,nx,ny,nxs⟩ :: c) true) (rec (st (lor p.1.xs rm) fun nxs=>e (⟨p.1.w,nx,ny,nxs⟩ :: c) true) (e (p.1 :: c) ch) (beq ny p.1.y)) (beq nx p.1.x)) (e (p.1 :: c) ch) (beq u 0)) es
def A9 (h e:ℕ):ℕ->J XS->O:= Nat.rec (motive:=fun _=>J XS->O) (fun c => rec (st (xor h (land h e)) fun j => rec (E6 c c j fun u=>Bool.not (beq u 0)) false (beq j 0)) true (C3 c [])) (fun _ q c => rec (st (xor h (land h e)) fun j => rec (ez c j c (fun m r es => rec true (st (xor m r) fun uq => rec (H0 uq es (fun ndef ch => rec false (q ndef) ch) [] false) false (beq uq 0)) (beq m j)) 0 0 []) false (beq j 0)) true (C3 c []))
def A4 (cov Xh j:ℕ) (c:J XS) : J XS->J XS->O->(J XS->J XS->O->O)->O:= List.rec (motive:=fun _=>J XS->J XS->O->(J XS->J XS->O->O)->O) (fun fr d0 ch k=>k fr d0 ch) (fun e _ h fr d0 ch k => rec (rec (h fr (e :: d0) true k) (h (e :: fr) d0 ch k) (b3 (lor Xh e.xs) (lor j e.y) cov)) (h (e :: fr) d0 ch k) (beq e.x 0)) c
def P3 (uq:ℕ) (es:J (XS×ℕ)) (k:J XS->ℕ->ℕ->O->O) : J XS->ℕ->ℕ->O->O:= List.rec (motive:=fun _=>J XS->ℕ->ℕ->O->O) k (fun p _ m e h q ch => st (land p.2 uq) fun u => rec (st (a9 u) fun rm => st (lor p.1.x (Nat.mod rm GAllY)) fun nx => st (lor p.1.y (g3 u)) fun ny => rec (st (lor p.1.xs rm) fun nxs => st (lor h rm) fun c => st (lor q ny) fun j => m (⟨p.1.w,nx,ny,nxs⟩ :: e) c j true) (rec (st (lor p.1.xs rm) fun nxs => st (lor h rm) fun c => st (lor q ny) fun j => m (⟨p.1.w,nx,ny,nxs⟩ :: e) c j true) (m (p.1 :: e) h q ch) (beq ny p.1.y)) (beq nx p.1.x)) (m (p.1 :: e) h q ch) (beq u 0)) es
def K6 (v t:ℕ) (es0:J (XS×ℕ)) (k:J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) : J (XS×ℕ)->J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O:= List.rec (motive:=fun _=>J (XS×ℕ)->J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) (fun _ fr d0 e m q c ch=>k fr d0 e m q c ch) (fun h _ ih esH fr d0 e m q c ch => List.rec (motive:=fun _=>O) false (fun pH tH _ => st (land h.2 v) fun z => st (land pH.2 t) fun s => rec (rec true (st (a9 z) fun rm => st (lor h.1.x (Nat.mod rm GAllY)) fun nx => st (lor h.1.y (g3 z)) fun ny => st (lor h.1.xs rm) fun nxs => ih tH fr (⟨h.1.w,nx,ny,nxs⟩ :: d0) e m q c true) (beq s 0)) (rec (st (a9 s) fun rm => st (lor h.1.x (Nat.mod rm GAllY)) fun nx => st (lor h.1.y (g3 s)) fun ny => st (lor h.1.xs rm) fun nxs => st (lor m nxs) fun r => st (lor q ny) fun a0 => st (lor c h.1.w.sp) fun j => ih tH fr d0 (⟨h.1.w,nx,ny,nxs⟩ :: e) r a0 j true) (ih tH (h.1 :: fr) d0 e m q c ch) (beq s 0)) (beq z 0)) esH) es0
def C9 (b1 j:ℕ)
  (go:J XS->J XS->J XS->ℕ->ℕ->ℕ->O)
  (fr d0 v:J XS) (b0 Yh h:ℕ) (a1:O):O:=
 rec
  (rec
   (st (lor j (lor h (r5 fr))) fun bh =>
    rec true
     (A4 bh b0 Yh fr [] d0 false fun r w dm =>
      rec
       (st (xor b1 (land b1 j)) fun c =>
        rec
         (rec
          (k6 w w r c fun u0 =>
           k6 v v r c fun uH =>
             rec true
               (st (lor b0 (a9 u0)) fun e =>
                st (lor Yh (g3 u0)) fun a0 =>
                  rec
                    (Bool.not (beq (land (mul e a0) uH) 0))
                    false (beq e 0))
               (beq (land u0 uH) 0))
          (bu w [] fun c4 =>
           bu v [] fun c2 =>
           let run0 (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O):O:=
             List.rec (motive:=fun _=>O)
               (r7 c w (fun cc ca t=>r7 c r (fun z ax q=>k z ax t q) cc ca []) 0 0 [])
               (fun _ _ _=>j5 c4 c w (fun cc ca t=>j5 c4 c r (fun z ax q=>k z ax t q) cc ca []) 0 0 [])
               c4
           let runH (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O):O:=
             List.rec (motive:=fun _=>O)
               (r7 c v (fun cb c5 s=>r7 c r (fun x a2 m=>k x a2 s m) cb c5 []) 0 0 [])
               (fun _ _ _=>j5 c2 c v (fun cb c5 s=>j5 c2 c r (fun x a2 m=>k x a2 s m) cb c5 []) 0 0 [])
               c2
           run0 fun z ax t q =>
             runH fun x a2 s m =>
               st (xor c z) fun u0 =>
               st (xor c x) fun uH =>
                 rec true
                   (st (lor b0 (a9 u0)) fun e =>
                    st (lor Yh (g3 u0)) fun a0 =>
                      rec
                       (st (land uH (xor z ax)) fun c1 =>
                        st (land u0 (xor x a2)) fun c0 =>
                          let bs:=Bool.or (Bool.not (beq e b0)) (Bool.not (beq a0 Yh))
                          rec
                           (H0 c1 t (fun d2 e2 =>
                            P3 c0 s (fun cx cs e4 e1 =>
                             K6 c1 c0 q (fun d1 ch cd cm e3 b2 e0 =>
                              rec false
                               (go d1 ch cd cm e3 b2) e0)
                              m [] d2 cx cs e4 h e1)
                             [] e a0 e2)
                            [] bs)
                           (rec false
                            (go r w v e a0 h) bs)
                           (Bool.and (beq c1 0) (beq c0 0)))
                       true
                       (rec
                         (Bool.not (beq (land (mul e a0) uH) 0))
                         false (beq e 0)))
                   (beq (land u0 uH) 0))
          a1)
         false (beq c 0))
       (rec
        (st (lor j (lor h (r5 r))) fun c3 =>
         rec true
          (rec
            (st (xor b1 (land b1 j)) fun c =>
              rec
                (k6 w w r c fun u0 =>
                 k6 v v r c fun uH =>
                   rec true
                     (st (lor b0 (a9 u0)) fun e =>
                      st (lor Yh (g3 u0)) fun a0 =>
                       rec
                         (Bool.not (beq (land (mul e a0) uH) 0))
                         false (beq e 0))
                     (beq (land u0 uH) 0))
                false (beq c 0))
            (go r w v b0 Yh h) a1)
          (b3 b0 Yh c3))
        true (C3 w []))
       dm)
     (b3 b0 Yh bh))
   true (C3 v []))
  true (C3 d0 [])
def W8 (h e:ℕ):ℕ->J XS->J XS->J XS->ℕ->ℕ->ℕ->O:= Nat.rec (motive:=fun _=>J XS->J XS->J XS->ℕ->ℕ->ℕ->O) (fun fr d0 j m q c=>C9 h e (fun _ _ _ _ _ _=>false) fr d0 j m q c false) (fun _ r fr d0 j m q c=>C9 h e r fr d0 j m q c true)
def A3 (onOdd:O) (k:J K1->O) (f:XS) (h:J K1):J XS->J XS->J K1->O:= List.rec (motive:=fun _=>J XS->J XS->J K1->O) (fun a b r=>k (⟨a,b⟩ :: r)) (fun c _ e a b r => rec (rec (e a b (c :: r)) (e (j6 c.a a) (j6 c.b b) r) (C4 f c.b)) (rec (e (j6 c.b a) (j6 c.a b) r) onOdd (C4 f c.b)) (C4 f c.a)) h
def x5 (j:J XS):J XS->(J XS->O)->O:= List.rec (motive:=fun _=>J XS->(J XS->O)->O) (fun c k=>k c) (fun e _ h c k=>rec (h c k) (h (e :: c) k) (beq e.x 0)) j
def u7 (j:J K1):J XS->J K1->(J XS->J K1->O)->O:= List.rec (motive:=fun _=>J XS->J K1->(J XS->J K1->O)->O) (fun free e k=>k free e) (fun c _ h free e k => List.rec (motive:=fun _=>O) (h (j6 c.a free) e k) (fun _ _ _=>h free (c :: e) k) c.b) j
def h9 (e:J K1) (F:ℕ->ℕ->O):O:=
 match e with
 | [] => F 1 1
 | [c] =>
  match c.a,c.b with
  | [a0],[b0] => F a0.w.tt b0.w.tt
  | [a0],_ :: _ :: _ => F a0.w.tt 0
  | _ :: _ :: _,[b0] => F b0.w.tt 0
  | _,_ => F 0 0
 | _ :: _ :: _ => F 0 0
def z6 (j c m:ℕ) (h:J XS) (s:J K1) : ℕ->ℕ->ℕ->J XS->J XS->O:= List.rec (motive:=fun _=>ℕ->ℕ->ℕ->J XS->J XS->O) (fun xs1 q sp1 e d0=>W8 j c m h d0 e xs1 q sp1) (fun cm _ r xs1 q sp1 e d0 => rec false (st (lor xs1 (Q8 cm.b)) fun xs1B => st (lor q (dr cm.b)) fun y1B => st (lor sp1 (r5 cm.b)) fun sp1B => r xs1B y1B sp1B (j6 cm.b e) (j6 cm.a d0)) (st (lor xs1 (Q8 cm.a)) fun xs1A => st (lor q (dr cm.a)) fun y1A => st (lor sp1 (r5 cm.a)) fun sp1A => r xs1A y1A sp1A (j6 cm.a e) (j6 cm.b d0))) s
def B0 (h c j:ℕ) (q:J XS):J XS->J K1->O:= List.rec (motive:=fun _=>J K1->O) (fun m => x5 q [] fun r => u7 m r [] fun e t => z6 h c j e t 0 0 0 [] []) (fun f _ s m => rec (A3 true s f m [f] [] []) (s m) (beq f.x 0))
def B1 (h j:ℕ) (prom e:J XS):O:= st (r5 prom) fun c=>B0 h c j e e []
def g8 (c e t:ℕ):O:= rec (rec (beq t e) true (beq t c)) true (beq c 1)
def r4 (F:ℕ->ℕ->O) (onOdd:O):J XS->J K1->O:= List.rec (motive:=fun _=>J K1->O) (fun c=>u7 c [] [] fun _ h=>h9 h F) (fun f _ e c => rec (A3 onOdd e f c [f] [] []) (e c) (beq f.x 0))
def gb (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun f t c => List.rec (motive:=fun _=>O) false (fun _ _ _=>rec c true (C4 f t)) t) m
def J2 (f:XS) (m:J XS):(J XS->O)->O:= List.rec (motive:=fun _=>(J XS->O)->O) (fun k=>k []) (fun e _ c k=>rec (c k) (c (fun r=>k (e :: r))) (x4 f e)) m
def cg (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun f t e => List.rec (motive:=fun _=>O) false (fun _ c _ => List.rec (motive:=fun _=>O) false (fun _ _ _=>rec e true (J2 f t gb)) c) t) m
def cf (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun f t e => List.rec (motive:=fun _=>O) false (fun _ c _ => List.rec (motive:=fun _=>O) false (fun _ t2 _ => List.rec (motive:=fun _=>O) false (fun _ _ _=>rec e true (J2 f t cg)) t2) c) t) m
def p5 (all h:J XS):(J XS->J XS->O)->O:= List.rec (motive:=fun _=>(J XS->J XS->O)->O) (fun k=>k [] []) (fun e _ c k => rec (rec (c fun js fr=>k js (e :: fr)) (c fun js fr=>k (e :: js) fr) (g5 e all)) (c fun js fr=>k js (e :: fr)) (beq e.x 0)) h
def Q3 (c:ℕ) (js:J XS):(J (XS×ℕ)->ℕ->O)->O:= List.rec (motive:=fun _=>(J (XS×ℕ)->ℕ->O)->O) (fun k=>k [] c) (fun a _ h k=>h fun e s=>st (lor s a.w.sp) fun s'=>k ((a,s) :: e) s') js
def F2 (v j s y1 h w:ℕ) (c1 z m:J XS) : J XS->J XS->J XS->J XS->(J XS->J XS->J XS->J XS->O)->O:= List.rec (motive:=fun _=>J XS->J XS->J XS->J XS->(J XS->J XS->J XS->J XS->O)->O) (fun d0 r q c k=>k d0 r q c) (fun e _ t d0 r q c k => rec (rec (rec (t (e :: d0) r q c k) (t d0 r (e :: q) (e :: c) k) (rec false (rec (b3 (lor h e.xs) (lor w e.y) j) true (beq h 0)) (Bool.not (g5 e z)))) (rec (t d0 (e :: r) q (e :: c) k) (t d0 (e :: r) (e :: q) (e :: c) k) (rec false (rec (b3 (lor h e.xs) (lor w e.y) j) true (beq h 0)) (Bool.not (g5 e z)))) (rec false (rec (b3 (lor s e.xs) (lor y1 e.y) v) true (beq s 0)) (Bool.not (g5 e c1)))) (t d0 (e :: r) (e :: q) (e :: c) k) (beq e.x 0)) m
def G9 (c:ℕ) (r:J XS) (s:ℕ) (c0 c1:J XS) (q x h:ℕ) (c2:J XS) (m w e:ℕ):O:= st (lor h s) fun cov1_0 => st (lor cov1_0 e) fun cov2_0 => F2 cov1_0 cov2_0 q x m w c1 c2 r c0 [] [] [] fun d0 f1 f2 a0 => rec (st (lor h (r5 f1)) fun j => rec true (st (lor j (lor e (r5 f2))) fun t => rec true (k6 d0 d0 a0 c fun u0 => k6 c1 c1 f1 c fun v => k6 c2 c2 f2 c fun z => rec true (st (land u0 z) fun m1 => st (lor q (a9 m1)) fun nx1 => st (lor x (g3 m1)) fun ny1 => rec (st (land u0 v) fun m2 => st (lor m (a9 m2)) fun nx2 => st (lor w (g3 m2)) fun ny2 => rec (Bool.not (beq (land (mul nx2 ny2) (land v z)) 0)) false (beq nx2 0)) true (rec (Bool.not (beq (land (mul nx1 ny1) v) 0)) false (beq nx1 0))) (beq (land (land u0 v) z) 0)) (b3 m w t)) (b3 q x j)) true (C3 d0 [])
def A8 (a1:ℕ) (s:J XS) (t:ℕ) (a0:J (XS×ℕ)) : J XS->J XS->ℕ->ℕ->ℕ->J XS->ℕ->ℕ->ℕ->O:= List.rec (motive:=fun _=>J XS->J XS->ℕ->ℕ->ℕ->J XS->ℕ->ℕ->ℕ->O) (fun c0 z q v e x m r c=>G9 a1 s t c0 z q v e x m r c) (fun p _ ih c0 z q v e x m r c => Prod.rec (motive:=fun _=>O) (fun a suff => rec false (rec false (rec (st (lor m a.xs) fun nx2=>st (lor r a.y) fun ny2=>st (lor c a.w.sp) fun nc2 => st (lor e (lor nc2 suff)) fun h => rec true (ih c0 z q v e (a :: x) nx2 ny2 nc2) (b3 nx2 ny2 h)) true (g5 a x)) (rec (st (lor q a.xs) fun nx1=>st (lor v a.y) fun ny1=>st (lor e a.w.sp) fun nc1 => st (lor nc1 suff) fun j => rec true (st (lor j c) fun h => rec true (ih c0 (a :: z) nx1 ny1 nc1 x m r c) (b3 m r h)) (b3 nx1 ny1 j)) true (g5 a z))) (rec (st (lor e suff) fun j => rec true (st (lor j c) fun h => rec true (ih (a :: c0) z q v e x m r c) (b3 m r h)) (b3 q v j)) true (g5 a c0))) p) a0
def w8 (h:ℕ) (j:J XS):O:= rec (p5 j j fun js c => st (r5 c) fun e => Q3 e js fun jobsWithSuff _ => A8 h c e jobsWithSuff [] [] 0 0 0 [] 0 0 0) true (cf j)
def C2 (c m:ℕ) (e n:ℕ) (q:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (F:ℕ->ℕ->ℕ->ℕ->J ℕ->O):O:= rec (rec (rec (F 0 1 1 cur ws) (dv cur ws fun kill j h => rec (F 0 1 1 j h) (rec false (ret j h) (w8 c q)) kill) (beq (add n 2) e)) (dv cur ws fun kill j h => rec (r4 (fun r s=>F (rec 0 1 (beq r 0)) r s j h) (ret j h) q []) (rec false (ret j h) (B1 c m [] q)) kill) (beq (add n 1) e)) (rec (dv cur ws fun kill j h => rec (F 0 1 1 j h) (rec false (ret j h) (A9 c 0 m q)) kill) (ret cur ws) (bj q [])) (beq n e)
def t4 (c uf:ℕ) (v:J WS):O:= List.rec (motive:=fun _=>O) false (fun w _ e => rec e (rec e true (beq (land uf w.f) uf)) (beq (land c w.tc) c)) v
def B9 (h uf q m j:ℕ) (P:J K2) (k:ℕ->ℕ->O):ℕ->ℕ->O:= List.rec (motive:=fun _=>ℕ->ℕ->O) k (fun e _ c gc fm => K2.rec (motive:=fun _=>O) (fun ptm pfm w => rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m pfm) 0)) (c gc (add fm w)) (beq (land q pfm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def E4 (h uf q m j:ℕ) (P:J K2) (k:ℕ->ℕ->O):ℕ->ℕ->O:= List.rec (motive:=fun _=>ℕ->ℕ->O) k (fun e _ c gc fm => K2.rec (motive:=fun _=>O) (fun ptm pfm w => rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m ptm) 0)) (c gc (add fm w)) (beq (land q ptm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def dn (ls a b s:ℕ):O:= rec (rec (rec (ble (Nat.succ ls) s) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def S7 (x:ℕ) (v:J WS):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h []) (fun w _ c h=>rec (c (fun r=>h (w :: r))) (c h) (beq w.tt x)) v
def em (x y:ℕ) (v:J WS):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h []) (fun w _ c h=>rec (rec (c (fun r=>h (w :: r))) (c h) (beq w.tt y)) (c h) (beq w.tt x)) v
def ep (o:WS) (v:J WS) (onDup:O):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h [o]) (fun w t c h=>rec (c (fun r=>h (w :: r))) (rec (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)) v
def L1 (tt j uf:ℕ) (a c:WS) (e:O) (gc:ℕ) (v:J WS) (onDup:O) (h:J WS->O):O:= st (rec (land a.t c.t) (lor a.t c.t) e) fun ut => st (mul ut uf) fun sp=>ep ⟨tt,j,uf,ut,sp,gc,0⟩ v onDup h
def x9 (e h:ℕ) (prom j:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (go:ℕ->J ℕ->O):O:= dv cur ws fun kill q m => rec (go q m) (st (r5 prom) fun c=>rec false (ret q m) (A9 e c h j)) kill
def x7 (c e:ℕ) (prom h:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (go:ℕ->J ℕ->O):O:= dv cur ws fun kill m j => rec (go m j) (rec false (ret m j) (B1 c e prom h)) kill
def R3 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n z x y a c':ℕ) (s:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub (Nat.sub z x) y) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun q=>f zn q cur ws k)) (E8 a c' s [] [] fun pr1 pr2 => x7 h j pr1 pr2 cur ws k fun r m=>mk (k r m) (fun q=>f zn q r m k)) (beq (add n 2) e)) (rec (k cur ws) (E8 a c' s [] [] fun pr1 pr2 => x9 h j pr1 pr2 cur ws k fun r m=>mk (k r m) (fun q=>f zn q r m k)) (n5 a c' s [])) (beq (Nat.succ n) e)) (beq (land zn g) g)) (ble (Nat.succ n) e)
def M8 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n x w z y a c':ℕ) (oa:O) (t:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub z y) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun r=>S7 a r (fun q=>f zn q cur ws k))) (v8 c' t [] [] fun pr1 pr2 => x7 h j pr1 pr2 cur ws k fun s m=>mk (k s m) (fun r=>S7 a r (fun q=>f zn q s m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (v8 c' t [] [] fun pr1 pr2 => x9 h j pr1 pr2 cur ws k fun s m=>mk (k s m) (fun r=>S7 a r (fun q=>f zn q s m k))) (g8 x w c')) (beq n e)) (beq (land zn g) g)) oa
def M9 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n v1 w z x a c':ℕ) (oc:O) (t:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub z x) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun r=>S7 c' r (fun q=>f zn q cur ws k))) (v8 a t [] [] fun pr1 pr2 => x7 h j pr1 pr2 cur ws k fun s m=>mk (k s m) (fun r=>S7 c' r (fun q=>f zn q s m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (v8 a t [] [] fun pr1 pr2 => x9 h j pr1 pr2 cur ws k fun s m=>mk (k s m) (fun r=>S7 c' r (fun q=>f zn q s m k))) (g8 v1 w a)) (beq n e)) (beq (land zn g) g)) oc
def m8 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n r q z x y a c':ℕ) (t s:O) (m:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (M9 f h j g e n r q z x a c' s m mk (M8 f h j g e n r q z y a c' t m mk (R3 f h j g e n z x y a c' m mk k)) cur ws) (ble n e)
def M7 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (z a c':ℕ) (j h:O) (mk:O->(J WS->O)->O) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (nxt cur ws) (rec (nxt cur ws) (mk (nxt cur ws) (fun r=>em a c' r (fun e=>f z e cur ws nxt))) h) j
def S9 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n t s z x y a c':ℕ) (q m:O) (r:J XS) (mk:O->(J WS->O)->O) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= M7 f z a c' q m mk (m8 f h j g e n t s z x y a c' q m r mk k) cur ws
def N8 (r s:ℕ) (P:J K2) (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n v1 v2 z:ℕ) (v:J WS) (x:J XS)
  (a c:WS) (oa oc h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:=
 st tt fun tt =>
  rec
   (rec
    (st (rec (lor a.f c.f) (land a.f c.f) h) fun uf =>
     rec
      (st (rec (land a.tc c.tc) (lor a.tc c.tc) h) fun j =>
       rec
        (rec
         (st (lor a.c c.c) fun t =>
          let cont:=fun gc fm0 =>
           st gc fun gc =>
           st (Nat.sub (Nat.sub (add z (add a.c c.c)) fm0) gc) fun w =>
             rec (k cur ws)
              (S9 f r s g e n v1 v2 w a.c c.c a.tt c.tt oa oc x (L1 tt j uf a c h gc v) cur ws k)
              (beq (land w g) g)
          rec
           (st (land a.f c.f) fun q =>
            B9 j uf (xor c.f q) (xor a.f q) t P cont 0 0)
           (st (land a.tc c.tc) fun m =>
            E4 j uf (xor c.tc m) (xor a.tc m) t P cont 0 0)
           h)
         (k cur ws) (t4 j uf v))
        (k cur ws) (beq j 0))
      (k cur ws) (beq uf 0))
    (k cur ws) (beq tt c.tt))
   (k cur ws) (beq tt a.tt)
def Y4 (j m:ℕ) (P:J K2) (ls:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n s r z:ℕ) (v:J WS) (q:J XS) (a c:WS) (w t h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= st tt fun tt => rec (k cur ws) (N8 j m P (f tt) g e n s r z v q a c w t h tt cur ws k) (dn ls a.tt c.tt tt)
def Y3 (j m:ℕ) (P:J K2) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n s r z:ℕ) (v:J WS) (q:J XS) (a c:WS) (w t h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= st tt fun tt=>N8 j m P (f tt) g e n s r z v q a c w t h tt cur ws k
abbrev C1:=WS->WS->O->O->O->ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O
abbrev y9:=ℕ->C1
def B5 (h:C1) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= rec (k j e) (rec (k j e) (h a c true true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (beq (land ya c.f) ya)
def w6 (h:C1) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (nxt cur ws) (rec (nxt cur ws) (h a c true true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (beq (land xa c.tc) xa)
def P9 (h:C1) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => w6 h a c xa xc (B5 h a c ya yc k) cur ws) cx) ax
def B4 (h:C1) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= rec (rec (k j e) (h a c false true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (h a c true (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k) (beq (land ya c.f) ya)
def w5 (h:C1) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (rec (nxt cur ws) (h a c false true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (h a c true (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (beq (land xa c.tc) xa)
def P8 (h:C1) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => w5 h a c xa xc (B4 h a c ya yc k) cur ws) cx) ax
def X7 (h:C1) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= h a c (beq (land ya c.f) ya) (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k
def P7 (h:C1) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => h a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws (X7 h a c ya yc k)) cx) ax
def D9 (lb H:ℕ) (h:y9) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (s8 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (B5 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def L6 (lb H:ℕ) (h:y9) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (s8 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (w6 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def E0 (lb H:ℕ) (h:y9) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => L6 lb H h a c xa xc (D9 lb H h a c ya yc k) cur ws) cx) ax
def D7 (lb H:ℕ) (h:y9) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (s8 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (B4 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def L5 (lb H:ℕ) (h:y9) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (s8 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (w5 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def D8 (lb H:ℕ) (h:y9) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => L5 lb H h a c xa xc (D7 lb H h a c ya yc k) cur ws) cx) ax
def D5 (lb H:ℕ) (h:y9) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (s8 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (X7 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def L4 (lb H:ℕ) (h:y9) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (s8 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (h (Nat.succ gk) a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (hb H gk)) (ble lb gk)
def D6 (lb H:ℕ) (h:y9) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => L4 lb H h a c xa xc (D5 lb H h a c ya yc k) cur ws) cx) ax
def be (p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (e:J XS) (k:ℕ->J ℕ->O):ℕ->J ℕ->O:= List.rec (motive:=fun _=>ℕ->J ℕ->O) k (fun c _ jh cur ws=>p c cur ws jh) e
def an (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (c:J XS) (k:ℕ->J ℕ->O):ℕ->J ℕ->O:= List.rec (motive:=fun _=>ℕ->J ℕ->O) k (fun a r e cur ws=>be (h a) r e cur ws) c
def ja (e:J XS):J XS:= List.rec (motive:=fun _=>J XS) [] (fun a _ c=>rec (a :: c) c (beq a.w.r 0)) e
def H3 (e:J XS):(J XS->J XS->O)->O:= List.rec (motive:=fun _=>(J XS->J XS->O)->O) (fun k=>k [] []) (fun a _ c k => rec (c fun r s=>k r (a :: s)) (c fun r s=>k (a :: r) s) (beq a.w.r 0)) e
def F0 (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (e:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= H3 e fun r s => an h r (fun q j=>be (fun a c w m=>be (h a) s m c w) r k q j) cur ws
def Q7 (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (c:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= an h (ja c) k cur ws
def D3 (h:C1) (e n:ℕ) (c:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (F0 (P9 h) c k cur ws) (rec (F0 (P8 h) c k cur ws) (F0 (P7 h) c k cur ws) (ble (Nat.succ n) e)) (ble n e)
def A2 (c h:ℕ) (P:J K2) (ls0:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n q m z:ℕ) (v:J WS) (j:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (D3 (Y4 c h P ls0 f g e n q m z v j) e n j k cur ws) (D3 (Y3 c h P f g e n q m z v j) e n j k cur ws) (beq ls0 0)
def x3 (c j:ℕ) (P:J K2) (lb H:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)
  (g e n r q z:ℕ) (v:J WS) (m:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:=
 let h:=fun nl=>N8 c j P (f nl) g e n r q z v m
 rec (Q7 (E0 lb H h) m k cur ws)
  (rec (Q7 (D8 lb H h) m k cur ws) (Q7 (D6 lb H h) m k cur ws) (ble (Nat.succ n) e))
  (ble n e)
def G2 (v:J WS):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ c=>Nat.succ c) v
def J5 (j c h:ℕ) (P:J K2) (g:ℕ) (m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:= Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun _ _ _ _ _ _ _=>false) (fun _ x k ls0 z v cur ws ret => st (G2 v) fun n => rec (p4 j v cur ws ret fun q => C2 c h (Nat.succ k) n q cur ws ret fun y t s c1 r => st (Nat.sub k 1) fun w => st (Nat.sub k y) fun e => A2 c h P ls0 (x w) g e n t s z v q ret c1 r) false (ble n 1)) m
def L9 (j c h:ℕ) (P:J K2) (g K:ℕ) (m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:= Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun _ _ _ _ _ _ _=>false) (fun _ x k lb z v cur ws ret => st (G2 v) fun n => rec (p4 j v cur ws ret fun q => C2 c h (Nat.succ k) n q cur ws ret fun y s r c1 w => st (Nat.sub k 1) fun t => st (Nat.sub k y) fun e => x3 c h P lb FF (x t) g e n s r z v q (A2 c h P 0 (J5 j c h P g K t) g e n s r z v q ret) c1 w) false (ble n 1)) m
def P4 (j c h:ℕ) (P:J K2) (g K H2 ph2 k lb z:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= st (G2 v) fun n => rec (p4 j v cur ws ret fun m => C2 c h (Nat.succ k) n m cur ws ret fun y r q w t => st (Nat.sub k 1) fun s => st (Nat.sub k y) fun e => x3 c h P lb H2 (L9 j c h P g K K s) g e n r q z v m (rec ret (A2 c h P 0 (J5 j c h P g K s) g e n r q z v m ret) (beq ph2 1)) w t) false (ble n 1)
def T9 (j c h:ℕ) (P:J K2) (g K H1 H2 ph2 z:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= st (G2 v) fun n => rec (p4 j v cur ws ret fun m => C2 c h (Nat.succ K) n m cur ws ret fun y s r w q => st (Nat.sub K 1) fun t => st (Nat.sub K y) fun e => x3 c h P 0 H1 (P4 j c h P g K H2 ph2 t) g e n s r z v m ret w q) false (ble n 1)
def pL (L:J ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ c=>add (shiftLeft c 4) d) L
def y4 (b:O):ℕ:=rec 0 1 b
def n4 (P:J ℕ) (m s k:ℕ):ℕ:=match P with
 | [] => 0
 | w :: ws => bif beq (land w m) s then k else n4 ws m s (k+1)
def v6 (m s:ℕ):ℕ:=n4 rankP m s 1
def a3 (m:ℕ):J ℕ:= (range NCELLS).foldr (fun i c=>if Nat.testBit m i then (1<<<i) :: c else c) []
def a4 (bits:J ℕ) (m:ℕ):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun b _ c=>add (shiftLeft c 1) (rec 0 1 (Bool.not (beq (land m b) 0)))) bits
def a6 (tc:ℕ) (bits:J ℕ):ℕ:= List.rec (motive:=fun _=>ℕ->ℕ) (fun _=>0) (fun _ _ e c=>add (shiftLeft (e (shiftRight c 1)) GS) (land c 1)) bits tc
def a7 (c e:J ℕ) (P:J ℕ) (w:ℕ):J K2:= List.rec (motive:=fun _=>ℕ->J K2) (fun _=>[]) (fun p _ h w=>⟨a4 c p,a4 e p,w⟩ :: h (shiftLeft w 4)) P w
def p9 (tc f:ℕ) (P:J K2):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c => rec (rec c (add c e.w) (beq (land f e.pfm) 0)) (add c e.w) (beq (land tc e.ptm) 0)) P
def dx (e h:J ℕ) (P:J K2) (mz fm tt:ℕ):WS:=
 let tc:=a4 e tt
 let f:=a4 h (xor fm (land tt fm))
 let t:=a6 tc e
 let sp:=mul t f
 let c:=p9 tc f P
 ⟨tt,tc,f,t,sp,c,v6 mz tt⟩
def J8 (o:WS) (v:J WS):J WS:= List.rec (motive:=fun _=>J WS) [o] (fun w t c=>rec (w :: c) (rec (o :: w :: t) (w :: t) (beq o.tt w.tt)) (ble w.tt o.tt)) v
def Z4 (c e:J ℕ) (P:J K2) (mz tm fm:ℕ) (L:J ℕ):J WS:=
 List.rec (motive:=fun _=>J WS) []
  (fun w _ h =>
   let s:=land w mz
   rec
    (rec (J8 (dx c e P mz fm s) h) h (beq (land s fm) fm))
    h (beq (land s tm) 0)) L
def du (v:J WS) (k:J WS->O):O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun k=>k []) (fun w _ e k=>st w.tt fun tt=>st w.tc fun tc=>st w.f fun f=>st w.t fun t=>st w.sp fun sp=>st w.c fun c=>st w.r fun r=>e fun rs=>k (⟨tt,tc,f,t,sp,c,r⟩ :: rs)) v k
def gt (P:J K2) (k:J K2->O):O:= List.rec (motive:=fun _=>(J K2->O)->O) (fun k=>k []) (fun e _ h k=>st e.ptm fun a=>st e.pfm fun b=>st e.w fun c=>h fun rs=>k (⟨a,b,c⟩ :: rs)) P k
def y7 (e:XS) (g K n z:ℕ) (m:ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (doSkip:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (doSkip cur ws) (st (Nat.sub z e.w.c) fun z' => rec (doSkip cur ws) (m (Nat.succ n) z' (fun j r=>h j (e.w :: r)) cur ws doSkip) (beq (land z' g) g)) (ble (Nat.succ n) (Nat.succ K))
def j7 (g K:ℕ) (m:J XS) (n z:ℕ) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= List.rec (motive:=fun _=>ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun n z h cur ws ret=>rec (ret cur ws) (h z [] cur ws ret) (ble 2 n)) (fun e _ j n z h cur ws ret => y7 e g K n z j h (fun c w=>rec (ret c w) (j n z h c w ret) (beq e.x 0)) cur ws) m n z h cur ws ret
def F6 (L:J ℕ) (mz tm:ℕ):O:= List.rec (motive:=fun _=>O) false (fun w _ c=>rec c true (beq (land w mz) tm)) L
def chkK (Q:J (ℕ×ℕ)) (mz K H1 H2 ph2:ℕ) (orc:J ℕ) (ret:ℕ->J ℕ->O):O:=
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
     let g:=pL (Q.map fun _=>8)
     let B:=pL (Q.map fun e=>8+(K-e.2))
     let v:=Z4 c j P mz tm fm rawP
     du v fun v=>gt P fun P=>st h fun h=>st g fun g=>st B fun B =>
      p4 h v 1 orc ret fun s =>
       j7 g K s 0 B (fun z r=>T9 h h 2 P g K H1 H2 ph2 z r) 1 orc ret)
    false (F6 rawP mz tm))
   false (beq tm mz))
  false (beq tm 0)
def chk (Q:J (ℕ×ℕ)) (mz K H1 H2 ph2:ℕ) (orc:J ℕ):O:= chkK Q mz K H1 H2 ph2 (unpackOrc orc) (fun _ _=>true)
end FastEval
abbrev fM (tm fm:ℕ):ℕ:=a6 (a4 (a3 tm) tm) (a3 tm)*a4 (a3 fm) fm
def n7:J ℕ:=
 ((range MAXR).flatMap fun i => (range MAXR).flatMap fun j => if i<j then [k5 (i+1) (j+1) false,k5 (i+1) (j+1) true] else [])
def symKey (π:ℕ->ℕ) (k:ℕ):ℕ:=k5 (π (k/32)) (π ((k %32)/2)) (beq (k %2) 1)
def ag (e:ℕ) (M:J Shard):ℕ:=
 List.rec (motive:=fun _=>ℕ) 0
  (fun p _ c=>@rec (fun _=>ℕ) c (lor p.h2 c) (hb p.h1 e)) M
def mFullSym (π:ℕ->ℕ) (M:J Shard):O:=
 n7.all fun c =>
  Nat.blt (symKey π c) c ||
  M.any (fun p=>hb p.h1 c&&beq p.h2 FF&&beq p.ph2 1) ||
  (M.any (fun p=>hb p.h1 c&&beq p.ph2 1) && st (ag c M) fun h => n7.all fun e => ble e c || (beq (symKey π c) c&&Nat.blt (symKey π e) e) || hb h e)
def mFull (M:J Shard):O:=mFullSym id M
theorem mFullFF:mFull [⟨FF,FF,1,[]⟩]=true:=by decide +kernel
def qo0:J ℕ:=[0xfffff5b7797cabfff9fffcfffffffbf9d7ffcaafffbfdbbfe75ff6dffd7f3fb5e7e7ed79be5fcb97f5fff51fdff7d7ffdff5fef797ffff9f2b91febe7f97e5fcbcbaf51fdffcb647fbe5fcbff2ff9557fffffdf37dbbf97e5fcbe5dbffff9fdf2f67fedffcaefcb67febffcafff33fed797fff95eed78fffe57b,0x7fffffeffbffbffffefffffffff9ff9e7fabe5ffff95dfabe3ffff2bbfffffffeffffff2bbffffff7ffff95dfffffff7fffd7ffffe5bbfffff2bbffffffe7cbfaf55f9e5f357dff7fe5febd975cb5f97fffff9ff]
theorem qchk0:chk [] 494262109 11 FF FF 1 qo0=true:=by decide +kernel
def qo1:J ℕ:=[0xfffe7cbb57dfe5c8bf2f6f972f965ff2ff377ffeddfe5c8bcff3ff73f2fe65966eef3e5dbf5eff2e45fe5ffcf2e535df972f2d5fe5f2e537e5e5f97f97f2fcb597fff2b7e597cb97f2fe6f597dbbff99f7b65f777fdf77efbf]
theorem qchk1:chk [] 7989150 9 FF FF 1 qo1=true:=by decide +kernel
def qo2:J ℕ:=[0x3]
theorem qchk2:chk [] 528347167 9 FF FF 1 qo2=true:=by decide +kernel
def qo3:J ℕ:=[0x3]
theorem qchk3:chk [] 528222175 9 FF FF 1 qo3=true:=by decide +kernel
def qo4:J ℕ:=[0x3]
theorem qchk4:chk [] 494260253 9 FF FF 1 qo4=true:=by decide +kernel
def qo5:J ℕ:=[0x3]
theorem qchk5:chk [] 494143325 9 FF FF 1 qo5=true:=by decide +kernel
def qo6:J ℕ:=[0x1ffff7beef8f05b8dfdfe]
theorem qchk6:chk [] 520222687 9 FF FF 1 qo6=true:=by decide +kernel
def qo7:J ℕ:=[0x1ffff7beef8f05b8dfdfe]
theorem qchk7:chk [] 486659933 9 FF FF 1 qo7=true:=by decide +kernel
def qo8:J ℕ:=[0xfffe7cbb57dfe5c8bf2f6f972f965ff2ff377ffeddfe5c8bcff3ff73f2fe65966eef3e5dbf5eff2e45fe5ffcf2e535df972f2d5fe5f2e537e5e5f97f97f2fcb597fff2b7e597cb97f2fe6f597dbbff99f7b65f777fdf77efbf]
theorem qchk8:chk [] 8255455 9 FF FF 1 qo8=true:=by decide +kernel
def qo9:J ℕ:=[0xfffe7cbb57dfe5c8bf2f6f972f965ff2ff377ffeddfe5c8bcff3ff73f2fe65966eef3e5dbf5eff2e45fe5ffcf2e535df972f2d5fe5f2e537e5e5f97f97f2fcb597fff2b7e597cb97f2fe6f597dbbff99f7b65f777fdf77efbf]
theorem qchk9:chk [] 7989150 9 FF FF 1 qo9=true:=by decide +kernel
def qo10:J ℕ:=[0xfffe7cbb57dfe5c8bf2f6f972f965ff2ff377ffeddfe5c8bcff3ff73f2fe65966eef3e5dbf5eff2e45fe5ffcf2e535df972f2d5fe5f2e537e5e5f97f97f2fcb597fff2b7e597cb97f2fe6f597dbbff99f7b65f777fdf77efbf]
theorem qchk10:chk [] 7722845 9 FF FF 1 qo10=true:=by decide +kernel
def qLeaf:J (ℕ×ℕ):=[(494262109,12),(511305630,11),(528347167,10),(528222175,10),(494260253,10),(494143325,10),(520222687,10),(486659933,10),(8255455,10),(7989150,10),(7722845,10)]
def symSig : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 12 | 7 => 13 | 8 => 15 | 9 => 14 | 10 => 16 | 11 => 17 | 12 => 6 | 13 => 7 | 14 => 9 | 15 => 8 | 16 => 10 | 17 => 11 | 18 => 18 | 19 => 19 | 20 => 21 | 21 => 20 | 22 => 22 | 23 => 23 | 24 => 24 | 25 => 25 | 26 => 27 | 27 => 26 | 28 => 28 | 29 => 29 | 30 => 30 | 31 => 31 | 32 => 33 | 33 => 32 | 34 => 34 | 35 => 35 | n => n
def symPi : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 10 | 10 => 9 | 11 => 11 | 12 => 12 | n => n
def sh0:Shard:=⟨0x4fff3000000000,FF,1,[0xfb54bfad3ebfffce6ebaaf556a95bee5bd7e7dde7e8affe7af99f897cef73ffffbfffdf1e73cdfddf34b94fffdab2feb4faffff3375eabaab54adf65edbf3bef3d73feffedd1ff5cffff9e77b659dff9f2b5daff7ffbfdfbbdff7fefdfe3d57e7feb7fcffe775c29fff3ab5c3d7d5df1ff3d5ab2fd79abf9eb51,0xcf4f75b9ebf3cf5ffceede9fffff39ffdfdffe7bffffe73daf8ffedebe6fffff9dfafaff9fffe37fcfdcbaf4f7d6e50affbca9097ffdffff7fc7ffbfe3f5debeba5f5b47d7d7d6d2fae8f5f5fe7a2f53f9e8bd472e5fadfb32afffe99d2fdbf66953f47ebf35fccfc4be77dcf9cf2febbe65d57ffbe3ffff73ff,0xdebde1d2bef8fffe4bff25f7fffffffe1145efd7f3fcbdf9ee7770e97df93fff92ffc97dff874aef1fffc97f92f7dd7efef3e7f97ddb77f3ddcf47f5cddebfffbe6bcddfdfdddbdbf9ef7c7e7bb7a7e7feff7fffe7b5f2ffedebe6fffff9ffe7befffe5efd7d7ff9fcfffb97df577fcfdcbafa3eebfcfe6fe7bb,0xfe7972feffa97dfdfbff97ffcfe723b73ff9e79975f52ff9c8efcf3f3f955bfffe5adffcf3ce6ebfcff9767ff5fe75ff959ffd7f3ade7bcf73eedf7cbfffbd4ff977ddbf7c7ffef53fe5dffffea9f55fffffffffffffe28fcf9fb8bf93ff92ff5fe2be5ffc97fbf8451bdfd7f3fcbde7bcffd1c5df27fff25fe4,0xd52fecfb54bde8f52f9778fffdaa5fecfb54bdfe7ffefff5edefeef7deb9ffff3ffd7debcb7f5deb47fdfff3dde7b5f9e7fffcf2ffb7bf5e7dbf2cbff2ffe7fbd73ffcffffbf7f9deb4f7af2e7fefbf2dffff3cbff9fe7e7ce5cbfcfe7ffefb9feebfe7ebdd3ffd9feeb4bf3cf3effd3feaab4feff8ffaaaa3fc,0xfe3ff5ff3da21f268f5bbf95e5f9fe6fe3fcaa756a94952ff2874438935febfffffef928d10f6dfe5554d4c486562610a1449e26a2543fffa974474435b777cfbf671b5f2fff9fb9f767f98f7f9d79bf9f3fc9ff2a9d5aa52517ffffdd1088d5b77cf7f678b5f37fcfdcfbdb514d51ffa6f379e8f25f3be4fffd,0xf0f397e77c9ff92fffc97ede1e7655f7e3ff25ffff25ff25fdffffee75ffff85ffff1f0b2ea3ffbbf3be770f3e2befe4ffc97fffc97fc97f7f0f397e5df1ff92fff92fdfffffffffffdffe4bff7ffef4fdffff25ffa97effffffffff7a77fff92ffa97f7f7fffffffd7ffffc97f92f7fffe4bff92f7f31f9f2af,0x3fcf9fdffef5557bfbef7f3bfffeffffca95f7a55fff952a5566bfff2b2baf5fffbbfbfd30ff7fd24035f486f3f3effbfe8bdff7dffaa3fa2fd55426ffaa37d7bce7ffe17fffffee75ffff85fffc7ffffff7ff92ffbfce75bf9bfca1d10e24d7f9d165d47ff77e77cf]⟩
def sh1:Shard:=⟨0x80000000000000,0x7ffc003fffff000000000,1,[0xa1ea1e4b5aaa54ed541a07b9e98fde7f67f2812a0ff3a9190ad54dfca7e5290a0809b520f9d6460cbaf4ef92cbffffc081c9115102b51290ea974304608dff9fca8aff03af95559f1fcf97ccbcbfff8e8a88d2a313fce51dfcf9fcfcbaafe651796be7fcbe56ffff7fe56eff3e795ebfcccb7f1badf3e5fdfcfa,0x81e80205562840e6445182300e8a88e9511288155128231505c1e4fcfcbcb95d54141f07fca07cc111d57caa1963d5e7914fd50ff5da80a40885d40fc5b7e505d1e11a94466aa0352a8e82a1fe53f22f395698df4ab55549f9af0d4a50682054155122605cea8f5f2acb2b02a0df2eab50419458150507ca06a5,0x80fe903f3f040174f545a36834a825fe7aaa81f96b13ffff1ff3df97e54aa9fe3f2a05dfc81546baad1d6235040ea4aa0f73c50ff2b4ea957a7e5f2e40b020e4d790b1a0140f1746234a2244255544aa804006812801a4a054543c0c9d02a154fcbe40702ab541bea97f2a0980b406802055175d53da7e41005a,0xe7fb9efcffb71ffffedffe1fcff9f5fbbcff369ff8fcfdf9fcbcffcdbf0f9fcbfffcffe7fcbb5ffff336f355e6b6ba96aea1cca2a95a79dcdfaa557f97bfb9927bfb9a49bf572aaeaabb56b2f556d5acbf6ab56dab52d3f3f9f4fa4d592818106f245448800a0443550816313f75fa877fffff9fc47d500683c2,0x3cf972fe56779faff7f55b50f3e5cbf5fff9546fdc0b9cc7d57972fd3c29f9f3fd7fcffee7fcffdc79fffaefe7fef4fe7fbc7d7fdfe7cff9f3e68539fda7b9aeb959dff3fbfeef576f]⟩
def sh2:Shard:=⟨0x80000000000000,0x1fff0003f800000000000000000000,0,[0x903e567922490206a0ffce7cc92a5fabe550350651f063355053cd90c07ca87f3f2f2ae550c0fffcca0a491fff33414493cf35555557ccfae249848d74a7d7af941b4a2a9d3f9755ed050407f302a0fe5515ba0f9447207cbf9ccabff2e57f9575fdff5d7ca3dfe574ff3b55ccff2babff9af59ff3aab9bfcae8,0xcdffcefcf97cab55f2afffe72493e5be7f124b754cacd5aa99ffe5524eea7fe7bf2fca9546a1fe903f1d5540fe36894102a0a0aa891902e7547af2acb2d02a0de5d56a08348b028341f281fe7e795ebf3517f3e7f9f2eabf01cab57a828f044d8bdf9efe7e7f2bcbe455f7f3aaf8aaf2a3f9fcb754ff3f2aafa1,0xff95d7dfcef28a76b2af8faa43dfb3fcf9723d52a8f9553e5ffcffbfff37fff30725f3ff3fe57f7979053f9f37979bf9f97cbe12069102a0f207cacf22a4ffcf3e72aa497f2ae5d400728f8329aa8a1f2e43e54180fe7e55e5caa958aa6a473f9f9f5f514df2e9f9ee7a63f3efcde7bdffcbf3555537fffcfeff,0xfaa49355e5cae07f9f95aba9e7e7297fffefe2b7e505d1f08d4a226aa03c791f2b13af857fbc5577f9e54f9fcb23efcaaf153f96ea9ff3f2aafe7cb28ddf9fcb95a81ee78d0fcf9efe7cedcaef3f9dfb992a5fff957d51415150fe5fe50ef94af2c3d2d7e6bc755528fe5efff3f9ca3adee0fe533ebfc1fcecb0,0xa52aa83d547f2fe69221410136a41f3d60c1975a07b9e9c7ef3f64fc82541ff3a83215e9df3965fffb0eae555fe23af2aab3e3f9f2fce5cbf9ca2f2d7cff97cabf3e46fc6f5be7cbfbf3ebf9fcfe573f295aa02988883fb5008d231c40fdfcfbffbfb3faa43dfb3f3df9efe7f2be5f2a2fbf3b5767dfcfe557a9,0xb36f4a9cf3e79e66ffcbcb5cb27ff3efdbffbfefe3ffdffef8ff5fff2feacefacf9fd68b4ff3f3d3e92bf75dc7d681080fc5c7aa3f36b135d5a8eb7ca88bdf902a046a0c0d49d507b9e287e569d52af4fcbe5c8523a8360c9f9f2f9b2baa83bf2853f561fea83e0e7e41e7044755f2a8658ebd43a8a8794d7d55,0xfce7cbf2bf3efd5f27fe7e7367edebe7ffbfffc79ffe7fffccf54dc154f96e5f2f9ff9f3e50a79fda7b9aeb953f7fe7d7de7effef3b3ffee7cafffeabbffffcfce5665cfdf9fe7f9ce72e2bb3793cff377f3cf1d72aa8fe399552ba81555332fdfdf9ff5f7fd47965ebfb6be4aa6671fe7f3f9fcb965feff37f5,0xd7bf3fedcedf9fef1ffff1fbff87f3ef3fcda7d9e7fe6dfc3e7f2ff9ff3feaecffff99b79aaf5ffff7fff7bf7f7ff867ffdcfcbe5ffbfebfe7faaf2fbcf9ee534cdbcbf5ffbfcff7cfbffef4f3d5effe3fef3fe7fdcffefffbfff7fbffdffeff7f8f2fffff3e59e5cf7f3fe7f9cf39715d9dd4f37f9dfcffe7f3,0xff9febdfad6d47dfc9e9fdebfef73fcaaf9e552739b274fde9fe55ff2afe72aafffbf9dfef3fde4bebf7f7cbfffcff97cb91f5ceb5567fe7e7cf2aff9546ffcbe7b91ed5547fcd5527fe7f3f2aaffa7853cfffafe7fbcefe7ff7a3dff3f7fdde]⟩
def sh3:Shard:=⟨0x80000000000000,0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003e00000000000000000000000000000,0,[0xd543f9f73d317dcfa751f9f903beffff3bbdfcf7f292fd7f7cfcf6f95fcdbf3f72f7e64b17fff65f82bf3f3aadb755cb5d6a6aebc2b3e7f5ffff39d7bba75b929f953a973cb24de9fcbfbe6faef9d7cdbfddfff72f3df9a4b17f057f3e7aad5aeb52dad73575e153e7f5ffff9ceb7da7f952bb929d4b9cb24f69,0xbec13e59dda63fc4fe72a55351543cf5657c7f3f3ebe4595537fffcfeffe7ff9b7e6fca9f9ee7d31f3efcde7bdfff2f9aaf97cab53f2afffe72493e5bcffe2496ea9959aad539ffcaaa49ea7f01e55aea0a8f0456c5f9d040a83d50a03f95547a82f2a47207cbf9e78abfab95fcfb9e285edd7c4caaaad4a4ff2,0x82f655eedff83fcd2a83fe52799bade57d343ebcf94f3375f957d343ebf3ef3c50deee7c7255654545472fcfb9eac6fb9e9d4aab5499fe55507f3f3f96e4f950d223109f7f9f7f3ea924d579795c1fcaaf51fcfd7cb5753f3ca5e329f2b13f3e5ca35fe7f2e56a07b9e287f3e7bf9bcdce9ffbffe5cefdcc952d,0xbcb97f9fcb9e7ebdef259e7eeedc99f735fccf97cbf9e7e5fa5bcfcfeef5f93ffc7ecf9df393f5fffe66f96e79cffff337a9cbe9ebffe5779f9bbab99fb3d7ccfcb97f3cfe5e9ffe5b9f9fdf75e47ecf9df393ebfffe66f979b9cffff33da9cbe9ebffe5779f9afab9a69fce7cbcaaa7b836f95ff07fcabdd9fb,0xaeff9ebffff33e56f35dffbdeff8fffefeffe7e33ffebf2f79e7b94d33cf9bdfffbc73d57ff9dff3ff3f9cfcbcffe57e7dfab93ffdffff3f39b3f6f5e3e7ff9fffe6754dc4aa796f2f2fdff7f3a7bff9b7a54e79f9e79cbfe5e5ae5e4ffcf7ed5dfffdef78ffbff7bffcffaff3fad2fac4fcb7e7eb4f9fad1fa6,0xeff3f56d5faada97eab6a3fdffbd9fe557cf9aafef3fef25b9fef9f79f7ffdf4fd7caab9fdffdf1faf35571f3bf7f7cbadeb5567fe7e7cf2afff2f97d3ebef53ff2afcba7d7dea7fe57ff24fbffbeff8f7ffefbe3d7f9fff37a7f9ffe6f47efdbf79cf55ff7cacde5f9af3fe7affffe67cabcfcb7cd]⟩
def sh4:Shard:=⟨0x30000000000000003f0000003cc000003cf000003cfc00003cff00003cffc000000000003ffffc00300000000000000,FF,1,[0x93bb4d3cc927f24ceecc911ffbffff7fc7feff1fafffcbbeaf3ebd6cfcfd6d492ff575bbf3ecfdc2acddf9f67dc3563f57d57feafffbff7bff973fdfacffbf72b7e997ff8ff9179f9b3cd7f33e5e7779ff7f679f2bbe65cfff71fffa7bd4ea7bca6ff2cfa96b6ddfb3e7933de7ee7d7fff99bfbffff33dde7eec,0x9d3f3ccaf7cbcd574d55fd80537535695540a7536bbf7d649d0cd3e68228d8742ba0ea7ca53fecfe514307f77f97d75fcd554faabf3cf99ffcbefd8064855ff2b7da5beaf5dbcd53d5a7399ffe7ffff9b2a4fe73e7de79cb4b7f2abaff6eeefe2ae6d5f5f655d47d2a3f2ffbbf7e47fcbd9adf9f7ca7f2a55ebf,0xd4ffe6af2e5cbf9de9fede773ffc9deffefffcdff8d6a997794caaaa6b7ecfc93e9cc55fab47f56f1f801f2e56a31952affd77c9bf7fba1eedf7c979dff9e5f7cf59fe597f97dff915afaaaffda7e7f7ee7fa32f943fcbe7de75d5fc4b2f96feaefcacf1cdb7d997c99806f9710d5d7f66f559ffce7f5cee5ea7,0xfcaefcbfffdffffcbdfe11fff2affe2e5f7e3efbccffffe7f7ff37d57ed3fcbefcfbccacfaabe37f6fcf9ff2b0e673ffe73d7af7f9fe57fdf2e4ffdffebfcfe7cf3fa7cfcfd19e01795873adfb32f933e5da8875fdcf5aa7ff3cfd79ee5ea79a655f3cfbe5e53fe7cfe6faa7f9557fdb774c7b6cbb7fdf673e5e,0xafffce5fffd17fff597fffd4bbeb4fed4f5eadafbc69557d6f4ffbdce65d8f475ca3fddffae8d3dfdf7cefedf32ff67fa3ca17cefcfdcfffef97cbcad5df9eb8f2e1ce4fd4ad7eefb3d4fdffee7ee7fef335bdb9fd6cbd757c4be5ffebff2feaef7cbf5ce9ef3ef3c72f8277daff8ffaefe57e7dde3dffe7be76,0xfffffffffffffffffebfa5fd3f4a28f19d0d0abfbf9cb724762a77bcf9f96f753dde7f3cd7d4fdc7b87b8bf5c7de2fe7cfe45fff73dfbcf9f9bf6a7ff9fffc97ffe4bfff9e5fffa2ffffa97ffeb2fbeb4fda9ebdadd7de34aa776f4fff6e7d63dc5f8bfeb2db8fcfe7f22fffdcfff9fbbcfe7cdfb4fff92ffff2,0x9feeffada8dfd75f9fe77f2fbfb4bfebffd177d69f67f35bd5ad6fb3e4a9eeef7edcf3ffefff7fffdefdf331aabffccf2d5bfe7f73bf5a3dfbe731557fe7f73beb4ffe73cd5651dfd28ffbaabffdaa5ffdaa37f3bf3e8ff26efe4fffed52ffbff45ff9fd4b4bbe8ff26bbf8fffdaa5fdffa2fffcfa96977fffff,0xef9f245ebde7927fa2373957e20fdffa2cfcd17bfdffc17ed63f733739346bfcf77cd94fbc9bebc5e787fbf3c9f2fdafed3f79edfe5cbf97f9ef39fefdf3efca77f2fef7f567eff36ff9e5efee7efffda8f33dfdccffbfdfe53fd97fcffebe9fffffffeffff45fe8befdebfbf23ef5f4d1f9bfffbffffcbddfd5,0xaf89f7f45e7fd10e61fb5a3f6bfb4ba7ee7ffffffdfffd8bfd17d823fffffdffffdc34a3df3df272ff0fe1bbf263fffc97fbfd17feb23afbc38afbc7fffc97ff52f7a5b15d7eefb3ea6317f6efcdff5dfcb6f3cfcfc3c03e55a88cacabff5df26fdfdd47bb7df2573b4f5b6df9dec51ea72fdbd7b6ef9f7e5ffb,0x3bfadfb7efbcdfbdf79fee3ffdfbbf378fbeb267ce095fd4731fb77f57d7f9fe638ffdd9bfef530e1f54837befbbfdcb3fadbffbcf8f31578f2de577ebf943d7f1f24fede917effb9e3f5ec07949f9ffe0fe79fff193ee2a7f9f9bf0afc9f9fbfa2f3d103de7a5]⟩
def shAll:J Shard:=[sh0,sh1,sh2,sh3,sh4]
theorem covAll:mFullSym symPi shAll=true:=by decide +kernel
theorem chk0:chk qLeaf 528349151 12 sh0.h1 sh0.h2 sh0.ph2 sh0.orc=true:=by decide +kernel
theorem chk1:chk qLeaf 528349151 12 sh1.h1 sh1.h2 sh1.ph2 sh1.orc=true:=by decide +kernel
theorem chk2:chk qLeaf 528349151 12 sh2.h1 sh2.h2 sh2.ph2 sh2.orc=true:=by decide +kernel
theorem chk3:chk qLeaf 528349151 12 sh3.h1 sh3.h2 sh3.ph2 sh3.orc=true:=by decide +kernel
theorem chk4:chk qLeaf 528349151 12 sh4.h1 sh4.h2 sh4.ph2 sh4.orc=true:=by decide +kernel
section Soundness
lemma bR (c e t:O):(@rec (fun _=>O) e t c:O)=bif c then t else e:=by cases c<;>rfl
lemma nl (a b:ℕ):land a b=a&&&b:=rfl
lemma no (a b:ℕ):lor a b=a|||b:=rfl
lemma nx (a b:ℕ):xor a b=a^^^b:=rfl
lemma jp (a b:ℕ):add a b=a+b:=rfl
lemma jm (a b:ℕ):shiftLeft a b=a<<<b:=rfl
lemma jt (a b:ℕ):shiftRight a b=a>>>b:=rfl
lemma b8 (n:ℕ) (f:ℕ->O):st n f=f n:=by cases n<;>rfl
lemma z7 {α:Type} (n:ℕ) (f:ℕ->α):dk n f=f n:=by cases n<;>rfl
lemma z5 {x y:ℕ} (h:x≠y):beq x y=false:=Bool.eq_false_iff.2 fun c=>h (qE c)
lemma G4 (ra rb:ℕ) (d:O):s8 ra rb d=k5 ra rb d:=by unfold s8 k5;cases ble ra rb<;>cases d<;>simp[CR]
lemma R2 (v:J WS):G2 v=v.length:=by
 induction v with|nil=>rfl|cons _ _ ih=>exact congrArg Nat.succ ih
lemma ev (v:J WS):∀ k:J WS->O,du v k=k v:=by
 induction v with
 | nil => intro k;rfl
 | cons w t ih => intro k;cases w with|mk tt tc f e sp c r => change st tt (fun tt => st tc (fun tc => st f (fun f => st e (fun e => st sp (fun sp => st c (fun c => st r (fun r => du t (fun rs => k (⟨tt,tc,f,e,sp,c,r⟩ :: rs)))))))))=_;simp only[b8];exact ih (fun rs => k (⟨tt,tc,f,e,sp,c,r⟩ :: rs))
lemma gr (P:J K2):∀ k:J K2->O,gt P k=k P:=by
 induction P with
 | nil => intro k;rfl
 | cons e t ih => intro k;cases e with|mk a b c => change st a (fun a => st b (fun b => st c (fun c => gt t (fun rs => k (⟨a,b,c⟩ :: rs)))))=_;simp only[b8];exact ih (fun rs => k (⟨a,b,c⟩ :: rs))
lemma d5 (x y:J XS):j6 x y=x++y:=by
 induction x with|nil=>rfl|cons e t ih=>exact congrArg (e :: ·) ih
lemma gy (L:J ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil => rfl
 | cons d t ih => have c:pL (d :: t)=pL t*16+d:=(by unfold pL;dsimp only;rw[jp,jm,CR]);rw[c,ih];rfl
lemma aa {α β:Type} {f:α->β} {L:J α} (h:(L.map f).Nodup) :
  ∀ a∈L,∀ b∈L,f a=f b->a=b:=by
 induction L with
 | nil => simp
 | cons x t ih => rw[BM,BU] at h;intro a e b hb c;rcases mC1 e with rfl|ha';{rcases mC1 hb with rfl|hb';{rfl};{exact absurd (c▸mM hb') h.1}};{rcases mC1 hb with rfl|hb';{exact absurd (c.symm▸mM ha') h.1};{exact ih h.2 a ha' b hb' c}}
lemma n0 (i j:ℕ):(1<<<i).testBit j=decide (j=i):=by
  rw[Nat.testBit_shiftLeft];by_cases e:i≤j
  · have h:j≥i:=e;simp only[h,decide_true,AN]
    cases q:j-i with
    | zero => have:j=i:=by omega
              subst this;simp
    | succ m => have c:j≠i:=by omega
                simp[c,Nat.testBit_succ]
  · have c:j≠i:=by omega
    simp[e,c]
lemma z4 (x i:ℕ):beq (land x (1<<<i)) 0=!x.testBit i:=by
 cases h:x.testBit i;{simp only[CW];have e:x&&&(1<<<i)=0:=(by apply tE;intro j;rw[AA,n0,AD];by_cases m:j=i;{subst m;simp[h]};{simp[m]});change beq (x&&&(1<<<i)) 0=true;rw[e];rfl}
 · simp only[CV]
   have c:x&&&(1<<<i)≠0:=by
    intro e
    have:=congrArg (fun n=>n.testBit i) e
    rw[AA,n0,h,AD] at this;simp at this
   exact z5 c
lemma g9 {m i:ℕ} (e:m<2^NCELLS) (h:m.testBit i=true):i<NCELLS:=by by_contra j;have c:=nLT (lTL e (nPL (by omega) (nNG j)));rw[h] at c;exact bN c
lemma d9 {a b m k:ℕ} (hb:b<2^m) :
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
    rw[Nat.pow_add,← Nat.div_div_eq_div_mul, show a*2^m+b=b+2^m*a by ring,Nat.add_mul_div_left _ _ (two_pow_pos m), nDL hb,BB]
   rw[c]
lemma k8 {a b:ℕ} (h:beq (land a b) 0=false) :
  ∃ k,a.testBit k=true/\b.testBit k=true:=by
 by_contra hall;push Not at hall
 have e:a&&&b=0:=by
  apply tE;intro k;rw[AA,AD];cases c:a.testBit k;{simp}
  · have:=hall k c;cases hb:b.testBit k<;>simp_all
 change beq (a&&&b) 0=false at h;rw[e] at h;exact bN h
def g4 (p:ℕ->J ℕ->(ℕ->J ℕ->O)->O):Prop:=∀ cur ws k,p cur ws k=true->∃ c' w',k c' w'=true
lemma g4.ret:g4 (fun cur ws k=>k cur ws):=fun cur ws _ h=>⟨cur,ws,h⟩
lemma g4.false:g4 (fun _ _ _=>false):=fun _ _ _ h=>bN h
lemma W9 {cur:ℕ} {ws:J ℕ} {f:ℕ->J ℕ->O} (h:S6 cur ws f=true) :
   ∃ w ws',f w ws'=true:=by
 unfold S6 at h;cases h1:beq cur 1<;>simp only[h1] at h
 {exact ⟨cur,ws,h⟩}
 · cases ws with
   | nil => exact bN h
   | cons w ws' => exact ⟨w,ws',h⟩
lemma r9 {cur:ℕ} {ws:J ℕ} {k:O->ℕ->J ℕ->O} (h:dv cur ws k=true) :
  ∃ b c' w',k b c' w'=true:=by
 obtain ⟨w,ws',e⟩:=W9 h;simp only[b8] at e;exact ⟨_,_,ws',e⟩
lemma z8 {p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀ x∈e,g4 (p x)):g4 (fun cur ws k=>be p e k cur ws):=by
 induction e with
 | nil => exact g4.ret
 | cons c t ih => intro cur ws k h;obtain ⟨r,m,h1⟩:=j c (by simp) cur ws _ h;exact ih (fun x q=>j x (by simp[q])) r m k h1
lemma D2 {p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS} (m:∀ x∈e,g4 (p x)) {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (h:be p e k cur ws=true) :
  ∀ x∈e,∃ q j k1,p x q j k1=true:=by
 induction e generalizing cur ws with
 | nil => intro x hx;simp at hx
 | cons c t ih => intro x hx;rcases mC1 hx with rfl|hx;{exact ⟨cur,ws,_,h⟩};{obtain ⟨q,j,h1⟩:=m c (by simp) cur ws _ h;exact ih (fun y r=>m y (by simp[r])) h1 x hx}
lemma F1 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀ a∈e,∀ b∈e,g4 (h a b)):g4 (fun cur ws k=>an h e k cur ws):=by
 induction e with
 | nil => exact g4.ret
 | cons a r ih => intro cur ws k v;obtain ⟨w,m,h1⟩:=z8 (fun c t=>j a (by simp) c (by simp[t])) cur ws _ v;exact ih (fun x s y q=>j x (by simp[s]) y (by simp[q])) w m k h1
lemma X6 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {j:J XS} (hh:∀ a∈j,∀ b∈j,g4 (h a b)) {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (z:an h j k cur ws=true) :
  ∀ a∈j,∀ b∈j,a≠b->(∃ s q t,h a b s q t=true)\/(∃ s q t,h b a s q t=true):=by
 induction j generalizing cur ws with
 | nil => intro a w;simp at w
 | cons x r ih => have e:∀ c∈r,g4 (h x c):=fun c hc=>hh x (by simp) c (by simp[hc]);intro a w b hb m;rcases mC1 w with rfl|ha';{rcases mC1 hb with rfl|hb';{exact absurd rfl m};{exact lI (D2 e z b hb')}};{rcases mC1 hb with rfl|hb';{exact lR (D2 e z a ha')};{obtain ⟨s,q,h1⟩:=z8 e cur ws _ z;exact ih (fun u hu v hv=>hh u (by simp[hu]) v (by simp[hv])) h1 a ha' b hb' m}}
def a5 (m:ℕ):J ℕ:=(range NCELLS).foldr (fun i c=>if m.testBit i then i :: c else c) []
lemma b4 (m:ℕ):a3 m=(a5 m).map (fun i=>1<<<i):=by
 unfold a3 a5
 suffices ∀ L:J ℕ,L.foldr (fun i c=>if m.testBit i then (1<<<i) :: c else c) [] =
  (L.foldr (fun i c=>if m.testBit i then i :: c else c) []).map (fun i=>1<<<i) from this _
 intro L;induction L with
 | nil => rfl
 | cons a t ih => simp only[List.foldr_cons];split_ifs<;>simp[ih]
lemma b7 (m:ℕ) (i:ℕ):i∈a5 m ↔ i<NCELLS/\m.testBit i=true:=by
 unfold a5
 suffices ∀ L:J ℕ,i∈L.foldr (fun j c=>if m.testBit j then j :: c else c) [] ↔ i∈L/\m.testBit i=true by
  simpa[CE] using this (range NCELLS)
 intro L;induction L with
 | nil => simp
 | cons a t ih => simp only[List.foldr_cons,BK];split_ifs with e;{simp only[BK,ih];constructor;{rintro (rfl|⟨h1,h2⟩);exact ⟨lI rfl,e⟩;exact ⟨lR h1,h2⟩};{rintro ⟨rfl|h1,h2⟩;exact lI rfl;exact lR ⟨h1,h2⟩}};{rw[ih];constructor;{rintro ⟨h1,h2⟩;exact ⟨lR h1,h2⟩};{rintro ⟨rfl|h1,h2⟩;exact absurd h2 e;exact ⟨h1,h2⟩}}
lemma d3 (c:J ℕ) (m k:ℕ) : (a4 (c.map (fun i=>1<<<i)) m).testBit k =
      if hk:k<c.length then m.testBit (c[k]) else false:=by
  induction c generalizing k with
  | nil => simp[a4]
  | cons i ps ih =>
    have e:a4 ((i :: ps).map (fun j=>1<<<j)) m =
        a4 (ps.map (fun j=>1<<<j)) m*2^1+(@rec (fun _=>ℕ) 0 1 (m.testBit i)):=by
      rw[BM];unfold a4;dsimp only;rw[z4,Bool.not_not,jp,jm,CR]
    rw[e];have q:(@rec (fun _=>ℕ) 0 1 (m.testBit i))<2^1:=(by cases m.testBit i<;>decide)
    rw[d9 q]
    cases k with
    | zero => simp only[↓reduceIte,CC,zero_lt_succ,↓reduceDIte,DA]
              cases m.testBit i<;>decide
    | succ k' => simp only[show ¬(k'+1<1) by omega,↓reduceIte,Nat.add_sub_cancel,CC];rw[ih k'];by_cases h:k'<ps.length;{simp[h,Nat.succ_lt_succ h]};{simp[h,show ¬(k'+1<ps.length+1) by omega]}
lemma B8 (bits:J ℕ) (m:ℕ):a4 bits m<2^bits.length:=by
 induction bits with
 | nil => simp[a4]
 | cons b bs ih =>
  have c:a4 (b :: bs) m=a4 bs m*2+(@rec (fun _=>ℕ) 0 1 (Bool.not (beq (land m b) 0))):=(by unfold a4;dsimp only;rw[jp,jm,CR]);have e:(@rec (fun _=>ℕ) 0 1 (Bool.not (beq (land m b) 0)))≤1:=(by cases Bool.not (beq (land m b) 0)<;>decide)
  rw[c,CC,BE];omega
lemma k9 (m k:ℕ) :
  (a4 (a3 m) m).testBit k=decide (k<(a5 m).length):=by
 rw[b4,d3];split_ifs with hk;{have c:(a5 m)[k]∈a5 m:=gM hk;rw[(b7 m _).1 c |>.2];simp[hk]};{simp[hk]}
lemma G6 (c:J ℕ) (a b:ℕ) : a4 (c.map (fun i=>1<<<i)) (a&&&b) =
  a4 (c.map (fun i=>1<<<i)) a&&&a4 (c.map (fun i=>1<<<i)) b:=by
 apply tE;intro k;rw[AA,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_and a b (c[k])};{rfl}
lemma J7 (c:J ℕ) (a b:ℕ) : a4 (c.map (fun i=>1<<<i)) (a|||b) =
  a4 (c.map (fun i=>1<<<i)) a|||a4 (c.map (fun i=>1<<<i)) b:=by
 apply tE;intro k;rw[AB,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_or a b (c[k])};{rfl}
lemma v5 (tc b:ℕ) (bs:J ℕ) :
  a6 tc (b :: bs)=a6 (tc>>>1) bs*2^GS+(tc&&&1):=by
 unfold a6;dsimp only;rw[jp,jm,nl,jt,CR]
lemma r6 (bs:J ℕ):a6 0 bs=0:=by
 induction bs with
 | nil => rfl
 | cons b t ih => rw[v5];simp[ih]
lemma m9 (tc:ℕ) (bits:J ℕ) (k:ℕ) : (a6 tc bits).testBit k =
    (decide (k/GS<bits.length)&&decide (k %GS=0)&&tc.testBit (k/GS)):=by
 induction bits generalizing tc k with
 | nil => simp[a6]
 | cons b bs ih =>
  rw[v5];have h2:tc&&&1<2^GS:=(by rw[AZ];have t:2≤2^GS:=(by norm_num [GS]);have j:=mod_lt tc (by decide:0<2);omega);rw[d9 h2];by_cases q:k<GS
  · rw[iL q];have h:k/GS=0:=nDL q;have c:k %GS=k:=nML q;rw[h,c,CC];simp only[zero_lt_succ,decide_true,AN]
    cases k with
    | zero => simp
    | succ k' =>
     have j:tc %2<2^(k'+1):=by
      have:2≤2^(k'+1):=Nat.le_self_pow (by omega) 2
      have:=mod_lt tc (by decide:0<2);omega
     rw[AZ,nLT j];simp
  {rw[iR q];have r:GS≤k:=nNG q;have m:0<GS:=(by norm_num [GS]);have h:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div m r).symm;have c:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod r).symm;rw[ih (tc>>>1) (k-GS),c,AV,CC];have s:1+(k-GS)/GS=k/GS:=(by omega);rw[s];have e:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[← h];simp);rw[e]}
lemma c9 (tc y:ℕ) (bits:J ℕ) (hy:y<2^GC) : a6 tc bits*y<2^(GS*bits.length) /\ ∀ k,(a6 tc bits*y).testBit k =
    (decide (k/GS<bits.length)&&tc.testBit (k/GS)&&y.testBit (k %GS)):=by
 induction bits generalizing tc with
 | nil => refine ⟨by simp[a6],fun k=>by simp[a6]⟩
 | cons b bs ih =>
  obtain ⟨ih_lt,ih_bit⟩:=ih (tc>>>1);have c:a6 tc (b :: bs)*y=(a6 (tc>>>1) bs*y)*2^GS+(tc&&&1)*y:=(by rw[v5];ring);have r:(tc&&&1)*y<2^GC:=(by rw[AZ];rcases Nat.mod_two_eq_zero_or_one tc with h|h<;>rw[h]<;>simp[hy])
  have s:(tc&&&1)*y<2^GS:=lt_trans r (by norm_num [GC,GS]);constructor;{rw[c,CC];have t:2^(GS*(bs.length+1))=2^(GS*bs.length)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);have a1:a6 (tc>>>1) bs*y+1≤2^(GS*bs.length):=ih_lt;have z:=Nat.mul_le_mul_right (2^GS) a1;rw[Nat.add_mul,BD] at z;rw[t];omega}
  · intro k;rw[c,d9 s];by_cases w:k<GS
    · rw[iL w];have q:k/GS=0:=nDL w;have e:k %GS=k:=nML w;rw[q,e,CC];simp only[zero_lt_succ,decide_true,AN];rw[AZ,Nat.testBit_zero]
      cases h0:tc %2 with
      | zero => simp
      | succ m => have z:m=0:=(by have:=mod_lt tc (by decide:0<2);omega);subst z;simp
    {rw[iR w];have x:GS≤k:=nNG w;have v:0<GS:=(by norm_num [GS]);have q:(k-GS)/GS+1=k/GS:=(by have:=Nat.div_eq_sub_div v x;omega);have e:(k-GS) %GS=k %GS:=(by have:=Nat.mod_eq_sub_mod x;omega);rw[ih_bit (k-GS),e,AV,CC];have a0:1+(k-GS)/GS=k/GS:=(by omega);rw[a0];have j:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[← q];simp);rw[j]}
lemma u8 (a b:ℕ) (bits:J ℕ) :
  a6 (a|||b) bits=a6 a bits|||a6 b bits:=by
 apply tE;intro k;rw[AB,m9,m9,m9,AB];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma Y9 (a b:ℕ) (bits:J ℕ) :
  a6 (a&&&b) bits=a6 a bits&&&a6 b bits:=by
 apply tE;intro k;rw[AA,m9,m9,m9,AA];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma n6 (tc:ℕ) (bits:J ℕ) (j:bits.length≤13) :
  a6 tc bits %GAllY=tc %2^bits.length:=by
 have h:∀ (bs:J ℕ) (c:ℕ),a6 c bs %GAllY=(c %2^bs.length) %GAllY:=by
  intro bs;induction bs with
  | nil => intro c;simp[a6,Nat.mod_one]
  | cons b t ih =>
   intro c;rw[v5,CC];have m:2^GS %GAllY=2:=(by norm_num [GS,GAllY]);have e:(c/2 %2^t.length)*2+c %2=c %2^(t.length+1):=(by have h1:=nDM (c %(2*2^t.length)) 2;rw[Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at h1;rw[BE,Nat.mul_comm (2^t.length) 2];linarith)
   calc (a6 (c>>>1) t*2^GS+(c&&&1)) %GAllY
     = ((a6 (c>>>1) t %GAllY)*(2^GS %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[Nat.add_mod,Nat.mul_mod])
    _=(((c>>>1) %2^t.length %GAllY)*(2 %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[ih (c>>>1),m,nML (by norm_num [GAllY]:2<GAllY)])
    _=((c>>>1 %2^t.length)*2+(c&&&1)) %GAllY:=(by rw[← Nat.mul_mod,← Nat.add_mod])
    _=(c %2^(t.length+1)) %GAllY:=(by rw[AY,Nat.pow_one,AZ,e])
 rw[h bits tc];have q:tc %2^bits.length<GAllY:=(by have h1:=mod_lt tc (two_pow_pos bits.length);have h2:2^bits.length≤2^13:=nPL (by omega) j;have h3:2^13<GAllY:=(by norm_num [GAllY]);omega);exact nML q
def R5:ℕ->ℕ
 | 0 => 0
 | n+1 => (R5 n<<<GS)+((1<<<GC)-1)
def Q2:ℕ->ℕ
 | 0 => 0
 | n+1 => (Q2 n<<<GS)+(1<<<GC)
lemma gx:jk=R5 13:=by norm_num [jk,R5,GS,GC]
lemma jj:jr=Q2 13:=by norm_num [jr,Q2,GS,GC]
lemma eu (n j:ℕ):(Q2 n).testBit j=(decide (j/GS<n)&&decide (j %GS=GC)):=by
 induction n generalizing j with
 | zero => simp[Q2]
 | succ n ih =>
  have m:Q2 (n+1)=Q2 n*2^GS+(1<<<GC):=(by rw[show Q2 (n+1)=(Q2 n<<<GS)+(1<<<GC) from rfl,CR]);have s:1<<<GC<2^GS:=(by rw[CR,BD];norm_num [GC,GS]);rw[m,d9 s];by_cases h:j<GS;{rw[iL h,n0,nDL h,nML h];simp}
  · rw[iR h,ih (j-GS)];have q:GS≤j:=nNG h;have c:0<GS:=(by norm_num [GS]);have r:(j-GS)/GS+1=j/GS:=(Nat.div_eq_sub_div c q).symm;have e:(j-GS) %GS=j %GS:=(Nat.mod_eq_sub_mod q).symm;rw[e]
    have:decide ((j-GS)/GS<n)=decide (j/GS<n+1):=(by rw[← r];simp)
    rw[this]
lemma bf (n:ℕ):∀ u<2^(GS*n),(∀ r<n,u.testBit (GS*r+GC)=false) -> ∀ k,(((u+R5 n)&&&Q2 n)>>>GC).testBit k =
    (decide (k/GS<n)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
 have c1:GS=19:=rfl;have c2:GC=18:=rfl;have e1:2^GS=2*2^GC:=(by norm_num [GS,GC]);have e:2^GC<2^GS:=(by norm_num [GC,GS])
 induction n with
 | zero => intro u hu _ k;have e2:u=0:=(by simp at hu;exact hu);subst e2;simp[R5,Q2]
 | succ n ih =>
  intro u hu w k;set uhi:=u/2^GS;set ulo:=u %2^GS
  have j:u=uhi*2^GS+ulo:=by
    have:=nDM u (2^GS);change u=u/2^GS*2^GS+u %2^GS;linarith
  have h:ulo<2^GC:=(by have e0:u.testBit GC=false:=(by simpa using w 0 (zero_lt_succ n));have ax:ulo<2^GS:=mod_lt u (two_pow_pos GS);have c4:ulo.testBit GC=false:=(by rw[j,d9 ax,iL (by omega:GC<GS)] at e0;exact e0);by_contra cd;have dm:2^GC≤ulo:=nNG cd;have m:ulo/2^GC=1:=Nat.div_eq_of_lt_le dm (by rw[← e1];exact ax);rw[AX,m] at c4;simp at c4);have a0:uhi<2^(GS*n):=(by have cm:2^(GS*(n+1))=2^(GS*n)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);rw[cm] at hu;exact Nat.div_lt_of_lt_mul (by linarith));have bs:∀ r<n,uhi.testBit (GS*r+GC)=false:=(by intro r hr;have hg:=w (r+1) (Nat.succ_lt_succ hr);rw[j,d9 (lt_trans h e)] at hg;have cd:¬(GS*(r+1)+GC<GS):=(by rw[c1,c2];omega);rw[iR cd] at hg;have a2:GS*(r+1)+GC-GS=GS*r+GC:=(by rw[c1,c2];omega);rwa[a2] at hg);have c5:(1<<<GC)-1=2^GC-1:=(by rw[CR,BD]);have a1:ulo+((1<<<GC)-1)<2^GS:=(by rw[c5];omega);have ch:u+R5 (n+1)=(uhi+R5 n)*2^GS+(ulo+((1<<<GC)-1)):=(by rw[show R5 (n+1)=(R5 n<<<GS)+((1<<<GC)-1) from rfl,CR,j];ring);have d2:Q2 (n+1)=Q2 n*2^GS+(1<<<GC):=(by rw[show Q2 (n+1)=(Q2 n<<<GS)+(1<<<GC) from rfl,CR]);have b1:((ulo+((1<<<GC)-1))&&&(1<<<GC)).testBit GC=decide (ulo≠0):=(by rw[AA,n0];simp only[decide_true,CS];rw[AX,c5];by_cases h0:ulo=0;{rw[h0,BB,nDL (by have:=two_pow_pos GC;omega)];simp};{have v:0<ulo:=Nat.pos_of_ne_zero h0;have m:(ulo+(2^GC-1))/2^GC=1:=Nat.div_eq_of_lt_le (by have:=two_pow_pos GC;omega) (by omega);simp[h0,m]});have bh:1<<<GC<2^GS:=(by rw[CR,BD];exact e);rw[AV,AA,ch,d2,d9 a1,d9 bh];by_cases d1:k=0
  · subst d1;have d0:GC+0<GS:=(by omega);rw[iL d0,iL d0];simp only[BA,Nat.zero_div,zero_lt_succ,decide_true,Nat.zero_mod,AN,Nat.mul_zero];rw[← AA,b1]
    congr 1;apply propext;constructor
    · intro e3;by_contra hall;push Not at hall;apply e3;apply tE;intro c;rw[AD];by_cases hc:c<GC;{have z:=hall c hc;simp only[BB] at z;rw[j,d9 (lt_trans h e),iL (by omega:c<GS)] at z;cases c0:ulo.testBit c<;>simp_all}
      {exact nLT (lTL h (nPL (by omega) (nNG hc)))}
    {rintro ⟨c,hc,z⟩ h0;simp only[BB] at z;have x:(0:ℕ)<2^GS:=two_pow_pos GS;rw[j,h0,d9 x,iL (by omega:c<GS)] at z;simp at z}
  · by_cases c3:k<GS
    · have s:¬(GC+k<GS):=by omega
      rw[iR s,iR s,eu];have ca:GC+k-GS=k-1:=(by rw[c2,c1];omega);have cc:(GC+k-GS) %GS=k-1:=(by rw[ca];exact nML (by omega));have cs:k-1≠GC:=(by rw[c2,c1] at *;omega);have cb:k %GS=k:=nML c3;rw[cc,cb];simp[cs,d1]
    · have s:¬(GC+k<GS):=by omega
      rw[iR s,iR s];have q:GS≤k:=nNG c3;have a2:GC+k-GS=GC+(k-GS):=(by omega);rw[a2,← AA,← AV,ih uhi a0 bs (k-GS)];have v:0<GS:=(by omega);have m:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div v q).symm;have cx:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod q).symm;rw[cx];have b0:decide ((k-GS)/GS<n)=decide (k/GS<n+1):=(by rw[← m];simp);rw[b0]
      congr 1;congr 1
      apply propext;constructor<;>rintro ⟨c,hc,c0⟩<;>refine ⟨c,hc,?_⟩
      · rw[j,d9 (lt_trans h e)];have b2:1≤k/GS:=Nat.div_pos q v;have t:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS b2;rw[BC] at this;omega);rw[iR t]
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[← m,Nat.mul_add,BC];omega)
        rwa[this]
      · rw[j,d9 (lt_trans h e)] at c0;have b2:1≤k/GS:=Nat.div_pos q v;have t:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS b2;rw[BC] at this;omega);rw[iR t] at c0
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[← m,Nat.mul_add,BC];omega)
        rwa[this] at c0
lemma H5 {u:ℕ} {bits:J ℕ} (z:bits.length≤13) (b2:u<2^(GS*bits.length)) (hg:∀ r<bits.length,u.testBit (GS*r+GC)=false) : (a9 u=a6 (a9 u %GAllY) bits) /\
  ∀ r<bits.length,(a9 u %GAllY).testBit r=decide (∃ c<GC,u.testBit (GS*r+c)=true):=by
 have b1:u<2^(GS*13):=lTL b2 (nPL (by omega) (Nat.mul_le_mul_left GS z));have c0:∀ r<13,u.testBit (GS*r+GC)=false:=fun r hr=>(by by_cases s:r<bits.length;{exact hg r s};{exact nLT (lTL b2 (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG s);omega)))})
 have c2:∀ k,(a9 u).testBit k =
   (decide (k/GS<13)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;unfold a9;rw[gx,jj];exact bf 13 u b1 c0 k
 have q:∀ k,(a9 u).testBit k =
   (decide (k/GS<bits.length)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;rw[c2 k];by_cases s:k/GS<bits.length;{simp[s,lTL s z]};{simp only[s,decide_false,AP];have b0:¬∃ c<GC,u.testBit (GS*(k/GS)+c)=true:=(by rintro ⟨c,hc,c5⟩;have bs:u<2^(GS*(k/GS)+c):=lTL b2 (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG s);omega));have h0:=nLT bs;rw[c5] at h0;exact bN h0);simp[b0]}
 have bh:∀ (f:ℕ->O) (L:J ℕ) (r:ℕ), (L.foldr (fun j a0=>bif f j then a0|||(1<<<j) else a0) 0).testBit r =
   (decide (r∈L)&&f r):=by
  intro f L r;induction L with
  | nil => simp
  | cons a t ih => simp only[List.foldr_cons,BK];cases c1:f a;{simp only[AG,ih];by_cases w:r=a;{subst w;simp[c1]};{simp[w]}};{simp only[AH,AB,ih,n0];by_cases w:r=a;{subst w;simp[c1]};{simp[w]}}
 let xc:=(range bits.length).foldr (fun r a0=>bif (a9 u).testBit (GS*r) then a0|||(1<<<r) else a0) 0;have e:∀ r,xc.testBit r=(decide (r<bits.length)&&(a9 u).testBit (GS*r)):=fun r=>(by have h:=bh (fun j=>(a9 u).testBit (GS*j)) (range bits.length) r;change xc.testBit r=_ at h;simp only[CE] at h;exact h);have v:a9 u=a6 xc bits:=(by apply tE;intro k;rw[q k,m9,e (k/GS),q (GS*(k/GS))];have x:0<GS:=(by norm_num [GS]);simp only[Nat.mul_div_cancel_left _ x,Nat.mul_mod_right,decide_true,CS];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp)
 have a1:xc<2^bits.length:=(by by_contra c4;have c3:xc/2^bits.length≠0:=Nat.div_ne_zero_iff.2 ⟨(two_pow_pos _).ne',nNG c4⟩;obtain ⟨j,hj⟩:∃ j,(xc/2^bits.length).testBit j=true:=(by by_contra ax;push Not at ax;exact c3 (tE fun j=>by rw[AD];cases h:(xc/2^bits.length).testBit j;rfl;exact absurd h (ax j)));have a2:=e (bits.length+j);rw[Nat.testBit_div_two_pow,BF] at hj;rw[hj] at a2;simp[show ¬(bits.length+j<bits.length) by omega] at a2);have m:a9 u %GAllY=xc:=(by rw[v,n6 xc bits z,nML a1]);refine ⟨m▸v,fun r hr=>?_⟩;rw[m,e r,q (GS*r)];have x:0<GS:=(by norm_num [GS]);simp[Nat.mul_div_cancel_left r x,hr]
lemma N0 {u:ℕ} {n:ℕ} (hn:n≤13) (x:u<2^(GS*n)) {c:ℕ} (hc:c<GC) :
   (g3 u).testBit c=decide (∃ r<n,u.testBit (GS*r+c)=true):=by
 unfold g3;simp only[z7,nl,no,jt,AA,AB,AV];have hg:GAllY.testBit c=true:=(by have h:∀ j:Fin GC,GAllY.testBit j.val=true:=(by decide);exact h ⟨c,hc⟩);rw[hg,CS]
 have q:∀ k≥n,u.testBit (GS*k+c)=false:=fun k v =>
   nLT (lTL x (nPL (by omega) (by have:=Nat.mul_le_mul_left GS v;omega)))
 simp only[GS,jw,jv,ju]
 repeat rw[← Nat.add_assoc]
 norm_num only
 by_cases m:∃ r<n,u.testBit (19*r+c)=true
 · simp only[m,decide_true];obtain ⟨r,w,s⟩:=m;have z:r<13:=lTL w hn
   interval_cases r<;>(try norm_num only at s)<;>(try rw[BB] at s)<;>simp[s]
 · simp only[m,decide_false];have t:∀ r<n,u.testBit (19*r+c)=false:=fun r w=>(by by_contra h1;exact m ⟨r,w,by cases hb:u.testBit (19*r+c)<;>simp_all⟩)
   have e:∀ k<16,u.testBit (19*k+c)=false:=fun k _=>(by by_cases v:k<n;exact t k v;exact q k (nNG v));have e0:u.testBit c=false:=(by simpa using e 0 (by omega));have e1:=e 1 (by omega);have e2:=e 2 (by omega);have e3:=e 3 (by omega);have e4:=e 4 (by omega);have e5:=e 5 (by omega);have e6:=e 6 (by omega);have e7:=e 7 (by omega);have e8:=e 8 (by omega);have e9:=e 9 (by omega);have e10:=e 10 (by omega);have e11:=e 11 (by omega);have e12:=e 12 (by omega);have e13:=e 13 (by omega);have e14:=e 14 (by omega);have e15:=e 15 (by omega)
   norm_num only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
   simp[e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
lemma K9 {xc ym covSP:ℕ} {c:J ℕ} (hy:ym<2^GC) (h:b3 (a6 xc c) ym covSP=false) :
   ∃ r<c.length,∃ ci<GC,xc.testBit r=true/\ym.testBit ci=true/\covSP.testBit (GS*r+ci)=false:=by
 unfold b3 at h;rw[b8] at h;cases s:beq (a6 xc c) 0
 · simp only[s,b8] at h;set R:=a6 xc c*ym
   have v:(R&&&covSP)≠R:=fun he=>by change beq (R&&&covSP) R=false at h;rw[he,AS] at h;exact bN h
   have x:∃ k,R.testBit k=true/\covSP.testBit k=false:=by
    by_contra hall;push Not at hall;apply v;apply tE;intro k;rw[AA];cases m:R.testBit k;{simp}
    · have:=hall k m;cases z:covSP.testBit k<;>simp_all
   obtain ⟨k,m,z⟩:=x;have e:=((c9 xc ym c hy).2 k).symm;rw[m] at e;simp only[AE,CP] at e;obtain ⟨⟨hr,t⟩,q⟩:=e;have a0:k %GS<GC:=(by by_contra w;have h0:=nLT (lTL hy (nPL (by omega) (nNG w)));rw[q] at h0;exact bN h0);have j:GS*(k/GS)+k %GS=k:=nDM k GS;exact ⟨k/GS,hr,k %GS,a0,t,q,by rwa[j]⟩
 {simp only[s] at h;exact bN h}
structure p7 (tm fm : ℕ) (w : WS) : Prop where
 htc:w.tc=a4 (a3 tm) w.tt
 hf:w.f=a4 (a3 fm) (fm^^^(w.tt&&&fm))
 ht:w.t=a6 w.tc (a3 tm)
 hsp:w.sp=w.t*w.f
lemma p7.fs {tm fm:ℕ} {w:WS} (c:p7 tm fm w) {r:ℕ} :
  w.tc.testBit r=if hr:r<(a5 tm).length then w.tt.testBit ((a5 tm)[r]) else false:=by
 rw[c.htc,b4,d3]
lemma p7.fu {tm fm:ℕ} {w:WS} (j:p7 tm fm w) {c:ℕ} :
  w.f.testBit c=if h:c<(a5 fm).length then !w.tt.testBit ((a5 fm)[c]) else false:=by
 rw[j.hf,b4,d3];split_ifs with h;{have e:fm.testBit ((a5 fm)[c])=true:=((b7 fm _).1 (gM h)).2;rw[AC,AA,e];cases w.tt.testBit ((a5 fm)[c])<;>rfl}
 {rfl}
lemma p7.fv {tm fm:ℕ} {w:WS} (j:p7 tm fm w) (fy:(a5 fm).length≤GC) : w.sp<2^(GS*(a5 tm).length) /\ ∀ k,w.sp.testBit k =
  (decide (k/GS<(a5 tm).length)&&w.tc.testBit (k/GS)&&w.f.testBit (k %GS)):=by
 have c:w.f<2^GC:=(by rw[j.hf,b4];exact lTL (B8 _ _) (by rw[BY];exact nPL (by omega) fy));have e:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=c9 w.tc w.f (a3 tm) c;rw[e] at h;rw[j.hsp,j.ht];exact h
lemma p7.fw {tm fm:ℕ} {w:WS} (e:p7 tm fm w) {r c:ℕ} (h:r<(a5 tm).length) (j:c<(a5 fm).length) :
  y8 w.tt ((a5 tm)[r]) ((a5 fm)[c]) ↔ w.tc.testBit r=true/\w.f.testBit c=true:=by
 rw[e.fs,e.fu,dite_eq_left h,dite_eq_left j];unfold y8;cases w.tt.testBit ((a5 tm)[r])<;>cases w.tt.testBit ((a5 fm)[c])<;>simp
def ek (v:J WS) (S:I ℕ):Prop:=(v.map WS.tt).Nodup/\(v.map WS.tt).toFinset=S
lemma ek.mem {v:J WS} {S:I ℕ} (h:ek v S) {x:ℕ}:x∈S ↔ ∃ w∈v,w.tt=x:=by rw[← h.2,CZ,BL]
lemma ek.card {v:J WS} {S:I ℕ} (h:ek v S):S.card=v.length:=by rw[← h.2,List.toFinset_card_of_nodup h.1,BY]
def S3 (tm fm:ℕ) (S:I ℕ) (a:XS):Prop:=
 p7 tm fm a.w/\a.xs=a6 a.x (a3 tm) /\
 (∀ r,a.x.testBit r=true ↔ ∃ e:r<(a5 tm).length,∃ c,∃ h:c<(a5 fm).length, Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c])) /\
 (∀ c,a.y.testBit c=true ↔ ∃ h:c<(a5 fm).length,∃ r,∃ e:r<(a5 tm).length, Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c]))
lemma p6 (l:J XS) (k:ℕ):(r5 l).testBit k=true ↔ ∃ e∈l,e.w.sp.testBit k=true:=by
 induction l with
 | nil => simp[r5]
 | cons e t ih => change (e.w.sp|||r5 t).testBit k=true ↔ _;rw[AB,AF,ih];simp[exists_eq_or_imp]
lemma bd {tm fm:ℕ} (fy:(a5 fm).length≤GC) (v:J WS) (bh:(v.map WS.tt).Nodup) (b0:∀ w∈v,p7 tm fm w) :
  let c:=fM tm fm
  ∀ z1 z2:ℕ,
   (∀ k,z1.testBit k=true->c.testBit k=true) ->
   (∀ k,z2.testBit k=true->z1.testBit k=true) ->
   let p:=H4 c v z1 z2
   (∀ k,p.z1.testBit k=(z1.testBit k||decide (∃ w∈v,w.sp.testBit k=true))) /\
   (∀ k,p.z2.testBit k=true ↔ z2.testBit k=true\/(z1.testBit k=true/\∃ w∈v,w.sp.testBit k=true) \/
     ∃ w1∈v,∃ w2∈v,w1.tt≠w2.tt/\w1.sp.testBit k=true/\w2.sp.testBit k=true):=by
 intro c;have r:∀ k,c.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have bs:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (B8 _ _) (by rw[BY];exact nPL (by omega) fy));have c2:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) bs).2 k;rw[c2,k9,k9] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have j:∀ w∈v,∀ k,w.sp.testBit k=true->c.testBit k=true:=(by intro w hw k hk;rw[(b0 w hw).fv fy |>.2 k] at hk;simp only[AE,CP] at hk;rw[r k,AE,CP,CP];refine ⟨hk.1.1,?_⟩;rw[(b0 w hw).fu] at hk;split_ifs at hk with hfc;{exact hfc};{exact False.elim hk.2})
 induction v with
 | nil => intro z1 z2 _ _;simp[H4]
 | cons w t ih =>
  intro z1 z2 a2 c0;set z2':=z2|||(z1&&&w.sp)
  have b2:H4 c (w :: t) z1 z2 =
     @rec (fun _=>P2) (H4 c t (z1|||w.sp) z2') ⟨c,c⟩ (beq z2' c):=by
   unfold H4;dsimp only;rw[nl,no,z7];cases beq z2' c<;>simp only[z7,no]<;>rfl
  dsimp only;rw[b2];have m:∀ k,z2'.testBit k=true->(z1|||w.sp).testBit k=true:=(by intro k hk;simp only[z2',AB,AA,AF,AE] at hk ⊢;rcases hk with h2|⟨h1,_⟩;exact lI (c0 k h2);exact lI h1);have s:∀ k,(z1|||w.sp).testBit k=true->c.testBit k=true:=(by intro k hk;rw[AB,AF] at hk;exact hk.elim (a2 k) (j w (by simp) k))
  cases a0:beq z2' c with
  | true =>
   have c4:z2'=c:=qE a0;constructor
   · intro k
     cases a1:c.testBit k with
     | true => have ax:=c4.symm▸a1;have c3:=m k ax;rw[AB,AF] at c3;rcases c3 with h1|hw1;{simp[h1]};{rw[dT ⟨w,by simp,hw1⟩,AL]}
     | false => have h1:z1.testBit k=false:=(by cases hb:z1.testBit k;rfl;have:=a2 k hb;rw[a1] at this;exact bN this);have h2:¬∃ x∈w :: t,x.sp.testBit k=true:=(by rintro ⟨x,hx,q⟩;have:=j x hx k q;rw[a1] at this;exact bN this);rw[h1,decide_eq_false h2];rfl
   {intro k;constructor;{intro a1;have ax:z2'.testBit k=true:=c4.symm▸a1;simp only[z2',AB,AA,AF,AE] at ax;rcases ax with h2|⟨h1,hw1⟩;{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)}};{rintro (h2|⟨h1,_⟩|⟨w1,hw1,_,_,_,c1,_⟩);{exact a2 k (c0 k h2)};{exact a2 k h1};{exact j w1 hw1 k c1}}}
  | false =>
   rw[BM,BU] at bh;obtain ⟨ih1,ih2⟩:=ih bh.2 (fun x hx=>b0 x (by simp[hx])) (fun x hx=>j x (by simp[hx])) (z1|||w.sp) z2' s m;constructor;{intro k;rw[ih1 k,AB];cases z1.testBit k<;>simp[exists_eq_or_imp]}
   · intro k;rw[ih2 k];simp only[z2',AB,AA,AF,AE];constructor;{rintro ((h2|⟨h1,hw1⟩)|⟨h1|hw1,x,hx,q⟩|⟨w1,hw1,w2,b1,z,h1,h2⟩);{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)};{exact lR (lI ⟨h1,x,by simp[hx],q⟩)};{have z:w.tt≠x.tt:=fun e=>bh.1 (e▸mM hx);exact lR (lR ⟨w,by simp,x,by simp[hx],z,hw1,q⟩)};{exact lR (lR ⟨w1,by simp[hw1],w2,by simp[b1],z,h1,h2⟩)}}
     · rintro (h2|⟨h1,x,hx,q⟩|⟨w1,hw1,w2,b1,z,h1,h2⟩);{exact lI (lI h2)};{rcases mC1 hx with rfl|hx;{exact lI (lR ⟨h1,q⟩)};{exact lR (lI ⟨lI h1,x,hx,q⟩)}}
       · rcases mC1 hw1 with rfl|hw1'<;>rcases mC1 b1 with rfl|hw2'
         {exact absurd rfl z};{exact lR (lI ⟨lR h1,w2,hw2',h2⟩)};{exact lR (lI ⟨lR h2,w1,hw1',h1⟩)};{exact lR (lR ⟨w1,hw1',w2,hw2',z,h1,h2⟩)}
lemma Y2 {tm fm:ℕ} {S:I ℕ} (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {o:ℕ} (ho:∀ r (hr:r<(a5 tm).length),∀ c (hc:c<(a5 fm).length), o.testBit (GS*r+c)=true ↔ ∃ w∈S,Uq S w ((a5 tm)[r]'hr) ((a5 fm)[c]'hc)) (bh:∀ k,o.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length) (v:J WS) (cb:∀ w∈v,p7 tm fm w) (hS:∀ w∈v,w.tt∈S) : ∀ (k:J XS->O),
   ∃ xs,n3 o v k=k xs/\xs.map XS.w=v/\∀ e∈xs,S3 tm fm S e:=by
 induction v with
 | nil => intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih =>
  intro k;have c0:=cb w (by simp);have cs:=hS w (by simp);obtain ⟨wsp_lt,wsp_bit⟩:=c0.fv fy;set u:=w.sp&&&o;have b0:u<2^(GS*(a5 tm).length):=lLT Nat.and_le_left wsp_lt;have c1:∀ r<(a5 tm).length,u.testBit (GS*r+GC)=false:=fun r _=>(by rw[AA,wsp_bit];have a0:(GS*r+GC) %GS=GC:=(by rw[BG,nML (by norm_num [GC,GS]:GC<GS)]);rw[a0,c0.fu];split_ifs with hc;{omega};{simp})
  have m:∀ r (hr:r<(a5 tm).length),∀ c (hc:c<(a5 fm).length),
     u.testBit (GS*r+c)=true ↔ Uq S w.tt ((a5 tm)[r]'hr) ((a5 fm)[c]'hc):=fun r hr c hc=>by
   rw[AA,AE,wsp_bit,ho r hr c hc];have d1:0<GS:=(by norm_num [GS]);have d2:(GS*r+c)/GS=r:=(by rw[mul_add_div d1,nDL (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have a0:(GS*r+c) %GS=c:=(by rw[BG,nML (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rw[d2,a0,AE,AE,CP];constructor;{rintro ⟨⟨⟨_,cc⟩,hf⟩,x,e3,s⟩;have cx:=(c0.fw hr hc).2 ⟨cc,hf⟩;have dm:w.tt=x:=(by by_contra hne;exact s.2 w.tt cs hne cx);rwa[dm]};{intro s;obtain ⟨cc,hf⟩:=(c0.fw hr hc).1 s.1;exact ⟨⟨⟨hr,cc⟩,hf⟩,w.tt,cs,s⟩}
  have q:(a3 tm).length≤13:=(by rw[b4,BY];exact fx)
  have j:=H5 (u:=u) (bits:=a3 tm) q
   (by rw[b4,BY];exact b0)
   (by rw[b4,BY];exact c1)
  have cd:n3 o (w :: t) k=@rec (fun _=>O) (n3 o t fun z=>k (⟨w,a9 u %GAllY,g3 u,a9 u⟩ :: z)) (n3 o t fun z=>k (⟨w,0,0,0⟩ :: z))
     (beq u 0):=by
   unfold n3;dsimp only;rw[nl,b8];cases beq u 0<;>simp only[b8]<;>rfl
  rw[cd]
  cases e0:beq u 0 with
  | true => have b2:u=0:=qE e0;obtain ⟨xs',c2,b1,a2⟩:=ih (fun x hx=>cb x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun z=>k (⟨w,0,0,0⟩ :: z));refine ⟨⟨w,0,0,0⟩ :: xs',c2,by simp[b1],fun e he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨c0,(r6 _).symm,fun r=>?_,fun c=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,c,hc,s⟩;have:=(m r hr c hc).2 s;rw[b2,AD] at this;exact bN this}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,s⟩;have:=(m r hr c hc).2 s;rw[b2,AD] at this;exact bN this}}};{exact a2 e he}
  | false =>
   obtain ⟨xs',c2,b1,a2⟩:=ih (fun x hx=>cb x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun z=>k (⟨w,a9 u %GAllY,g3 u,a9 u⟩ :: z));refine ⟨⟨w,a9 u %GAllY,g3 u,a9 u⟩ :: xs',c2,by simp[b1],fun e he=>?_⟩;rcases mC1 he with rfl|he
   · refine ⟨c0,j.1,fun r=>?_,fun c=>?_⟩
     · constructor
       · intro d0
         have c3:r<(a5 tm).length:=by
          by_contra ch;have e1:(a5 tm).length≤r:=nNG ch
          have ca:a9 u %GAllY<2^(a5 tm).length:=by
           have:=n6 (a9 u %GAllY) (a3 tm) q
           rw[← j.1,b4,BY] at this;rw[this];exact mod_lt _ (two_pow_pos _)
          have h0:=nLT (lTL ca (nPL (by omega) e1));rw[d0] at h0;exact bN h0
         have h2:=j.2 r (by rw[b4,BY];exact c3);rw[d0] at h2;obtain ⟨c,e2,ax⟩:=of_decide_eq_true h2.symm;have a1:c<(a5 fm).length:=(by have c4:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at ax;exact ax.2);have hb:=(bh (GS*r+c) c4).2;have a0:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans e2 (by norm_num [GC,GS]:GC<GS))]);rwa[a0] at hb);exact ⟨c3,c,a1,(m r c3 c a1).1 ax⟩
       {rintro ⟨hr,c,hc,s⟩;rw[j.2 r (by rw[b4,BY];exact hr)];exact dT ⟨c,lTL hc fy,(m r hr c hc).2 s⟩}
     {constructor;{intro c5;have bs:c<GC:=(by by_contra ch;have cm:g3 u<2^GC:=(by unfold g3;simp only[z7,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));have h0:=nLT (lTL cm (nPL (by omega) (nNG ch)));rw[c5] at h0;exact bN h0);rw[N0 fx b0 bs] at c5;obtain ⟨r,hr,ax⟩:=of_decide_eq_true c5;have a1:c<(a5 fm).length:=(by have c4:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at ax;exact ax.2);have hb:=(bh (GS*r+c) c4).2;have a0:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans bs (by norm_num [GC,GS]:GC<GS))]);rwa[a0] at hb);exact ⟨a1,r,hr,(m r hr c a1).1 ax⟩};{rintro ⟨hc,r,hr,s⟩;rw[N0 fx b0 (lTL hc fy)];exact dT ⟨r,hr,(m r hr c hc).2 s⟩}}
   {exact a2 e he}
lemma Y1 {tm fm:ℕ} {S:I ℕ} (c:∀ r (hr:r<(a5 tm).length),∀ s (hc:s<(a5 fm).length),∀ w∈S,¬ Uq S w ((a5 tm)[r]'hr) ((a5 fm)[s]'hc)) (v:J WS) (a1:∀ w∈v,p7 tm fm w) (hS:∀ w∈v,w.tt∈S) : ∀ (k:J XS->O),
  ∃ xs,M6 v k=k xs/\xs.map XS.w=v/\∀ e∈xs,S3 tm fm S e:=by
 induction v with
 | nil => intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih => intro k;obtain ⟨xs',a0,q,j⟩:=ih (fun x hx=>a1 x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun z=>k (⟨w,0,0,0⟩ :: z));refine ⟨⟨w,0,0,0⟩ :: xs',a0,by simp[q],fun e he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨a1 w (by simp),(r6 _).symm,fun r=>?_,fun s=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,s,hc,m⟩;exact False.elim (c r hr s hc w.tt (hS w (by simp)) m)}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,m⟩;exact False.elim (c r hr s hc w.tt (hS w (by simp)) m)}}};{exact j e he}
lemma w9 {mz tm fm:ℕ} (f1:mz<2^NCELLS) (f0:tm=T&&&mz) (f2:fm=mz^^^tm) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {v:J WS} {S:I ℕ} (hr:ek v S) (a1:∀ w∈v,p7 tm fm w) (cx:∀ t f,TF tm fm t f->∃ w∈S,y8 w t f) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {k:J XS->O} :
  let z:=fM tm fm
  ∃ xs,p4 z v cur ws ret k=k xs/\xs.map XS.w=v/\∀ e∈xs,S3 tm fm S e:=by
 intro z;obtain ⟨e4,d0⟩:=bd fy v hr.1 a1 0 0 (fun _ h=>by simp at h) (fun _ h=>by simp at h);set p:=H4 z v 0 0;have c:∀ k,z.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have dm:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (B8 _ _) (by rw[BY];exact nPL (by omega) fy));have e6:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) dm).2 k;rw[e6,k9,k9] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have m:p.z1=z:=by
  apply tE;intro k;rw[e4 k,AD,AK,c k];by_cases a2:k/GS<(a5 tm).length/\k %GS<(a5 fm).length;{simp only[a2.1,a2.2,decide_true,CS,CP];have ht:=(b7 tm ((a5 tm)[k/GS])).1 (gM a2.1);have hf:=(b7 fm ((a5 fm)[k %GS])).1 (gM a2.2);obtain ⟨x,c0,b0⟩:=cx _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a0,rfl⟩:=hr.mem.1 c0;refine ⟨w,a0,?_⟩;rw[(a1 w a0).fv fy |>.2 k];obtain ⟨eb,es⟩:=((a1 w a0).fw a2.1 a2.2).1 b0;simp[a2.1,eb,es]}
  · have cc:(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length))=false:=by
      by_cases h1:k/GS<(a5 tm).length;{have h2:¬(k %GS<(a5 fm).length):=fun h2=>a2 ⟨h1,h2⟩;simp[h1,h2]};{simp[h1]}
    rw[cc,decide_eq_false_iff_not];rintro ⟨w,a0,bh⟩;rw[(a1 w a0).fv fy |>.2 k] at bh;simp only[AE,CP] at bh;rw[(a1 w a0).fu] at bh;split_ifs at bh with ew;{exact a2 ⟨bh.1.1,ew⟩};{exact False.elim bh.2}
 have b1:∀ r (hr_lt:r<(a5 tm).length),∀ q (hc_lt:q<(a5 fm).length),
    (p.z1^^^p.z2).testBit (GS*r+q)=true ↔ ∃ w∈S,Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
  intro r hr_lt q hc_lt;have e5:0<GS:=(by norm_num [GS]);have cs:(GS*r+q)/GS=r:=(by rw[mul_add_div e5,nDL (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have cm:(GS*r+q) %GS=q:=(by rw[BG,nML (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);have h1:p.z1.testBit (GS*r+q)=true:=(by rw[m,c,cs,cm];simp[hr_lt,hc_lt]);rw[AC,h1,Bool.true_xor]
  have e0:p.z2.testBit (GS*r+q)=false ↔ ∀ w1∈v,∀ w2∈v,w1.tt≠w2.tt->w1.sp.testBit (GS*r+q)=true->w2.sp.testBit (GS*r+q)=false:=by
    constructor
    · intro hf w1 ax w2 bs c3 s;by_contra c2;have b2:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
      have:=(d0 (GS*r+q)).2 (lR (lR ⟨w1,ax,w2,bs,c3,s,b2⟩))
      rw[hf] at this;exact bN this
    · intro c4;cases hb:p.z2.testBit (GS*r+q);{rfl}
      · exfalso;rcases (d0 (GS*r+q)).1 hb with h0|⟨h0,_⟩|⟨w1,ax,w2,bs,c3,s,c2⟩;{simp at h0};{simp at h0}
        · have:=c4 w1 ax w2 bs c3 s;rw[c2] at this;exact bN this
  have j:∀ w∈v,w.sp.testBit (GS*r+q)=true ↔ y8 w.tt ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=fun w hw=>(by rw[(a1 w hw).fv fy |>.2,cs,cm,(a1 w hw).fw hr_lt hc_lt];simp[hr_lt]);rw[Bool.not_eq_true',e0];constructor
  · intro c4;have ht:=(b7 tm ((a5 tm)[r])).1 (gM hr_lt);have hf:=(b7 fm ((a5 fm)[q])).1 (gM hc_lt);obtain ⟨x,c0,b0⟩:=cx _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a0,rfl⟩:=hr.mem.1 c0;refine ⟨w.tt,c0,b0,fun y e8 e7 d1=>?_⟩;obtain ⟨w2,ch,rfl⟩:=hr.mem.1 e8;have ey:=(j w a0).2 b0;have e3:=(j w2 ch).2 d1
    have:=c4 w a0 w2 ch (Ne.symm e7) ey
    rw[e3] at this;exact bN this
  · rintro ⟨x,c0,b0,c1⟩ w1 ax w2 bs c3 s;by_contra c2;have b2:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
    have ef:=(j w1 ax).1 s;have ec:=(j w2 bs).1 b2;have e1:w1.tt=x:=(by by_contra hc;exact c1 w1.tt (hr.mem.2 ⟨w1,ax,rfl⟩) hc ef);have e2:w2.tt=x:=(by by_contra hc;exact c1 w2.tt (hr.mem.2 ⟨w2,bs,rfl⟩) hc ec);exact c3 (e1.trans e2.symm)
 have cb:∀ k,(p.z1^^^p.z2).testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length:=by
  intro k hk
  have cd:p.z1.testBit k=true:=by
    cases h1:p.z1.testBit k
    · exfalso
      have h2:p.z2.testBit k=false:=by
        cases e3:p.z2.testBit k;{rfl}
        · rcases (d0 k).1 e3 with h0|⟨h0,_⟩|⟨w1,ax,_,_,_,s,_⟩;{simp at h0};{simp at h0}
          · have:=e4 k;rw[h1] at this;simp[show ∃ w∈v,w.sp.testBit k=true from ⟨w1,ax,s⟩] at this
      rw[AC,h1,h2] at hk;exact bN hk
    {rfl}
  rw[m,c k,AE,CP,CP] at cd;exact cd
 have hS:∀ w∈v,w.tt∈S:=fun w hw=>hr.mem.2 ⟨w,hw,rfl⟩
 have c5:p4 z v cur ws ret k=@rec (fun _=>O)
    (n3 (p.z1^^^p.z2) v k) (M6 v k) (beq (p.z1^^^p.z2) 0):=by
  unfold p4;have ca:H4 z v 0 0=⟨p.z1,p.z2⟩:=rfl;rw[ca];dsimp only;rw[m,AS];dsimp only;rw[nx,b8]
 rw[c5]
 cases eq:beq (p.z1^^^p.z2) 0 with
 | true =>
  have ex:p.z1^^^p.z2=0:=qE eq
  have d2:∀ r (hr_lt:r<(a5 tm).length),∀ q (hc_lt:q<(a5 fm).length),∀ w∈S,¬ Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
    intro r hr_lt q hc_lt w e9 ea
    have:=(b1 r hr_lt q hc_lt).2 ⟨w,e9,ea⟩
    rw[ex,AD] at this;exact bN this
  exact Y1 d2 v a1 hS k
 | false => exact Y2 fx fy b1 cb v a1 hS k
lemma D0 {m:ℕ} {v:J WS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {k:J XS->O} (hk:∀ s,k s=true->∃ c' w',ret c' w'=true)
  (h:p4 m v cur ws ret k=true):∃ c' w',ret c' w'=true:=by
 have a1:∀ o l (e:J XS->O),n3 o l e=true->∃ s,e s=true:=by
  intro o l;induction l with
  | nil => intro e q;exact ⟨[],q⟩
  | cons w t ih =>
    intro e q
    have z:n3 o (w :: t) e=@rec (fun _=>O) (n3 o t fun j=>e (⟨w,a9 (land w.sp o) %GAllY,g3 (land w.sp o),a9 (land w.sp o)⟩ :: j)) (n3 o t fun j=>e (⟨w,0,0,0⟩ :: j))
      (beq (land w.sp o) 0):=by
     unfold n3;dsimp only;rw[b8];cases beq (land w.sp o) 0<;>simp only[b8]<;>rfl
    rw[z] at q;cases hu:beq (land w.sp o) 0<;>rw[hu] at q
    {obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩};{obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩}
 have a0:∀ l (e:J XS->O),M6 l e=true->∃ s,e s=true:=by
  intro l;induction l with
  | nil => intro e q;exact ⟨[],q⟩
  | cons w t ih => intro e q;obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩
 unfold p4 at h;cases hp:H4 m v 0 0 with
 | mk z1 z2 =>
  rw[hp] at h;dsimp only at h;cases hz:beq z1 m<;>simp only[hz,b8] at h
  {exact ⟨cur,ws,h⟩}
  · cases ho:beq (xor z1 z2) 0<;>simp only[ho] at h
    {obtain ⟨s,x⟩:=a1 _ v k h;exact hk s x};{obtain ⟨s,x⟩:=a0 v k h;exact hk s x}
structure E5 (tm fm : ℕ) (S : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (a : XS) : Prop where
 mem:a.w.tt∈S
 ws:p7 tm fm a.w
 hx:∀ r,a.x.testBit r=true->∃ hr:r<(a5 tm).length,∃ ci,∃ hc:ci<(a5 fm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
 hy:∀ ci,a.y.testBit ci=true->∃ hc:ci<(a5 fm).length,∃ r,∃ hr:r<(a5 tm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
def b9 (tm fm:ℕ) (S:I ℕ) (c:ℕ->ℕ->ℕ->Prop) (a:XS):Prop:=E5 tm fm S c a/\a.xs=a6 a.x (a3 tm)
lemma b9.of_XOk {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {s:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S hi f s c Pi) {a:XS} (x:a.w.tt∈S) (j:S3 tm fm S a) :
  b9 tm fm S s a:=by
 refine ⟨⟨x,j.1,fun r hr=>?_,fun z hc=>?_⟩,j.2.1⟩;{obtain ⟨e,z,h,m⟩:=(j.2.2.1 r).1 hr;have t:=((b7 tm _).1 (gM e)).2;have v:=((b7 fm _).1 (gM h)).2;exact ⟨e,z,h,q.uq_env ⟨t,v⟩ m⟩};{obtain ⟨h,r,e,m⟩:=(j.2.2.2 z).1 hc;have t:=((b7 tm _).1 (gM e)).2;have v:=((b7 fm _).1 (gM h)).2;exact ⟨h,r,e,q.uq_env ⟨t,v⟩ m⟩}
lemma j8 {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {h:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (e:KS tm fm S hi f h c Pi) {a b:XS} (m:E5 tm fm S h a) (hb:E5 tm fm S h b)
  (q:a.w.tt≠b.w.tt) (j:x4 a b=true):c a.w.tt≠c b.w.tt:=by
 unfold x4 at j;cases hx:beq (land a.x b.x) 0;{simp only[hx] at j;cases hy:beq (land a.y b.y) 0;{obtain ⟨r,a0,v⟩:=k8 hx;obtain ⟨ci,z,t⟩:=k8 hy;obtain ⟨hr,ci1,_,e1⟩:=m.hx r a0;obtain ⟨_,ci2,_,e2⟩:=hb.hx r v;obtain ⟨hc,r1,_,e3⟩:=m.hy ci z;obtain ⟨_,r2,_,e4⟩:=hb.hy ci t;have ea:=e.fk a.w.tt m.mem _ _ _ _ e1 e3;have eb:=e.fk b.w.tt hb.mem _ _ _ _ e2 e4;exact fun s=>e.s1 a.w.tt m.mem b.w.tt hb.mem q s _ _ ea eb};{simp only[hy] at j;exact bN j}};{simp only[hx] at j;exact bN j}
lemma bz {tm fm r:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {j:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S r f j c Pi) {a b:XS} (t:E5 tm fm S j a) (hb:E5 tm fm S j b)
  (m:c a.w.tt=c b.w.tt):dt a b=false:=by
 unfold dt;cases h:beq a.w.tt b.w.tt;{simp only[h];cases s:x4 a b;{rfl};{exfalso;exact j8 q t hb (fun e=>by rw[e,AS] at h;exact bN h) s m}};{rfl}
lemma t7 {tm fm hi h:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (r:KS tm fm S hi f e c Pi) {a:XS} {m:J XS} (ha:E5 tm fm S e a) (q:c a.w.tt=h)
  (s:∀ u∈m,E5 tm fm S e u/\c u.w.tt=h):g5 a m=false:=by
 induction m with
 | nil => rfl
 | cons u t ih => change @rec (fun _=>O) (g5 a t) true (dt a u)=false;obtain ⟨z,j⟩:=s u (by simp);rw[bz r ha z (q.trans j.symm)];exact ih (fun x v=>s x (by simp[v]))
lemma t5 {tm fm hi q:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {h:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (v:KS tm fm S hi f h c Pi) {r:J XS} (e:∀ u∈r,E5 tm fm S h u/\c u.w.tt=q) :
  ∀ m,(∀ u∈m,E5 tm fm S h u/\c u.w.tt=q)->C3 r m=false:=by
 induction r with
 | nil => intro _ _;rfl
 | cons a t ih => intro m s;change @rec (fun _=>O) (@rec (fun _=>O) (C3 t (a :: m)) true (g5 a m)) (C3 t m) (beq a.x 0)=false;obtain ⟨z,j⟩:=e a (by simp);cases hx:beq a.x 0;{simp only[hx,t7 v z j s];exact ih (fun u hu=>e u (by simp[hu])) (a :: m) (fun u hu=>by rcases mC1 hu with rfl|hu;exact ⟨z,j⟩;exact s u hu)};{exact ih (fun u hu=>e u (by simp[hu])) m s}
lemma bg {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {z:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (s:KS tm fm S 0 f z c Pi) {xs:J XS} (j:(xs.map (fun e=>e.w.tt)).Nodup) (q:∀ u∈xs,E5 tm fm S z u) :
  ∀ m,(∀ u∈m,E5 tm fm S z u)->(∀ u∈xs,∀ v∈m,u.w.tt≠v.w.tt)->bj xs m=false:=by
 induction xs with
 | nil => intro _ _ _;rfl
 | cons a t ih =>
  intro m hm h;rw[BM,BU] at j;have ha:=q a (by simp);have a2:c a.w.tt=0:=Nat.le_zero.1 (s.lab a.w.tt ha.mem)
  have r:C4 a m=false:=by
   clear ih j q
   induction m with
   | nil => rfl
   | cons u ms ihm => change @rec (fun _=>O) (C4 a ms) true (x4 a u)=false;have hu:=hm u (by simp);have a1:c u.w.tt=0:=Nat.le_zero.1 (s.lab u.w.tt hu.mem);have a0:a.w.tt≠u.w.tt:=h a (by simp) u (by simp);cases hh:x4 a u;{exact ihm (fun x hx=>hm x (by simp[hx])) (fun x hx y hy=>h x hx y (by simp[hy]))};{exfalso;exact j8 s ha hu a0 hh (a2.trans a1.symm)}
  change @rec (fun _=>O) (@rec (fun _=>O) (bj t (a :: m)) true (C4 a m)) (bj t m) (beq a.x 0)=false;cases hx:beq a.x 0;{simp only[hx,r];refine ih j.2 (fun u hu=>q u (by simp[hu])) (a :: m) (fun u hu=>by rcases mC1 hu with rfl|hu;exact ha;exact hm u hu) (fun u hu v hv=>by rcases mC1 hv with rfl|hv;exact fun e=>j.1 (e▸mM hu);exact h u (by simp[hu]) v hv)};{exact ih j.2 (fun u hu=>q u (by simp[hu])) m hm (fun u hu v hv=>h u (by simp[hu]) v hv)}
structure d4 (tm fm hi : ℕ) (Pi : ℕ->ℕ->ℕ->Prop) (Xhc Xhs Yh : ℕ) : Prop where
 hxs:Xhs=a6 Xhc (a3 tm)
 hy_lt:Yh<2^GC
 hx:∀ r,Xhc.testBit r=true->∃ hr:r<(a5 tm).length,∃ f,Pi hi ((a5 tm)[r]) f
 hy:∀ ci,Yh.testBit ci=true->∃ hc:ci<(a5 fm).length,∃ t,Pi hi t ((a5 fm)[ci])
structure V4 (tm fm hi : ℕ) (S P : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (c : ℕ->ℕ) (Pi : ℕ->ℕ->ℕ->Prop)
  (fr d0 sHi:J XS) (Xhc Xhs Yh covSHi cov0:ℕ):Prop where
 ndF:(fr.map (fun e=>e.w.tt)).Nodup
 nd0:(d0.map (fun e=>e.w.tt)).Nodup
 ndH:(sHi.map (fun e=>e.w.tt)).Nodup
 hfr:∀ e∈fr,b9 tm fm S env e/\(c e.w.tt=0\/c e.w.tt=hi)
 hd0:∀ e∈d0,b9 tm fm S env e/\c e.w.tt=0
 hsH:∀ e∈sHi,b9 tm fm S env e/\c e.w.tt=hi
 f5:∀ e∈fr,∀ u∈d0,e.w.tt≠u.w.tt
 f6:∀ e∈fr,∀ u∈sHi,e.w.tt≠u.w.tt
 f7:∀ x∈S,x∉P->c x=0->∃ e∈d0++fr,e.w.tt=x
 f8:∀ x∈S,x∉P->c x=hi->∃ e∈sHi++fr,e.w.tt=x
 f9:d4 tm fm hi Pi Xhc Xhs Yh
 fe:∀ e∈sHi,∀ k,e.w.sp.testBit k=true->covSHi.testBit k=true
 f4:∀ x∈S,(x∈P\/c x=hi)->∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
  y8 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->cov0.testBit (GS*r+ci)=true
lemma d4.or_wire {tm fm j q:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {b1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (b0:KS tm fm S j f b1 c Pi) (c1:1≤q) (fy:(a5 fm).length≤GC) {bh b2 Yh:ℕ} (h:d4 tm fm q Pi bh b2 Yh) {e:XS} (v:b9 tm fm S b1 e) (a2:c e.w.tt=q) :
   d4 tm fm q Pi (bh|||e.x) (b2|||e.xs) (Yh|||e.y):=by
 refine ⟨by rw[u8,← h.hxs,← v.2],?_,fun r' a1=>?_,fun ci' ax=>?_⟩
 · have z:e.y<2^GC:=by
    by_contra c0;have bs:e.y/2^GC≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG c0⟩;obtain ⟨j,hj⟩:∃ j,(e.y/2^GC).testBit j=true:=(by by_contra t;push Not at t;exact bs (tE fun j=>by rw[AD];cases hb:(e.y/2^GC).testBit j;rfl;exact absurd hb (t j)));rw[Nat.testBit_div_two_pow,BF] at hj;obtain ⟨s,_⟩:=v.1.hy (GC+j) hj;omega
   exact Nat.or_lt_two_pow h.hy_lt z
 {rw[AB,AF] at a1;rcases a1 with h1|h2;{exact h.hx r' h1};{obtain ⟨a0,ci,_,m⟩:=v.1.hx r' h2;exact ⟨a0,(a5 fm)[ci],a2▸b0.s2 e.w.tt v.1.mem (by omega) _ _ m⟩}};{rw[AB,AF] at ax;rcases ax with h1|h2;{exact h.hy ci' h1};{obtain ⟨s,r,_,m⟩:=v.1.hy ci' h2;exact ⟨s,(a5 tm)[r],a2▸b0.s2 e.w.tt v.1.mem (by omega) _ _ m⟩}}
lemma z9 {tm fm v:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {ax:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (w:KS tm fm S v f ax c Pi) (m:u5 tm fm S P true v f ax c Pi) {b0 z Yh h:ℕ} (f9:d4 tm fm v Pi b0 z Yh) (f4:∀ x∈S,(x∈P\/c x=v)->∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length), y8 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->h.testBit (GS*r+ci)=true) :
  b3 z Yh h=true:=by
 by_contra hf;have c3:b3 (a6 b0 (a3 tm)) Yh h=false:=(by rw[← f9.hxs];cases hb:b3 z Yh h<;>simp_all)
 obtain ⟨r,hr,ci,_,bh,b2,t⟩:=K9 f9.hy_lt c3;obtain ⟨a1,f1,c1⟩:=f9.hx r bh;obtain ⟨a2,t1,c0⟩:=f9.hy ci b2;have bs:=w.fq v _ _ _ _ c1 c0;obtain ⟨y,s,c4,b1,q⟩:=w.s3 v _ _ (m.2.1 rfl) bs;have e:y∈P\/c y=v:=(by by_cases a0:y∈P;{exact lI a0};{rcases m.2.2 y s a0 with h0|⟨_,c2⟩;omega;exact lR c2});have j:=f4 y s e r a1 ci a2 (w.fp y s _ _ q);rw[t] at j;exact bN j
def T0 (cov Xh m:ℕ) (c h:J XS):J XS×J XS×O:=
 List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O)
  (fun fr d0 ch=>(fr,d0,ch))
  (fun e _ j fr d0 ch => @rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (j fr (e :: d0) true) (j (e :: fr) d0 ch) (b3 (lor Xh e.xs) (lor m e.y) cov)) (j (e :: fr) d0 ch) (beq e.x 0))
  c [] h false
lemma ac (cov Xh h:ℕ) (c:J XS) : ∀ fr d0 ch (k:J XS->J XS->O->O), A4 cov Xh h c fr d0 ch k =
   let r:=List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O)
    (fun fr d0 ch=>(fr,d0,ch))
    (fun e _ j fr d0 ch => @rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (j fr (e :: d0) true) (j (e :: fr) d0 ch) (b3 (lor Xh e.xs) (lor h e.y) cov)) (j (e :: fr) d0 ch) (beq e.x 0)) c fr d0 ch
   k r.1 r.2.1 r.2.2:=by
 induction c with
 | nil => intro fr d0 ch k;rfl
 | cons e t j =>
  intro fr d0 ch k
  change @rec (fun _=>O)
   (@rec (fun _=>O) (A4 cov Xh h t fr (e :: d0) true k) (A4 cov Xh h t (e :: fr) d0 ch k) (b3 (lor Xh e.xs) (lor h e.y) cov))
   (A4 cov Xh h t (e :: fr) d0 ch k) (beq e.x 0)=_
  cases m:beq e.x 0;{simp only[m];cases q:b3 (lor Xh e.xs) (lor h e.y) cov<;>simp only[q]<;>exact j _ _ _ k}
  {simp only[m];exact j _ _ _ k}
lemma V6 (cov Xh e:ℕ) (c d0:J XS) (k:J XS->J XS->O->O) : A4 cov Xh e c [] d0 false k =
 let r:=T0 cov Xh e c d0
 k r.1 r.2.1 r.2.2:=ac cov Xh e c [] d0 false k
lemma V5 {tm fm hi:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {a2:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (e7:KS tm fm S hi f a2 c Pi) (c4:u5 tm fm S P true hi f a2 c Pi) (fy:(a5 fm).length≤GC) {z:ℕ} (c3:∀ x∈P,∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),y8 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->z.testBit (GS*r+ci)=true) {fr d0 ax:J XS} {cb a1 Yh s a0:ℕ} (m:V4 tm fm hi S P a2 c Pi fr d0 ax cb a1 Yh s a0) :
  let r:=T0 a0 a1 Yh fr d0
  V4 tm fm hi S P a2 c Pi r.1 r.2.1 ax cb a1 Yh s (z|||(s|||r5 r.1)):=by
 have e6:∀ (l h j:J XS) (ch:O), (l.map (fun e=>e.w.tt)).Nodup->(h.map (fun e=>e.w.tt)).Nodup->(j.map (fun e=>e.w.tt)).Nodup -> (∀ e∈l,∀ u∈h,e.w.tt≠u.w.tt)->(∀ e∈l,∀ u∈j,e.w.tt≠u.w.tt)->(∀ e∈h,∀ u∈j,e.w.tt≠u.w.tt) -> (∀ e∈l,b9 tm fm S a2 e/\(c e.w.tt=0\/c e.w.tt=hi))->(∀ e∈h,b9 tm fm S a2 e/\(c e.w.tt=0\/c e.w.tt=hi))->(∀ e∈j,b9 tm fm S a2 e/\c e.w.tt=0) -> (∀ e∈l,∀ u∈ax,e.w.tt≠u.w.tt)->(∀ e∈h,∀ u∈ax,e.w.tt≠u.w.tt) -> (∀ x∈S,x∉P->c x=0->∃ e∈j++h++l,e.w.tt=x) -> (∀ x∈S,x∉P->c x=hi->∃ e∈ax++h++l,e.w.tt=x) ->
   let res:=List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O) (fun fr d0 ch=>(fr,d0,ch))
     (fun e _ ih fr d0 ch=>@rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (ih fr (e :: d0) true) (ih (e :: fr) d0 ch) (b3 (lor a1 e.xs) (lor Yh e.y) a0)) (ih (e :: fr) d0 ch) (beq e.x 0)) l h j ch
   V4 tm fm hi S P a2 c Pi res.1 res.2.1 ax cb a1 Yh s (z|||(s|||r5 res.1)):=by
  intro l;induction l with
  | nil =>
   intro h j _ _ ndF nd0 _ _ f5 _ hfr hd0 _ f6 f7 f8;dsimp only
   refine ⟨ndF,nd0,m.ndH,hfr,hd0,m.hsH,f5,f6,
     fun x v q hcx=>by simpa using f7 x v q hcx,
     fun x v q hcx=>by simpa using f8 x v q hcx,
     m.f9,m.fe,fun x v e8 r' bh c' bs b0=>?_⟩
   rw[AB,AB,AF,AF];rcases e8 with q|hcx;{exact lI (c3 x q r' bh c' bs b0)}
   · by_cases q:x∈P;{exact lI (c3 x q r' bh c' bs b0)}
     · obtain ⟨w0,e3,rfl⟩:=f8 x v q hcx;simp only[BR,BJ] at e3;have e4:0<GS:=(by norm_num [GS]);have cm:(GS*r'+c')/GS=r':=(by rw[mul_add_div e4,nDL (lTL bs (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have cd:(GS*r'+c') %GS=c':=(by rw[BG,nML (lTL bs (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rcases e3 with hs|hf
       · have dm:w0.w.sp.testBit (GS*r'+c')=true:=by
          rw[(m.hsH w0 hs).1.1.ws.fv fy |>.2,cm,cd];obtain ⟨e2,e1⟩:=((m.hsH w0 hs).1.1.ws.fw bh bs).1 b0;simp[bh,e2,e1]
         exact lR (lI (m.fe w0 hs _ dm))
       · have dm:w0.w.sp.testBit (GS*r'+c')=true:=by
          rw[(hfr w0 hf).1.1.ws.fv fy |>.2,cm,cd];obtain ⟨e2,e1⟩:=((hfr w0 hf).1.1.ws.fw bh bs).1 b0;simp[bh,e2,e1]
         exact lR (lR ((p6 h _).2 ⟨w0,hf,dm⟩))
  | cons e t ih =>
   intro h j ch ndL ndF nd0 b1 b2 cx hL hF h0 c2 cs f7 f8;rw[BM,BU] at ndL;obtain ⟨e0,c1⟩:=hL e (by simp)
   have cc:V4 tm fm hi S P a2 c Pi (List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O) (fun fr d0 ch=>(fr,d0,ch)) (fun e _ ih fr d0 ch=>@rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (ih fr (e :: d0) true) (ih (e :: fr) d0 ch) (b3 (lor a1 e.xs) (lor Yh e.y) a0)) (ih (e :: fr) d0 ch) (beq e.x 0)) t (e :: h) j ch).1
       (List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O) (fun fr d0 ch=>(fr,d0,ch))
       (fun e _ ih fr d0 ch=>@rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (ih fr (e :: d0) true) (ih (e :: fr) d0 ch) (b3 (lor a1 e.xs) (lor Yh e.y) a0)) (ih (e :: fr) d0 ch) (beq e.x 0)) t (e :: h) j ch).2.1 ax cb a1 Yh s
       (z|||(s|||r5 (List.rec (motive:=fun _=>J XS->J XS->O->J XS×J XS×O) (fun fr d0 ch=>(fr,d0,ch))
       (fun e _ ih fr d0 ch=>@rec (fun _=>J XS×J XS×O) (@rec (fun _=>J XS×J XS×O) (ih fr (e :: d0) true) (ih (e :: fr) d0 ch) (b3 (lor a1 e.xs) (lor Yh e.y) a0)) (ih (e :: fr) d0 ch) (beq e.x 0)) t (e :: h) j ch).1)):=
     ih (e :: h) j ch ndL.2
       (nodup_cons.2 ⟨fun hm=>by rw[BL] at hm;obtain ⟨u,hu,d1⟩:=hm;exact b1 e (by simp) u hu d1.symm,ndF⟩) nd0
       (fun a ha u hu=>by rcases mC1 hu with rfl|hu;exact fun c0=>ndL.1 (c0▸mM ha);exact b1 a (by simp[ha]) u hu)
       (fun a ha u hu=>b2 a (by simp[ha]) u hu)
       (fun a ha u hu=>by rcases mC1 ha with rfl|ha;exact b2 a (by simp) u hu;exact cx a ha u hu)
       (fun a ha=>hL a (by simp[ha]))
       (fun a ha=>by rcases mC1 ha with rfl|ha;exact ⟨e0,c1⟩;exact hF a ha) h0
       (fun a ha u hu=>c2 a (by simp[ha]) u hu)
       (fun a ha u hu=>by rcases mC1 ha with rfl|ha;exact c2 a (by simp) u hu;exact cs a ha u hu)
       (fun x v q hcx=>by obtain ⟨w,hw,rfl⟩:=f7 x v q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
       (fun x v q hcx=>by obtain ⟨w,hw,rfl⟩:=f8 x v q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
   dsimp only;cases e9:beq e.x 0
   · simp only[e9];cases ca:b3 (lor a1 e.xs) (lor Yh e.y) a0
     · simp only[ca];have e5:c e.w.tt=0:=(by rcases c1 with h0'|hhi';{exact h0'};{exfalso;have c5:=m.f9.or_wire e7 (c4.2.1 rfl) fy e0 hhi';have d2:=z9 e7 c4 c5 m.f4;rw[no,no] at ca;rw[d2] at ca;exact bN ca})
       exact ih h (e :: j) true ndL.2 ndF (nodup_cons.2 ⟨fun hm=>by rw[BL] at hm;obtain ⟨u,hu,d1⟩:=hm;exact b2 e (by simp) u hu d1.symm,nd0⟩) (fun a ha u hu=>b1 a (by simp[ha]) u hu) (fun a ha u hu=>by rcases mC1 hu with rfl|hu;exact fun c0=>ndL.1 (c0▸mM ha);exact b2 a (by simp[ha]) u hu) (fun a ha u hu=>by rcases mC1 hu with rfl|hu;exact fun c0=>b1 u (by simp) a ha c0.symm;exact cx a ha u hu) (fun a ha=>hL a (by simp[ha])) hF (fun a ha=>by rcases mC1 ha with rfl|ha;exact ⟨e0,e5⟩;exact h0 a ha) (fun a ha u hu=>c2 a (by simp[ha]) u hu) cs (fun x v q hcx=>by obtain ⟨w,hw,rfl⟩:=f7 x v q hcx;simp only[BJ,BK] at hw ⊢;exact ⟨w,by tauto,rfl⟩)
         (fun x v q hcx=>by
          obtain ⟨w,hw,rfl⟩:=f8 x v q hcx;simp only[BJ,BK] at hw ⊢;rcases hw with (hw|hw)|(rfl|hw);{exact ⟨w,lI (lI hw),rfl⟩};{exact ⟨w,lI (lR hw),rfl⟩}
          · have:=c4.2.1 rfl;omega
          · exact ⟨w,lR hw,rfl⟩)
     {exact cc}
   {exact cc}
 exact e6 fr [] d0 false m.ndF List.nodup_nil m.nd0 (by simp) m.f5 (by simp) m.hfr (by simp) m.hd0 m.f6 (by simp) (fun x v q hcx=>by simpa using m.f7 x v q hcx) (fun x v q hcx=>by simpa using m.f8 x v q hcx)
def T7 (e:ℕ) (c:ℕ->ℕ) (cm:K1):Prop:=
 (∀ x∈cm.a,∀ y∈cm.a,c x.w.tt=c y.w.tt) /\
 (∀ x∈cm.b,∀ y∈cm.b,c x.w.tt=c y.w.tt) /\
 (∀ x∈cm.a,∀ y∈cm.b,c x.w.tt≠c y.w.tt) /\
 (∀ x∈cm.a,c x.w.tt=0\/c x.w.tt=e) /\
 (∀ x∈cm.b,c x.w.tt=0\/c x.w.tt=e)
def A6 (cm:K1):Prop:=
 (cm.b=[]->cm.a.length=1) /\
 (cm.b≠[]->(∀ x∈cm.a,∃ y∈cm.b,x4 x y=true)/\(∀ y∈cm.b,∃ x∈cm.a,x4 y x=true))
lemma er (a b:XS):x4 a b=x4 b a:=by unfold x4;simp only[nl];rw[Nat.and_comm a.x b.x,Nat.and_comm a.y b.y]
lemma E1 {α:Type*} {l:J α} {x y:α} (h:l.length=1) (e:x∈l) (c:y∈l):x=y:=by
 cases l with
 | nil => simp at h
 | cons a t =>
  cases t with
  | nil => simp at e c;rw[e,c]
  | cons _ _ => simp at h
lemma s0 {f:XS} {m:J XS} (h:C4 f m=true):∃ e∈m,x4 f e=true:=by
 induction m with
 | nil => exact bN h
 | cons e t ih => change @rec (fun _=>O) (C4 f t) true (x4 f e)=true at h;cases j:x4 f e;{rw[j] at h;obtain ⟨u,q,c⟩:=ih h;exact ⟨u,by simp[q],c⟩};{exact ⟨e,by simp,j⟩}
lemma bx {onOdd:O} {k:J K1->O} (e:onOdd=true->False) (f:XS) (j:J K1) :
  ∀ a b r,A3 onOdd k f j a b r=true->∃ cs',k cs'=true:=by
 induction j with
 | nil => intro a b r h;exact ⟨⟨a,b⟩ :: r,h⟩
 | cons c t ih =>
  intro a b r h
  change @rec (fun _=>O)
   (@rec (fun _=>O) (A3 onOdd k f t a b (c :: r)) (A3 onOdd k f t (j6 c.a a) (j6 c.b b) r) (C4 f c.b))
   (@rec (fun _=>O) (A3 onOdd k f t (j6 c.b a) (j6 c.a b) r) onOdd (C4 f c.b))
   (C4 f c.a)=true at h
  cases m:C4 f c.a<;>cases hb:C4 f c.b<;>simp only[m,hb] at h
  {exact ih a b (c :: r) h};{exact ih (j6 c.a a) (j6 c.b b) r h};{exact ih (j6 c.b a) (j6 c.a b) r h};{exact False.elim (e h)}
def a8 (c:J K1):J XS:=c.flatMap (fun cm=>cm.a++cm.b)
lemma U9 {tm fm hi:ℕ} {S:I ℕ} {f0:ℕ->ℕ->ℕ} {e6:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ec:KS tm fm S hi f0 e6 c Pi) (g1:1≤hi) (onOdd:O) (k:J K1->O) (f:XS) (b2:E5 tm fm S e6 f) (dm:c f.w.tt=0\/c f.w.tt=hi) : ∀ (cs:J K1) (a b:J XS) (r:J K1), ((a8 cs++a++b++a8 r).map (fun e=>e.w.tt)).Nodup -> (∀ e∈a8 cs++a++b++a8 r,E5 tm fm S e6 e) -> (∀ cm∈cs,T7 hi c cm/\A6 cm)->(∀ cm∈r,T7 hi c cm/\A6 cm) -> T7 hi c ⟨a,b⟩->A6 ⟨a,b⟩->f∈a->(∀ x∈a,c x.w.tt=c f.w.tt)->(∀ x∈b,c x.w.tt≠c f.w.tt) -> ∃ b0,A3 onOdd k f cs a b r=k b0 /\ (a8 b0).Perm (a8 cs++a++b++a8 r) /\
     ∀ cm∈b0,T7 hi c cm/\A6 cm:=by
 intro cs;induction cs with
 | nil => intro a b r _ _ _ c1 c0 a2 _ _ _;refine ⟨⟨a,b⟩ :: r,rfl,?_,fun cm hcm=>?_⟩;{simp only[a8,CX,CA,CY,BS];exact Perm.refl _};{rcases mC1 hcm with rfl|hcm;exact ⟨c0,a2⟩;exact c1 cm hcm}
 | cons cm t ih =>
  intro a b r f3 ew bh c1 c0 a2 cd cx hb_ne;obtain ⟨j,b1⟩:=bh cm (by simp);have z:∀ e∈cm.a++cm.b,e.w.tt≠f.w.tt:=fun e he h=>(by have ff:e∈a8 (cm :: t):=mem_flatMap.2 ⟨cm,by simp,he⟩;have es:=f3;rw[CH,BT] at es;have eq:=es.1;rw[CH,BT] at eq;have ef:=eq.1;rw[CH,BT] at ef;exact ef.2.2 _ (mM ff) _ (mM cd) h);have a1:∀ e∈cm.a++cm.b,E5 tm fm S e6 e:=fun e he=>ew e (by simp only[BJ];exact lI (lI (lI (mem_flatMap.2 ⟨cm,by simp,he⟩))))
  have s:∀ (a' b':J XS) (r':J K1), (a8 t++a'++b'++a8 r').Perm (a8 (cm :: t)++a++b++a8 r) -> ((a8 t++a'++b'++a8 r').map (fun e=>e.w.tt)).Nodup /\ (∀ e∈a8 t++a'++b'++a8 r',E5 tm fm S e6 e):=fun a' b' r' hp =>
    ⟨(hp.map _).nodup_iff.2 f3,fun e he=>ew e (hp.subset he)⟩
  change ∃ b0,@rec (fun _=>O)
    (@rec (fun _=>O) (A3 onOdd k f t a b (cm :: r)) (A3 onOdd k f t (j6 cm.a a) (j6 cm.b b) r) (C4 f cm.b))
    (@rec (fun _=>O) (A3 onOdd k f t (j6 cm.b a) (j6 cm.a b) r) onOdd (C4 f cm.b))
    (C4 f cm.a)=k b0/\_
  cases ha:C4 f cm.a<;>cases hb:C4 f cm.b
  · have c2:(a8 t++a++b++a8 (cm :: r)).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CY]
     have p1:((cm.a++cm.b)++(t.flatMap (fun c=>c.a++c.b)++a++b++r.flatMap (fun c=>c.a++c.b))).Perm
           (t.flatMap (fun c=>c.a++c.b)++a++b++((cm.a++cm.b)++r.flatMap (fun c=>c.a++c.b))):=by
       have:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b)++a++b)
       simpa only[BS] using this.append_right (r.flatMap (fun c=>c.a++c.b))
     simpa only[BS] using p1.symm
    obtain ⟨c3,ax⟩:=s a b (cm :: r) c2
    obtain ⟨b0,ca,c5,c4⟩:=ih a b (cm :: r) c3 ax
     (fun x hx=>bh x (by simp[hx])) (fun x hx=>by rcases mC1 hx with rfl|hx;exact ⟨j,b1⟩;exact c1 x hx)
     c0 a2 cd cx hb_ne
    exact ⟨b0,ca,c5.trans c2,c4⟩
  · obtain ⟨e0,a0,d0⟩:=s0 hb
    have v:cm.b≠[]:=fun h0=>by simp[h0] at a0
    have d2:=j8 ec b2 (a1 e0 (by simp[a0])) (Ne.symm (z e0 (by simp[a0]))) d0
    have e8:∀ x∈cm.b,c x.w.tt≠c f.w.tt:=fun x hx=>by rw[j.2.1 x hx e0 a0];exact d2.symm
    have eb:∀ x∈cm.a,c x.w.tt=c f.w.tt:=fun x hx=>(by have h1:=j.2.2.1 x hx e0 a0;have ey:=j.2.2.2.1 x hx;have d1:=j.2.2.2.2 e0 a0;omega)
    have c2:(a8 t++j6 cm.a a++j6 cm.b b++a8 r).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CY,d5]
     have p1:(cm.a++cm.b++t.flatMap (fun c=>c.a++c.b)++a++b).Perm
           (t.flatMap (fun c=>c.a++c.b)++cm.a++a++cm.b++b):=by
       have q1:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b));have q2:=pAC (l₁:=cm.b) (l₂:=a);have s1:=q1.append_right (a++b);have s2:=(Perm.append_left (t.flatMap (fun c=>c.a++c.b)++cm.a) (q2.append_right b));simp only[BS] at s1 s2 ⊢;exact s1.trans s2
     simpa only[BS] using (p1.append_right (r.flatMap (fun c=>c.a++c.b))).symm
    obtain ⟨c3,ax⟩:=s (j6 cm.a a) (j6 cm.b b) r c2;have m:∀ x∈j6 cm.a a,c x.w.tt=c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (eb x) (cx x));have q:∀ x∈j6 cm.b b,c x.w.tt≠c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (e8 x) (hb_ne x))
    have e5:T7 hi c ⟨j6 cm.a a,j6 cm.b b⟩:=by
     refine ⟨fun x hx y hy=>(m x hx).trans (m y hy).symm, fun x hx y hy=>?_, fun x hx y hy f1=>q y hy (f1.symm.trans (m x hx)),
          fun x hx=>by rw[m x hx];exact dm,
          fun x hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.2 x) (c0.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ey:=hx.elim (j.2.2.2.2 x) (c0.2.2.2.2 x);have fa:=hy.elim (j.2.2.2.2 y) (c0.2.2.2.2 y);omega
    have ch:A6 ⟨j6 cm.a a,j6 cm.b b⟩:=by
     refine ⟨fun h0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) v,fun _=>⟨fun x hx=>?_,fun y hy=>?_⟩⟩;{dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2;{obtain ⟨y,hy,cc⟩:=(b1.2 v).1 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cc⟩};{by_cases bs:b=[];{have ex:=E1 (a2.1 bs) h2 cd;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a0,ex▸d0⟩};{obtain ⟨y,hy,cc⟩:=(a2.2 bs).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cc⟩}}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{obtain ⟨x,hx,cb⟩:=(b1.2 v).2 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cb⟩}
       · have bs:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cb⟩:=(a2.2 bs).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cb⟩
    obtain ⟨b0,ca,c5,c4⟩:=ih (j6 cm.a a) (j6 cm.b b) r c3 ax
     (fun x hx=>bh x (by simp[hx])) c1 e5 ch (by rw[d5];exact mR _ cd) m q
    exact ⟨b0,ca,c5.trans c2,c4⟩
  · obtain ⟨e0,a0,d0⟩:=s0 ha
    have e4:cm.a≠[]:=fun h0=>by simp[h0] at a0
    have d2:=j8 ec b2 (a1 e0 (by simp[a0])) (Ne.symm (z e0 (by simp[a0]))) d0
    have ea:∀ x∈cm.a,c x.w.tt≠c f.w.tt:=fun x hx=>by rw[j.1 x hx e0 a0];exact d2.symm
    have e9:∀ x∈cm.b,c x.w.tt=c f.w.tt:=fun x hx=>(by have h1:=j.2.2.1 e0 a0 x hx;have ey:=j.2.2.2.2 x hx;have d1:=j.2.2.2.1 e0 a0;omega)
    have c2:(a8 t++j6 cm.b a++j6 cm.a b++a8 r).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CY,d5]
     have p1:(cm.a++cm.b++t.flatMap (fun c=>c.a++c.b)++a++b).Perm
           (t.flatMap (fun c=>c.a++c.b)++cm.b++a++cm.a++b):=by
       have q0:=(pAC (l₁:=cm.a) (l₂:=cm.b)).append_right (t.flatMap (fun c=>c.a++c.b)++a++b);have q1:=(pAC (l₁:=cm.b++cm.a) (l₂:=t.flatMap (fun c=>c.a++c.b))).append_right (a++b);have q2:=Perm.append_left (t.flatMap (fun c=>c.a++c.b)++cm.b) ((pAC (l₁:=cm.a) (l₂:=a)).append_right b);simp only[BS] at q0 q1 q2 ⊢;exact (q0.trans q1).trans q2
     simpa only[BS] using (p1.append_right (r.flatMap (fun c=>c.a++c.b))).symm
    obtain ⟨c3,ax⟩:=s (j6 cm.b a) (j6 cm.a b) r c2;have m:∀ x∈j6 cm.b a,c x.w.tt=c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (e9 x) (cx x));have q:∀ x∈j6 cm.a b,c x.w.tt≠c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (ea x) (hb_ne x))
    have e5:T7 hi c ⟨j6 cm.b a,j6 cm.a b⟩:=by
     refine ⟨fun x hx y hy=>(m x hx).trans (m y hy).symm, fun x hx y hy=>?_, fun x hx y hy f1=>q y hy (f1.symm.trans (m x hx)),
          fun x hx=>by rw[m x hx];exact dm,
          fun x hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.1 x) (c0.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ey:=hx.elim (j.2.2.2.1 x) (c0.2.2.2.2 x);have fa:=hy.elim (j.2.2.2.1 y) (c0.2.2.2.2 y);omega
    have ch:A6 ⟨j6 cm.b a,j6 cm.a b⟩:=by
     refine ⟨fun h0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) e4,fun _=>⟨fun x hx=>?_,fun y hy=>?_⟩⟩
     · dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2
       · have v:cm.b≠[]:=fun h0=>by simp[h0] at h1
         obtain ⟨y,hy,cc⟩:=(b1.2 v).2 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cc⟩
       {by_cases bs:b=[];{have ex:=E1 (a2.1 bs) h2 cd;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a0,ex▸d0⟩};{obtain ⟨y,hy,cc⟩:=(a2.2 bs).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cc⟩}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{by_cases e3:cm.b=[];{have f2:=E1 (b1.1 e3) h1 a0;exact ⟨f,by dsimp only;rw[d5];exact mR _ cd,f2▸(er e0 f).trans d0⟩};{obtain ⟨x,hx,cb⟩:=(b1.2 e3).1 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cb⟩}}
       · have bs:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cb⟩:=(a2.2 bs).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cb⟩
    obtain ⟨b0,ca,c5,c4⟩:=ih (j6 cm.b a) (j6 cm.a b) r c3 ax
     (fun x hx=>bh x (by simp[hx])) c1 e5 ch (by rw[d5];exact mR _ cd) m q
    exact ⟨b0,ca,c5.trans c2,c4⟩
  {exfalso;obtain ⟨e1,e7,fr⟩:=s0 ha;obtain ⟨e2,d1,fn⟩:=s0 hb;have g0:=j8 ec b2 (a1 e1 (by simp[e7])) (Ne.symm (z e1 (by simp[e7]))) fr;have ft:=j8 ec b2 (a1 e2 (by simp[d1])) (Ne.symm (z e2 (by simp[d1]))) fn;have fc:=j.2.2.1 e1 e7 e2 d1;have h1:=j.2.2.2.1 e1 e7;have h2:=j.2.2.2.2 e2 d1;omega}
def m0 (j:J K1) (free:J XS) (e:J K1):J XS×J K1:=
 List.rec (motive:=fun _=>J XS->J K1->J XS×J K1) Prod.mk
  (fun c _ h free e => List.rec (motive:=fun _=>J XS×J K1) (h (j6 c.a free) e) (fun _ _ _=>h free (c :: e)) c.b) j free e
lemma K8 (j:J K1):∀ free e (k:J XS->J K1->O),
  u7 j free e k=k (m0 j free e).1 (m0 j free e).2:=by
 induction j with
 | nil => intro free e k;rfl
 | cons c t ih =>
  intro free e k
  cases h:c.b with
  | nil => change List.rec (motive:=fun _=>O) (u7 t (j6 c.a free) e k) (fun _ _ _=>u7 t free (c :: e) k) c.b=_;have h1:m0 (c :: t) free e=m0 t (j6 c.a free) e:=(by unfold m0;simp[h]);simp only[h,h1];exact ih _ _ k
  | cons b0 bs => change List.rec (motive:=fun _=>O) (u7 t (j6 c.a free) e k) (fun _ _ _=>u7 t free (c :: e) k) c.b=_;have h1:m0 (c :: t) free e=m0 t free (c :: e):=(by unfold m0;simp[h]);simp only[h,h1];exact ih _ _ k
def k4 (j:J XS) (c:J XS):J XS:=
 List.rec (motive:=fun _=>J XS->J XS) (fun c=>c)
  (fun e _ h c=>@rec (fun _=>J XS) (h c) (h (e :: c)) (beq e.x 0)) j c
lemma V7 (h:J XS):∀ c (k:J XS->O),x5 h c k=k (k4 h c):=by
 induction h with
 | nil => intro c k;rfl
 | cons e t j => intro c k;change @rec (fun _=>O) (x5 t c k) (x5 t (e :: c) k) (beq e.x 0)=_;have h1:k4 (e :: t) c=@rec (fun _=>J XS) (k4 t c) (k4 t (e :: c)) (beq e.x 0):=rfl;rw[h1];cases beq e.x 0<;>exact j _ k
lemma N3 (r:J K1):∀ free e,(∀ c∈e,c.b≠[]) ->
  let q:=m0 r free e
  (q.1++a8 q.2).Perm (a8 r++free++a8 e) /\
  (∀ c∈q.2,c∈r\/c∈e) /\
  (∀ c∈q.2,c.b≠[]):=by
 induction r with
 | nil => intro free e h;dsimp only[m0,a8,CX,CA];exact ⟨Perm.refl _,fun c hc=>lR hc,h⟩
 | cons cm t ih =>
  intro free e h
  cases j:cm.b with
  | nil => have m:m0 (cm :: t) free e=m0 t (j6 cm.a free) e:=(by unfold m0;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih (j6 cm.a free) e h;refine ⟨h1.trans ?_,fun c hc=>(h2 c hc).imp (mC _) id,h3⟩;simp only[a8,CY,j,BR,d5];have p:=(pAC (l₁:=cm.a) (l₂:=t.flatMap (fun c=>c.a++c.b))).append_right (free++e.flatMap (fun c=>c.a++c.b));simpa only[BS] using p.symm
  | cons b0 bs => have m:m0 (cm :: t) free e=m0 t free (cm :: e):=(by unfold m0;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih free (cm :: e) (fun c hc=>by rcases mC1 hc with rfl|hc;simp[j];exact h c hc);refine ⟨h1.trans ?_,fun c hc=>?_,h3⟩;{simp only[a8,CY];have p:=(pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b)++free)).append_right (e.flatMap (fun c=>c.a++c.b));simpa only[BS] using p.symm};{rcases h2 c hc with s|hnt';{exact lI (mC _ s)};{rcases mC1 hnt' with rfl|hnt';exact lI (by simp);exact lR hnt'}}
lemma M2 (h:J XS):∀ c,
  (k4 h c++h.filter (fun e=>!beq e.x 0)).Perm (h++c):=by
 induction h with
 | nil => intro c;simp[k4]
 | cons e t j => intro c;have h1:k4 (e :: t) c=@rec (fun _=>J XS) (k4 t c) (k4 t (e :: c)) (beq e.x 0):=rfl;rw[h1];cases m:beq e.x 0;{simp only[m,CG,CW,↓reduceIte];exact List.perm_middle.trans ((j c).cons e)};{simp only[m,CG,CV,AJ,↓reduceIte];exact (j (e :: c)).trans pMd}
lemma T3 (c:J XS) :
  (k4 c []++c.filter (fun e=>!beq e.x 0)).Perm c:=by
 simpa only[BR] using M2 c []
lemma V9 (F:ℕ->ℕ->O) (onOdd:O) :
  ∀ l e,r4 F onOdd l e=true->onOdd=true\/∃ v1 v2,F v1 v2=true:=by
 intro l;induction l with
 | nil =>
  intro e h;change u7 e [] [] (fun _ z=>h9 z F)=true at h;rw[K8] at h
  cases r:(m0 e [] []).2 with
  | nil => rw[r] at h;exact lR ⟨1,1,h⟩
  | cons c m =>
   rw[r] at h;cases m with
   | nil =>
    cases j:c.a with
    | nil => simp[h9,j] at h;exact lR ⟨0,0,h⟩
    | cons a0 as =>
     cases as with
     | nil =>
      cases hb:c.b with
      | nil => simp[h9,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs =>
       cases bs with
       | nil => simp[h9,j,hb] at h;exact lR ⟨a0.w.tt,b0.w.tt,h⟩
       | cons _ _ => simp[h9,j,hb] at h;exact lR ⟨a0.w.tt,0,h⟩
     | cons _ _ =>
      cases hb:c.b with
      | nil => simp[h9,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs =>
       cases bs with
       | nil => simp[h9,j,hb] at h;exact lR ⟨b0.w.tt,0,h⟩
       | cons _ _ => simp[h9,j,hb] at h;exact lR ⟨0,0,h⟩
   | cons _ _ => simp[h9] at h;exact lR ⟨0,0,h⟩
 | cons f t ih =>
  intro e h;change @rec (fun _=>O) (A3 onOdd (r4 F onOdd t) f e [f] [] []) (r4 F onOdd t e) (beq f.x 0)=true at h;cases hx:beq f.x 0<;>simp only[hx] at h
  {by_cases q:onOdd=true;{exact lI q};{obtain ⟨v,s⟩:=bx (fun ht=>q ht) f e [f] [] [] h;exact ih v s}};{exact ih e h}
lemma s6 {c e t:ℕ} (h:g8 c e t=false):t≠c:=fun j=>by subst j;unfold g8 at h;rw[AS] at h;cases h1:beq t 1<;>rw[h1] at h<;>exact bN h
lemma K5 {c e t:ℕ} (h:g8 c e t=false):t≠e:=fun j=>by subst j;unfold g8 at h;rw[AS] at h;cases h1:beq c 1<;>cases h2:beq t c<;>rw[h1,h2] at h<;>exact bN h
lemma T4 {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {hg:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (g1:KS tm fm S 1 f hg c Pi) {xs:J XS} (h7:(xs.map (fun e=>e.w.tt)).Nodup) (e2:∀ e∈xs,E5 tm fm S hg e) (F:ℕ->ℕ->O) (onOdd:O) : ∃ v1 v2,r4 F onOdd xs []=F v1 v2 /\ (v1=0->∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) /\
   (∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true):=by
 have fc:∀ e∈xs,c e.w.tt=0\/c e.w.tt=1:=fun e s=>by
  have:=g1.lab e.w.tt (e2 e s).mem;omega
 have fr:∀ (l:J XS) (cs:J K1), ((l.filter (fun e=>!beq e.x 0)++a8 cs).map (fun e=>e.w.tt)).Nodup -> (∀ e∈l,e∈xs)->(∀ e∈a8 cs,e∈xs) -> (∀ cm∈cs,T7 1 c cm/\A6 cm) -> ∃ bh,r4 F onOdd l cs=r4 F onOdd [] bh /\ (a8 bh).Perm (l.filter (fun e=>!beq e.x 0)++a8 cs) /\
     (∀ cm∈bh,T7 1 c cm/\A6 cm):=by
  intro l;induction l with
  | nil => intro cs _ _ _ ew;exact ⟨cs,rfl,Perm.refl _,ew⟩
  | cons e t ih =>
   intro cs ax hl ft ew
   change ∃ bh,@rec (fun _=>O)
     (A3 onOdd (r4 F onOdd t) e cs [e] [] [])
     (r4 F onOdd t cs) (beq e.x 0)=_/\_
   cases hx:beq e.x 0
   · simp only[hx,CG,CW,↓reduceIte,CB] at ax ⊢;have ea:=hl e (by simp);have e6:((a8 cs++[e]++[]++a8 []).map (fun (u:XS)=>u.w.tt)).Nodup:=(by simp only[a8,CX,BR];rw[BM,BU] at ax;have d0:(a8 cs).Sublist (t.filter (fun x=>!beq x.x 0)++a8 cs):=List.sublist_append_right _ _;have ex:=ax.2.sublist (d0.map _);have cx:e.w.tt∉(a8 cs).map (fun (u:XS)=>u.w.tt):=fun hm=>ax.1 ((d0.map _).subset hm);exact ((pAC (l₁:=a8 cs) (l₂:=[e])).map _).nodup_iff.2 (nodup_cons.2 ⟨cx,ex⟩));have g0:T7 1 c ⟨[e],[]⟩:=⟨fun x hx y hy=>by simp at hx hy;rw[hx,hy],by simp,by simp,fun x hx=>by simp at hx;rw[hx];exact fc e ea,by simp⟩;have f2:A6 ⟨[e],[]⟩:=⟨fun _=>rfl,fun h0=>absurd rfl h0⟩
     obtain ⟨g2,hk,d2,h6⟩:=U9 g1 le_rfl onOdd _ e (e2 e ea) (fc e ea) cs [e] [] [] e6
      (fun u hu=>by simp only[a8,CX,BR,BJ,BW] at hu;rcases hu with h1|rfl;exact e2 u (ft u h1);exact e2 u ea)
      ew (by simp) g0 f2 (by simp) (fun x hx=>by simp at hx;rw[hx]) (by simp)
     have dm:(t.filter (fun x=>!beq x.x 0)++a8 g2).Perm (e :: (t.filter (fun x=>!beq x.x 0)++a8 cs)):=(by have p1:(a8 g2).Perm (e :: a8 cs):=(by refine d2.trans ?_;simpa only[a8,CX,BR,BX] using pAC (l₁:=a8 cs) (l₂:=[e]));exact (Perm.append_left _ p1).trans pMd)
     obtain ⟨bh,h4,es,h5⟩:=ih g2 ((dm.map _).nodup_iff.2 ax) (fun u hu=>hl u (by simp[hu]))
      (fun u hu=>by have:=d2.subset hu;simp only[a8,CX,BR,BJ,BW] at this;rcases this with h1|rfl;exact ft u h1;exact ea) h6
     exact ⟨bh,hk.trans h4,es.trans dm,h5⟩
   {simp only[hx,CG,CV,AJ,↓reduceIte] at ax ⊢;exact ih cs ax (fun u hu=>hl u (by simp[hu])) ft ew}
 have e5:((xs.filter (fun e=>!beq e.x 0)++a8 []).map (fun e=>e.w.tt)).Nodup:=(by simp only[a8,CX,BR];exact h7.sublist (filter_sublist.map _));obtain ⟨bh,f0,c1,ey⟩:=fr xs [] e5 (fun _ h=>h) (by simp[a8]) (by simp);set pr:=m0 bh [] [];obtain ⟨e4,c3,d1⟩:=N3 bh [] [] (by simp);have a2:∀ e∈a8 pr.2,e∈xs.filter (fun x=>!beq x.x 0):=fun e s=>(by obtain ⟨cm,cd,hc⟩:=mem_flatMap.1 s;have f1:cm∈bh:=(c3 cm cd).elim id (fun h0=>by simp at h0);have hm:=c1.subset (mem_flatMap.2 ⟨cm,f1,hc⟩);simpa only[a8,CX,BR] using hm);have j:∀ e∈a8 pr.2,e∈xs:=fun e s=>(mem_filter.1 (a2 e s)).1;have c4:∀ e∈a8 pr.2,e.w.tt≠0:=fun e s h0=>(by have gk:e.x≠0:=(by have hf:=(mem_filter.1 (a2 e s)).2;intro hx0;rw[hx0] at hf;simp at hf);obtain ⟨r,hr⟩:∃ r,e.x.testBit r=true:=(by by_contra fn;push Not at fn;exact gk (tE fun r=>by rw[AD];cases hb:e.x.testBit r;rfl;exact absurd hb (fn r)));obtain ⟨_,ci,_,h8⟩:=(e2 e (j e s)).hx r hr;have f3:=(g1.fp e.w.tt (e2 e (j e s)).mem _ _ h8).1;rw[h0,AD] at f3;exact bN f3);have e0:((a8 pr.2).map (fun e=>e.w.tt)).Nodup:=(by have e8:(pr.1++a8 pr.2).Perm (xs.filter (fun e=>!beq e.x 0)):=(by refine e4.trans ?_;simpa only[a8,CX,BR] using c1);have cc:=(e8.map _).nodup_iff.2 (h7.sublist (filter_sublist.map _));rw[CH,BT] at cc;exact cc.2.1);have c0:∀ cm∈pr.2,A6 cm:=fun cm cd=>((c3 cm cd).elim (ey cm) (fun h0=>by simp at h0)).2;rw[f0];change ∃ v1 v2,u7 bh [] [] (fun _ nt=>h9 nt F)=F v1 v2/\_;rw[K8]
 cases c5:pr.2 with
 | nil => refine ⟨1,1,rfl,fun h=>by omega,fun u hu=>?_⟩;simp[g8] at hu
 | cons cm1 gc =>
  cases gc with
  | nil =>
   have hE:=c0 cm1 (by rw[c5];simp);have hb_ne:=d1 cm1 (by rw[c5];simp);have q:((cm1.a++cm1.b).map (fun e=>e.w.tt)).Nodup:=(by simpa only[a8,c5,CY,CX,BR] using e0);rw[CH,BT] at q;have m:∀ e∈cm1.a++cm1.b,e∈xs:=fun e s=>j e (by simp[a8,c5,s]);have ch:∀ e∈cm1.a++cm1.b,e.w.tt≠0:=fun e s=>c4 e (by simp[a8,c5,s])
   cases ha:cm1.a with
   | nil =>
     exfalso
     cases hb:cm1.b with
     | nil => exact hb_ne hb
     | cons b0 bs => obtain ⟨x,hx,_⟩:=(hE.2 hb_ne).2 b0 (by simp[hb]);simp[ha] at hx
   | cons a0 as =>
     cases as with
     | nil =>
      cases hb:cm1.b with
      | nil => exact absurd hb hb_ne
      | cons b0 bs =>
       cases bs with
       | nil => refine ⟨a0.w.tt,b0.w.tt,by simp[h9,ha,hb],fun h0=>absurd h0 (ch a0 (by simp[ha])),fun u hu=>?_⟩;have e3:u≠a0.w.tt:=s6 hu;have e7:u≠b0.w.tt:=K5 hu;obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a0 (by simp[ha]);rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a0,m a0 (by simp[ha]),b0,m b0 (by simp[hb]), q.2.2 _ (by simp[ha]) _ (by simp[hb]),Ne.symm e3,Ne.symm e7,hh⟩
       | cons b1 bs' => refine ⟨a0.w.tt,0,by simp[h9,ha,hb],fun h0=>absurd h0 (ch a0 (by simp[ha])),fun u hu=>?_⟩;have e3:u≠a0.w.tt:=s6 hu;have ca:=q.2.1;rw[hb,BM,BU] at ca;have eb:b0.w.tt≠b1.w.tt:=fun s=>ca.1 (s▸mM (by simp));have ⟨b',v,ec⟩:∃ b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],fun h1=>eb (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨x,hx,hh⟩:=(hE.2 hb_ne).2 b' v;rw[ha,BW] at hx;rw[hx] at hh;exact ⟨b',m b' (by simp[v]),a0,m a0 (by simp[ha]), fun s=>q.2.2 _ (by simp[ha]) _ (mM v) s.symm,ec,Ne.symm e3,hh⟩
     | cons a1 as' =>
      cases hb:cm1.b with
      | nil => exact absurd hb hb_ne
      | cons b0 bs =>
       cases bs with
       | nil => refine ⟨b0.w.tt,0,by simp[h9,ha,hb],fun h0=>absurd h0 (ch b0 (by simp[hb])),fun u hu=>?_⟩;have e7:u≠b0.w.tt:=s6 hu;have cb:=q.1;rw[ha,BM,BU] at cb;have ef:a0.w.tt≠a1.w.tt:=fun s=>cb.1 (s▸mM (by simp));have ⟨a',z,eq⟩:∃ a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],fun h1=>ef (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a' z;rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a',m a' (by simp[z]),b0,m b0 (by simp[hb]), q.2.2 _ (mM z) _ (by simp[hb]),eq,Ne.symm e7,hh⟩
       | cons b1 bs' => have b2:∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=(by intro u;by_cases e3:u∈cm1.a.map (fun e=>e.w.tt);{have e7:u∉cm1.b.map (fun e=>e.w.tt):=fun hn=>q.2.2 u e3 u hn rfl;have cb:=q.1;rw[ha,BM,BU] at cb;have ef:a0.w.tt≠a1.w.tt:=fun s=>cb.1 (s▸mM (by simp));have ⟨a',z,eq⟩:∃ a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],fun h1=>ef (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨b',v,hh⟩:=(hE.2 hb_ne).1 a' z;exact ⟨a',m a' (by simp[z]),b',m b' (by simp[v]), q.2.2 _ (mM z) _ (mM v), eq,fun s=>e7 (s▸mM v),hh⟩};{have ca:=q.2.1;rw[hb,BM,BU] at ca;have eb:b0.w.tt≠b1.w.tt:=fun s=>ca.1 (s▸mM (by simp));have ⟨b',v,ec⟩:∃ b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],fun h1=>eb (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨a',z,hh⟩:=(hE.2 hb_ne).2 b' v;exact ⟨b',m b' (by simp[v]),a',m a' (by simp[z]), fun s=>q.2.2 _ (mM z) _ (mM v) s.symm, ec,fun s=>e3 (s▸mM z),hh⟩});exact ⟨0,0,by simp[h9,ha,hb],fun _=>b2,fun u _=>b2 u⟩
  | cons cm2 rest' =>
   have b2:∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=by
     intro u;have c2:(((cm1.a++cm1.b)++(cm2.a++cm2.b)).map (fun e=>e.w.tt)).Nodup:=(by have d0:((cm1.a++cm1.b)++(cm2.a++cm2.b)).Sublist (a8 pr.2):=(by simp only[a8,c5,CY];simpa only[BS] using List.sublist_append_left ((cm1.a++cm1.b)++(cm2.a++cm2.b)) (rest'.flatMap (fun c=>c.a++c.b)));exact e0.sublist (d0.map _));rw[CH,BT] at c2
     have e9:∀ (cm:K1),cm∈pr.2->((cm.a++cm.b).map (fun e=>e.w.tt)).Nodup->u∉(cm.a++cm.b).map (fun e=>e.w.tt) ->
       ∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=by
      intro cm cd fa hu;have ff:=d1 cm cd;have hp:=c0 cm cd;rw[CH,BT] at fa
      cases hb:cm.b with
      | nil => exact absurd hb ff
      | cons b0 bs => obtain ⟨a0,hd,hh⟩:=(hp.2 ff).2 b0 (by simp[hb]);have e1:a0∈cm.a++cm.b:=mL _ hd;have hb_mem:b0∈cm.a++cm.b:=mR _ (by simp[hb]);exact ⟨b0,j b0 (mem_flatMap.2 ⟨cm,cd,hb_mem⟩), a0,j a0 (mem_flatMap.2 ⟨cm,cd,e1⟩), fun s=>fa.2.2 _ (mM hd) _ (by simp[hb]) s.symm, fun s=>hu (s▸mM hb_mem), fun s=>hu (s▸mM e1),hh⟩
     by_cases gs:u∈(cm1.a++cm1.b).map (fun e=>e.w.tt);{exact e9 cm2 (by simp[c5]) c2.2.1 (fun hj=>c2.2.2 u gs u hj rfl)};{exact e9 cm1 (by simp[c5]) c2.1 gs}
   exact ⟨0,0,by simp[h9],fun _=>b2,fun u _=>b2 u⟩
lemma Y8 (f:XS) (m:J XS):∀ (k:J XS->O),J2 f m k=k (m.filter (x4 f)):=by
 induction m with
 | nil => intro k;rfl
 | cons e t ih => intro k;change @rec (fun _=>O) (J2 f t k) (J2 f t (fun r=>k (e :: r))) (x4 f e)=_;cases h:x4 f e;{simp only[h,CG,AJ,↓reduceIte];exact ih k};{simp only[h,CG,↓reduceIte];exact ih (fun r=>k (e :: r))}
lemma cr {m:J XS} (c:(m.map (fun e=>e.w.tt)).Nodup) (h:gb m=true) :
  ∃ a∈m,∃ b∈m,a.w.tt≠b.w.tt/\x4 a b=true:=by
 induction m with
 | nil => exact bN h
 | cons f t ih =>
  rw[BM,BU] at c
  cases t with
  | nil => exact bN h
  | cons u t1 => change @rec (fun _=>O) (gb (u :: t1)) true (C4 f (u :: t1))=true at h;cases r:C4 f (u :: t1);{rw[r] at h;obtain ⟨a,v,b,hb,j,q⟩:=ih c.2 h;exact ⟨a,mC _ v,b,mC _ hb,j,q⟩};{obtain ⟨b,hb,q⟩:=s0 r;exact ⟨f,by simp,b,mC _ hb,fun s=>c.1 (s▸mM hb),q⟩}
lemma av {m:J XS} (j:(m.map (fun e=>e.w.tt)).Nodup) (h:cg m=true) : ∃ a∈m,∃ b∈m,∃ c∈m,a.w.tt≠b.w.tt/\a.w.tt≠c.w.tt/\b.w.tt≠c.w.tt /\
   x4 a b=true/\x4 a c=true/\x4 b c=true:=by
 induction m with
 | nil => exact bN h
 | cons f t ih =>
  rw[BM,BU] at j
  cases t with
  | nil => exact bN h
  | cons x t1 =>
   cases t1 with
   | nil => exact bN h
   | cons u2 t2 => change @rec (fun _=>O) (cg (x :: u2 :: t2)) true (J2 f (x :: u2 :: t2) gb)=true at h;rw[Y8] at h;cases hf:gb ((x :: u2 :: t2).filter (x4 f));{rw[hf] at h;obtain ⟨a,ha,b,hb,c,hc,h1,h2,h3,e1,e2,e3⟩:=ih j.2 h;exact ⟨a,mC _ ha,b,mC _ hb,c,mC _ hc,h1,h2,h3,e1,e2,e3⟩};{have q:=j.2.sublist ((filter_sublist (p:=x4 f)).map _);obtain ⟨b,hb,c,hc,a1,r⟩:=cr q hf;obtain ⟨v,a0⟩:=mem_filter.1 hb;obtain ⟨s,z⟩:=mem_filter.1 hc;exact ⟨f,by simp,b,mC _ v,c,mC _ s, fun he=>j.1 (he▸mM v), fun he=>j.1 (he▸mM s),a1,a0,z,r⟩}
lemma au {m:J XS} (j:(m.map (fun e=>e.w.tt)).Nodup) (h:cf m=true) : ∃ a∈m,∃ b∈m,∃ c∈m,∃ d∈m, a.w.tt≠b.w.tt/\a.w.tt≠c.w.tt/\a.w.tt≠d.w.tt/\b.w.tt≠c.w.tt/\b.w.tt≠d.w.tt/\c.w.tt≠d.w.tt /\
   x4 a b=true/\x4 a c=true/\x4 a d=true/\x4 b c=true/\x4 b d=true/\x4 c d=true:=by
 induction m with
 | nil => exact bN h
 | cons f t ih =>
  rw[BM,BU] at j
  cases t with
  | nil => exact bN h
  | cons u1 t1 =>
   cases t1 with
   | nil => exact bN h
   | cons u2 t2 =>
    cases t2 with
    | nil => exact bN h
    | cons u3 t3 => change @rec (fun _=>O) (cf (u1 :: u2 :: u3 :: t3)) true (J2 f (u1 :: u2 :: u3 :: t3) cg)=true at h;rw[Y8] at h;cases hf:cg ((u1 :: u2 :: u3 :: t3).filter (x4 f));{rw[hf] at h;obtain ⟨a,ha,b,hb,c,hc,d,hd,r⟩:=ih j.2 h;exact ⟨a,mC _ ha,b,mC _ hb,c,mC _ hc,d,mC _ hd,r⟩};{have q:=j.2.sublist ((filter_sublist (p:=x4 f)).map _);obtain ⟨b,hb,c,hc,d,hd,b1,b0,ax,ebc,ebd,ecd⟩:=av q hf;obtain ⟨z,a2⟩:=mem_filter.1 hb;obtain ⟨x,a1⟩:=mem_filter.1 hc;obtain ⟨v,a0⟩:=mem_filter.1 hd;exact ⟨f,by simp,b,mC _ z,c,mC _ x,d,mC _ v, fun s=>j.1 (s▸mM z), fun s=>j.1 (s▸mM x), fun s=>j.1 (s▸mM v), b1,b0,ax,a2,a1,a0,ebc,ebd,ecd⟩}
lemma ce {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {q:ℕ->ℕ->ℕ->Prop} {b1:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (m:KS tm fm S 2 f q b1 Pi) {v:J XS} (x:(v.map (fun e=>e.w.tt)).Nodup)
  (j:∀ e∈v,E5 tm fm S q e) (h:cf v=true):False:=by
 obtain ⟨a,t,b,hb,c,s,d,r,b0,ax,a2,a1,a0,z,eab,eac,ead,ebc,ebd,ecd⟩:=au x h;have la:=m.lab a.w.tt (j a t).mem;have lb:=m.lab b.w.tt (j b hb).mem;have lc:=m.lab c.w.tt (j c s).mem;have ld:=m.lab d.w.tt (j d r).mem;have nab:=j8 m (j a t) (j b hb) b0 eab;have nac:=j8 m (j a t) (j c s) ax eac;have jp:=j8 m (j a t) (j d r) a2 ead;have nbc:=j8 m (j b hb) (j c s) a1 ebc;have nbd:=j8 m (j b hb) (j d r) a0 ebd;have ncd:=j8 m (j c s) (j d r) z ecd;omega
lemma K0 (all m:J XS) : ∀ k:J XS->J XS->O,
    ∃ js c,p5 all m k=k js c/\(js++c).Perm m:=by
 induction m with
 | nil => intro k;exact ⟨[],[],rfl,Perm.refl _⟩
 | cons e t ih =>
  intro k
  change ∃ js c,@rec (fun _=>O)
    (@rec (fun _=>O) (p5 all t (fun js fr=>k js (e :: fr))) (p5 all t (fun js fr=>k (e :: js) fr)) (g5 e all))
    (p5 all t (fun js fr=>k js (e :: fr))) (beq e.x 0)=k js c/\_
  cases q:beq e.x 0
  · simp only[q];cases r:g5 e all<;>simp only[r]
    {obtain ⟨js,fr,h,j⟩:=ih (fun js fr=>k js (e :: fr));exact ⟨js,e :: fr,h,List.perm_middle.trans (j.cons e)⟩};{obtain ⟨js,fr,h,j⟩:=ih (fun js fr=>k (e :: js) fr);exact ⟨e :: js,fr,h,j.cons e⟩}
  {simp only[q];obtain ⟨js,fr,h,j⟩:=ih (fun js fr=>k js (e :: fr));exact ⟨js,e :: fr,h,List.perm_middle.trans (j.cons e)⟩}
def dj (c:ℕ):J (XS×ℕ)->Prop
  | [] => True
  | (_,cR) :: t => (∀ k,cR.testBit k=true ↔ c.testBit k=true\/(r5 (t.map fst)).testBit k=true)/\dj c t
lemma W1 (c:ℕ) (js:J XS) : ∀ k:J (XS×ℕ)->ℕ->O, ∃ e s,Q3 c js k=k e s /\ e.map fst=js /\ (∀ b,s.testBit b=true ↔ c.testBit b=true\/(r5 js).testBit b=true) /\
  dj c e:=by
 induction js with
 | nil => intro k;exact ⟨[],c,rfl,rfl,fun b => by simp[r5],trivial⟩
 | cons a t ih => intro k;obtain ⟨e,s,q,h,j,m⟩:=ih (fun e s=>st (lor s a.w.sp) fun s'=>k ((a,s) :: e) s');refine ⟨(a,s) :: e,lor s a.w.sp,by change Q3 c t _=_;rw[q,b8],by simp[h],fun b=>?_,⟨fun b=>by rw[h];exact j b,m⟩⟩;change (lor s a.w.sp).testBit b=true ↔ c.testBit b=true\/(lor a.w.sp (r5 t)).testBit b=true;rw[no,no,AB,AB,AF,AF,j b];tauto
lemma d8 {tm fm j e:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {bs:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S j f bs c Pi) (a1:1≤e) {xc xs y cov:ℕ} (f9:d4 tm fm e Pi xc xs y) (a0:∀ z∈S,1≤c z->c z≤e->∀ r (hr:r<(a5 tm).length),∀ s (hc:s<(a5 fm).length), y8 z ((a5 tm)[r]'hr) ((a5 fm)[s]'hc)->cov.testBit (GS*r+s)=true) :
  b3 xs y cov=true:=by
 cases v:b3 xs y cov;{exfalso;rw[f9.hxs] at v;obtain ⟨r,_,s,_,b0,ax,h⟩:=K9 f9.hy_lt v;obtain ⟨hr,f1,bh⟩:=f9.hx r b0;obtain ⟨hc,t1,b2⟩:=f9.hy s ax;have b1:=q.fq e _ _ _ _ bh b2;obtain ⟨z,t,x,w,m⟩:=q.s3 e _ _ a1 b1;have a2:=a0 z t x w r hr s hc (q.fp z t _ _ m);rw[a2] at h;exact bN h};{rfl}
lemma b6 {tm fm:ℕ} (fy:(a5 fm).length≤GC) {e:XS} (t:p7 tm fm e.w) {r c:ℕ} (v:r<(a5 tm).length) (s:c<(a5 fm).length) (h:y8 e.w.tt ((a5 tm)[r]) ((a5 fm)[c])) :
  e.w.sp.testBit (GS*r+c)=true:=by
 have j:0<GS:=(by norm_num [GS]);have q:(GS*r+c)/GS=r:=(by rw[mul_add_div j,nDL (lTL s (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have m:(GS*r+c) %GS=c:=(by rw[BG,nML (lTL s (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rw[(t.fv fy).2,q,m];obtain ⟨h1,h2⟩:=(t.fw v s).1 h;simp[v,h1,h2]
lemma d4.zero (tm fm c:ℕ) (Pi:ℕ->ℕ->ℕ->Prop):d4 tm fm c Pi 0 0 0:=⟨(r6 _).symm,two_pow_pos GC,by simp,by simp⟩
structure jc (tm fm : ℕ) (S : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (c : ℕ->ℕ) (Pi : ℕ->ℕ->ℕ->Prop)
  (freeM:J XS) (covFr:ℕ) (c0 c1:J XS) (x1c x1s y1 covC1:ℕ) (c2:J XS) (x2c x2s y2 covC2:ℕ):Prop where
 hnd:((freeM++c0++c1++c2).map (fun e=>e.w.tt)).Nodup
 hfr:∀ e∈freeM,b9 tm fm S env e
 hc0:∀ e∈c0,b9 tm fm S env e/\c e.w.tt=0
 hc1:∀ e∈c1,b9 tm fm S env e/\c e.w.tt=1
 hc2:∀ e∈c2,b9 tm fm S env e/\c e.w.tt=2
 fe:∀ x∈S,∃ e∈freeM++c0++c1++c2,e.w.tt=x
 fb:d4 tm fm 1 Pi x1c x1s y1
 fd:d4 tm fm 2 Pi x2c x2s y2
 fg:∀ e∈freeM,∀ k,e.w.sp.testBit k=true->covFr.testBit k=true
 hcov1:∀ e∈c1,∀ k,e.w.sp.testBit k=true->covC1.testBit k=true
 hcov2:∀ e∈c2,∀ k,e.w.sp.testBit k=true->covC2.testBit k=true
structure G8 where
 d0:J XS
 f1:J XS
 f2:J XS
 nfr:J XS
def Q1 (w v m y1 j y2:ℕ) (c1 c2 h c0:J XS):G8:=
 List.rec (motive:=fun _=>J XS->J XS->J XS->J XS->G8)
  G8.mk
  (fun e _ z d0 f1 f2 c => @rec (fun _=>G8)
   (let r:=@rec (fun _=>O) false
     (@rec (fun _=>O) (b3 (lor m e.xs) (lor y1 e.y) w) true (beq m 0))
     (Bool.not (g5 e c1))
    let q:=@rec (fun _=>O) false
     (@rec (fun _=>O) (b3 (lor j e.xs) (lor y2 e.y) v) true (beq j 0))
     (Bool.not (g5 e c2))
    let t:=@rec (fun _=>J XS) f1 (e :: f1) r;let s:=@rec (fun _=>J XS) f2 (e :: f2) q
    @rec (fun _=>G8)
     (z (e :: d0) t s c)
     (z d0 t s (e :: c))
     (Bool.or r q))
   (z d0 (e :: f1) (e :: f2) (e :: c)) (beq e.x 0))
  h c0 [] [] []
lemma Y5 (q m j y1 h y2:ℕ) (c1 c2 c:J XS) : ∀ d0 f1 f2 nfr (k:J XS->J XS->J XS->J XS->O), F2 q m j y1 h y2 c1 c2 c d0 f1 f2 nfr k =
    let r:=List.rec (motive:=fun _=>J XS->J XS->J XS->J XS->G8) G8.mk
     (fun e _ s d0 f1 f2 nfr => @rec (fun _=>G8)
      (let w:=@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor j e.xs) (lor y1 e.y) q) true (beq j 0)) (Bool.not (g5 e c1))
       let v:=@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor h e.xs) (lor y2 e.y) m) true (beq h 0)) (Bool.not (g5 e c2));let a0:=@rec (fun _=>J XS) f1 (e :: f1) w;let z:=@rec (fun _=>J XS) f2 (e :: f2) v
       @rec (fun _=>G8) (s (e :: d0) a0 z nfr) (s d0 a0 z (e :: nfr)) (Bool.or w v))
      (s d0 (e :: f1) (e :: f2) (e :: nfr)) (beq e.x 0)) c d0 f1 f2 nfr
    k r.d0 r.f1 r.f2 r.nfr:=by
 induction c with
 | nil => intro d0 f1 f2 nfr k;rfl
 | cons e t s =>
  intro d0 f1 f2 nfr k;dsimp only[F2];cases hx:beq e.x 0
  · simp only[hx]
    cases h1:@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor j e.xs) (lor y1 e.y) q) true (beq j 0)) (Bool.not (g5 e c1)) <;>
    cases h2:@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor h e.xs) (lor y2 e.y) m) true (beq h 0)) (Bool.not (g5 e c2)) <;>
    simp only[h1,h2,Bool.or_false,AL,AK]<;>exact s _ _ _ _ k
  {simp only[hx];exact s _ _ _ _ k}
lemma T2 (h e m s j q:ℕ) (v t c w:J XS) (k:J XS->J XS->J XS->J XS->O) : F2 h e m s j q v t c w [] [] [] k =
 let r:=Q1 h e m s j q v t c w
 k r.d0 r.f1 r.f2 r.nfr:=Y5 h e m s j q v t c w [] [] [] k
lemma T1 {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {e4:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ch:KS tm fm S 2 f e4 c Pi) (fy:(a5 fm).length≤GC) {m:J XS} {covFr:ℕ} {c0 c1:J XS} {ex c4 y1 q:ℕ} {c2:J XS} {ew c3 y2 covC2:ℕ} (j:jc tm fm S e4 c Pi m covFr c0 c1 ex c4 y1 q c2 ew c3 y2 covC2) :
   let r:=Q1 (lor q covFr) (lor (lor q covFr) covC2) c4 y1 c3 y2 c1 c2 m c0
   (r.nfr++r.d0).Perm (m++c0) /\
   (∀ e∈r.d0,b9 tm fm S e4 e/\c e.w.tt=0) /\
   (∀ e∈r.nfr,e∈m)/\(∀ e∈r.f1,e∈m)/\(∀ e∈r.f2,e∈m) /\
   (∀ x∈S,c x=0->∃ e∈r.d0++r.nfr,e.w.tt=x) /\
   (∀ x∈S,c x=1->∃ e∈c1++r.f1,e.w.tt=x) /\
   (∀ x∈S,c x=2->∃ e∈c2++r.f2,e.w.tt=x):=by
 have e6:∀ e∈m,∀ u∈c1,e.w.tt≠u.w.tt:=fun e he u hu=>(by have hnd:=j.hnd;rw[CH,BT] at hnd;have e8:=hnd.1;rw[CH,BT] at e8;exact e8.2.2 _ (mM (mL _ he)) _ (mM hu));have e5:∀ e∈m,∀ u∈c2,e.w.tt≠u.w.tt:=fun e he u hu=>(by have hnd:=j.hnd;rw[CH,BT] at hnd;exact hnd.2.2 _ (mM (mL _ (mL _ he))) _ (mM hu))
 have cd:∀ z∈S,1≤c z->c z≤1->∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
     y8 z ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->(q|||covFr).testBit (GS*r+ci)=true:=by
   intro z e9 hc1 hc2 r hr ci hc b2;obtain ⟨e,he,rfl⟩:=j.fe z e9;rw[AB,AF];simp only[BJ] at he;rcases he with ((hf|h0)|h1)|h2;{exact lR (j.fg e hf _ (b6 fy (j.hfr e hf).1.ws hr hc b2))}
   · have:=(j.hc0 e h0).2;omega
   {exact lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc b2))}
   · have:=(j.hc2 e h2).2;omega
 have cc:∀ z∈S,1≤c z->c z≤2->∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
     y8 z ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->((q|||covFr)|||covC2).testBit (GS*r+ci)=true:=by
   intro z e9 hc1 hc2 r hr ci hc b2;obtain ⟨e,he,rfl⟩:=j.fe z e9;rw[AB,AB,AF,AF];simp only[BJ] at he;rcases he with ((hf|h0)|h1)|h2;{exact lI (lR (j.fg e hf _ (b6 fy (j.hfr e hf).1.ws hr hc b2)))}
   · have:=(j.hc0 e h0).2;omega
   {exact lI (lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc b2)))};{exact lR (j.hcov2 e h2 _ (b6 fy (j.hc2 e h2).1.1.ws hr hc b2))}
 have b1:∀ e∈m,c e.w.tt=1 -> (@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor c4 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c4 0))
       (Bool.not (g5 e c1)))=true:=by
   intro e he e3;have eb:g5 e c1=false:=t7 ch (j.hfr e he).1 e3 (fun u hu=>⟨(j.hc1 u hu).1.1,(j.hc1 u hu).2⟩);rw[eb];simp only[CW];cases ea:beq c4 0;{simp only[ea,no];exact d8 ch le_rfl (j.fb.or_wire ch le_rfl fy (j.hfr e he) e3) cd};{rfl}
 have b0:∀ e∈m,c e.w.tt=2 -> (@rec (fun _=>O) false (@rec (fun _=>O) (b3 (lor c3 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c3 0))
       (Bool.not (g5 e c2)))=true:=by
   intro e he e3;have eb:g5 e c2=false:=t7 ch (j.hfr e he).1 e3 (fun u hu=>⟨(j.hc2 u hu).1.1,(j.hc2 u hu).2⟩);rw[eb];simp only[CW];cases ea:beq c3 0;{simp only[ea,no];exact d8 ch (by omega) (j.fd.or_wire ch (by omega) fy (j.hfr e he) e3) cc};{rfl}
 have ec:∀ (l d0 f1 f2 nfr:J XS), (∀ e∈l,e∈m)->(∀ e∈d0,b9 tm fm S e4 e/\c e.w.tt=0) -> (∀ e∈nfr,e∈m)->(∀ e∈f1,e∈m)->(∀ e∈f2,e∈m) -> (∀ e∈l,c e.w.tt=1->e∈l) ->
     let r:=List.rec (motive:=fun _=>J XS->J XS->J XS->J XS->G8) G8.mk
       (fun e _ ih d0 f1 f2 nfr => @rec (fun _=>G8)
          (let v:=@rec (fun _=>O) false
             (@rec (fun _=>O) (b3 (lor c4 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c4 0))
             (Bool.not (g5 e c1))
           let ax:=@rec (fun _=>O) false
             (@rec (fun _=>O) (b3 (lor c3 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c3 0))
             (Bool.not (g5 e c2))
           let a2:=@rec (fun _=>J XS) f1 (e :: f1) v;let a1:=@rec (fun _=>J XS) f2 (e :: f2) ax
           @rec (fun _=>G8) (ih (e :: d0) a2 a1 nfr) (ih d0 a2 a1 (e :: nfr)) (Bool.or v ax))
          (ih d0 (e :: f1) (e :: f2) (e :: nfr)) (beq e.x 0)) l d0 f1 f2 nfr
     (r.nfr++r.d0).Perm (l++nfr++d0) /\
     (∀ e∈r.d0,b9 tm fm S e4 e/\c e.w.tt=0) /\
     (∀ e∈r.nfr,e∈m)/\(∀ e∈r.f1,e∈m)/\(∀ e∈r.f2,e∈m) /\
     (∀ e∈f1,e∈r.f1)/\(∀ e∈f2,e∈r.f2) /\
     (∀ e∈l,c e.w.tt=1->e∈r.f1)/\(∀ e∈l,c e.w.tt=2->e∈r.f2):=by
   intro l;induction l with
   | nil => intro d0 f1 f2 nfr _ e2 c5 e1 e0 _;exact ⟨Perm.refl _,e2,c5,e1,e0,fun _ h=>h,fun _ h=>h,by simp,by simp⟩
   | cons e t ih =>
     intro d0 f1 f2 nfr hl e2 c5 e1 e0 _;have a0:=hl e (by simp);dsimp only;cases hx:beq e.x 0
     · simp only[hx]
       set v:=@rec (fun _=>O) false
         (@rec (fun _=>O) (b3 (lor c4 e.xs) (lor y1 e.y) (lor q covFr)) true (beq c4 0))
         (Bool.not (g5 e c1))
       set ax:=@rec (fun _=>O) false
         (@rec (fun _=>O) (b3 (lor c3 e.xs) (lor y2 e.y) (lor (lor q covFr) covC2)) true (beq c3 0))
         (Bool.not (g5 e c2))
       set a2:=@rec (fun _=>J XS) f1 (e :: f1) v;set a1:=@rec (fun _=>J XS) f2 (e :: f2) ax;have bs:∀ u∈a2,u∈m:=fun u hu=>(by cases h1:v;{simp only[a2,h1] at hu;exact e1 u hu};{simp only[a2,h1] at hu;rcases mC1 hu with rfl|hu;exact a0;exact e1 u hu});have bh:∀ u∈a1,u∈m:=fun u hu=>(by cases h2:ax;{simp only[a1,h2] at hu;exact e0 u hu};{simp only[a1,h2] at hu;rcases mC1 hu with rfl|hu;exact a0;exact e0 u hu});have cb:∀ u∈f1,u∈a2:=fun u hu=>(by cases h1:v;{simp only[a2,h1];exact hu};{simp only[a2,h1];exact mC _ hu});have ca:∀ u∈f2,u∈a1:=fun u hu=>(by cases h2:ax;{simp only[a1,h2];exact hu};{simp only[a1,h2];exact mC _ hu});cases d2:Bool.or v ax
       · simp only[d2];have es:v=false:=(by cases h1:v;rfl;rw[h1] at d2;exact bN d2);have eq:ax=false:=(by cases h2:ax;rfl;rw[h2] at d2;cases v<;>simp at d2)
         have ef:c e.w.tt=0:=by
          have f3:=ch.lab e.w.tt (j.hfr e a0).1.mem
          have f0:c e.w.tt≠1:=fun h1=>by have:=b1 e a0 h1;dsimp only[v] at es;rw[es] at this;exact bN this
          have ey:c e.w.tt≠2:=fun h2=>by have:=b0 e a0 h2;dsimp only[ax] at eq;rw[eq] at this;exact bN this
          omega
         obtain ⟨hp,hd,hn,h1,h2,d1,cs,cx,cm⟩:=ih (e :: d0) a2 a1 nfr
          (fun u hu=>hl u (by simp[hu]))
          (fun u hu=>by rcases mC1 hu with rfl|hu;exact ⟨j.hfr u a0,ef⟩;exact e2 u hu)
          c5 bs bh (fun _ h _=>h)
         refine ⟨hp.trans (by simp only[CB];exact pMd),hd,hn,h1,h2, fun u hu=>d1 u (cb u hu),fun u hu=>cs u (ca u hu),
          fun u hu s=>by rcases mC1 hu with rfl|hu;omega;exact cx u hu s,
          fun u hu s=>by rcases mC1 hu with rfl|hu;omega;exact cm u hu s⟩
       · simp only[d2]
         obtain ⟨hp,hd,hn,h1,h2,d1,cs,cx,cm⟩:=ih d0 a2 a1 (e :: nfr)
          (fun u hu=>hl u (by simp[hu])) e2
          (fun u hu=>by rcases mC1 hu with rfl|hu;exact a0;exact c5 u hu)
          bs bh (fun _ h _=>h)
         refine ⟨hp.trans (by simp only[CB];exact Perm.append_right d0 pMd),hd,hn,h1,h2, fun u hu=>d1 u (cb u hu),fun u hu=>cs u (ca u hu),
          fun u hu s=>by
            rcases mC1 hu with rfl|hu;{exact d1 u (by dsimp only[a2,v];rw[b1 u a0 s];exact List.mem_cons_self)}
            · exact cx u hu s,
          fun u hu s=>by
            rcases mC1 hu with rfl|hu;{exact cs u (by dsimp only[a1,ax];rw[b0 u a0 s];exact List.mem_cons_self)}
            · exact cm u hu s⟩
     · simp only[hx]
       obtain ⟨hp,hd,hn,h1,h2,d1,cs,cx,cm⟩:=ih d0 (e :: f1) (e :: f2) (e :: nfr)
         (fun u hu=>hl u (by simp[hu])) e2
         (fun u hu=>by rcases mC1 hu with rfl|hu;exact a0;exact c5 u hu)
         (fun u hu=>by rcases mC1 hu with rfl|hu;exact a0;exact e1 u hu)
         (fun u hu=>by rcases mC1 hu with rfl|hu;exact a0;exact e0 u hu)
         (fun _ h _=>h)
       refine ⟨hp.trans (by simp only[CB];exact Perm.append_right d0 pMd),hd,hn,h1,h2, fun u hu=>d1 u (mC _ hu),fun u hu=>cs u (mC _ hu),
         fun u hu s=>by rcases mC1 hu with rfl|hu;exact d1 u (by simp);exact cx u hu s,
         fun u hu s=>by rcases mC1 hu with rfl|hu;exact cs u (by simp);exact cm u hu s⟩
 obtain ⟨hp,hd,hn,h1,h2,_,_,cx,cm⟩:=ec m c0 [] [] [] (fun _ h=>h) j.hc0 (by simp) (by simp) (by simp) (fun _ h _=>h);simp only[BR] at hp;refine ⟨hp,hd,hn,h1,h2,fun x dm e7=>?_,fun x dm e7=>?_,fun x dm e7=>?_⟩
 · obtain ⟨e,he,rfl⟩:=j.fe x dm;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{have hm:=hp.symm.subset (mL _ hf);rw[BJ] at hm;exact ⟨e,by rw[BJ];exact hm.symm,rfl⟩};{have hm:=hp.symm.subset (mR _ h0);rw[BJ] at hm;exact ⟨e,by rw[BJ];exact hm.symm,rfl⟩}
   · have:=(j.hc1 e h1').2;omega
   · have:=(j.hc2 e h2').2;omega
 · obtain ⟨e,he,rfl⟩:=j.fe x dm;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{exact ⟨e,mR _ (cx e hf e7),rfl⟩}
   · have:=(j.hc0 e h0).2;omega
   {exact ⟨e,mL _ h1',rfl⟩}
   · have:=(j.hc2 e h2').2;omega
 · obtain ⟨e,he,rfl⟩:=j.fe x dm;simp only[BJ] at he;rcases he with ((hf|h0)|h1')|h2';{exact ⟨e,mR _ (cm e hf e7),rfl⟩}
   · have:=(j.hc0 e h0).2;omega
   · have:=(j.hc1 e h1').2;omega
   {exact ⟨e,mL _ h2',rfl⟩}
lemma F4 (n:ℕ) (f:ℕ->ℕ):bc n f=f n:=by cases n<;>rfl
lemma ge:GAllX=a6 ((1<<<13)-1) (List.replicate 13 0):=by decide
lemma ae {fY:ℕ} (w:fY<2^GC) {r e:ℕ} (x:r<13) (z:e<GC) :
  (GAllX*fY).testBit (GS*r+e)=fY.testBit e:=by
 rw[ge];have h:=(c9 ((1<<<13)-1) fY (List.replicate 13 0) w).2 (GS*r+e);have m:0<GS:=(by norm_num [GS]);have c:e<GS:=lt_trans z (by norm_num [GC,GS]);have s:(GS*r+e)/GS=r:=(by rw[mul_add_div m,nDL c,BA]);have q:(GS*r+e) %GS=e:=(by rw[BG,nML c]);rw[h,s,q,List.length_replicate];have t:((1<<<13)-1).testBit r=true:=(by have v:∀ j:Fin 13,((1<<<13)-1).testBit j.val=true:=(by decide);exact v ⟨r,x⟩);rw[t];simp[x]
lemma b9.y_lt {tm fm:ℕ} {S:I ℕ} {q:ℕ->ℕ->ℕ->Prop} (fy:(a5 fm).length≤GC)
  {e:XS} (t:E5 tm fm S q e):e.y<2^GC:=by
 by_contra m;have h:e.y/2^GC≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG m⟩;obtain ⟨j,r⟩:∃ j,(e.y/2^GC).testBit j=true:=(by by_contra c;push Not at c;exact h (tE fun j=>by rw[AD];cases hb:(e.y/2^GC).testBit j;rfl;exact absurd hb (c j)));rw[Nat.testBit_div_two_pow,BF] at r;obtain ⟨s,_⟩:=t.hy (GC+j) r;omega
lemma B7 {tm fm:ℕ} (fy:(a5 fm).length≤GC) (k:ℕ) : (fM tm fm).testBit k =
  (decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=by
 have c:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (B8 _ _) (by rw[BY];exact nPL (by omega) fy));have e:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) c).2 k;rw[e,k9,k9] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp
lemma C7 {tm fm u:ℕ} (fy:(a5 fm).length≤GC) (h:∀ k,u.testBit k=true->(fM tm fm).testBit k=true) : u<2^(GS*(a5 tm).length) /\ (∀ r<(a5 tm).length,u.testBit (GS*r+GC)=false) /\
  (∀ k,u.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length):=by
 have c:∀ k,u.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length:=fun k x=>(by have h1:=h k x;rw[B7 fy k,AE,CP,CP] at h1;exact h1);refine ⟨?_,?_,c⟩;{by_contra v;have t:u/2^(GS*(a5 tm).length)≠0:=Nat.div_ne_zero_iff.2 ⟨by positivity,nNG v⟩;obtain ⟨j,w⟩:∃ j,(u/2^(GS*(a5 tm).length)).testBit j=true:=(by by_contra e;push Not at e;exact t (tE fun j=>by rw[AD];cases hb:(u/2^(GS*(a5 tm).length)).testBit j;rfl;exact absurd hb (e j)));rw[Nat.testBit_div_two_pow] at w;have h1:(GS*(a5 tm).length+j)/GS<(a5 tm).length:=(by rw[BF];exact (c _ w).1);have m:0<GS:=(by norm_num [GS]);have s:(GS*(a5 tm).length+j)/GS=(a5 tm).length+j/GS:=mul_add_div m _ _;rw[s] at h1;exact Nat.not_lt.2 (Nat.le_add_right _ _) h1};{intro r _;cases hb:u.testBit (GS*r+GC);{rfl};{exfalso;have h1:=(c _ hb).2;have q:(GS*r+GC) %GS=GC:=(by rw[BG,nML (by norm_num [GC,GS]:GC<GS)]);rw[q] at h1;omega}}
lemma U6 (ett etc ef ex ey c:ℕ) (h:J XS) :
  ∀ fB fX fY k,(c6 ett etc ef ex ey c h fB fX fY).testBit k=true->c.testBit k=true:=by
 induction h with
 | nil =>
  intro fB fX fY k e;unfold c6 at e;dsimp only at e;simp only[F4] at e;set m:=@rec (fun _=>ℕ) (lor fB (mul fX ef)) fB (beq fX 0);set q:=@rec (fun _=>ℕ) (lor m (mul GAllX fY)) m (beq fY 0);cases v:beq q 0<;>simp only[v] at e
  {rw[nx,nl,AC,AA] at e;cases r:c.testBit k;{rw[r] at e;simp at e};{rfl}};{exact e}
 | cons u t ih =>
  intro fB fX fY k e;change (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) 0 (c6 ett etc ef ex ey c t fB fX (lor fY u.y)) (beq (land u.y ey) 0)) (@rec (fun _=>ℕ) (c6 ett etc ef ex ey c t fB (lor fX u.xs) fY) (c6 ett etc ef ex ey c t (lor fB (mul u.xs u.y)) fX fY) (beq (land u.y ey) 0)) (beq (land u.x ex) 0)) (c6 ett etc ef ex ey c t fB fX fY) (beq u.w.tt ett)) (c6 ett etc ef ex ey c t fB fX fY) (beq (land u.y ef) 0)) (c6 ett etc ef ex ey c t fB fX fY) (beq (land u.x etc) 0)).testBit k=true at e;cases h1:beq (land u.x etc) 0<;>simp only[h1] at e
  · cases h2:beq (land u.y ef) 0<;>simp only[h2] at e
    · cases h3:beq u.w.tt ett<;>simp only[h3] at e
      · cases s:beq (land u.x ex) 0<;>simp only[s] at e
        · cases j:beq (land u.y ey) 0<;>simp only[j] at e
          {simp at e};{exact ih _ _ _ k e}
        · cases j:beq (land u.y ey) 0<;>simp only[j] at e
          {exact ih _ _ _ k e};{exact ih _ _ _ k e}
      {exact ih _ _ _ k e}
    {exact ih _ _ _ k e}
  {exact ih _ _ _ k e}
lemma Q9 {tm fm hi dm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {ca:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (s:KS tm fm S hi f ca c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {e:XS} (he:E5 tm fm S ca e) (e4:c e.w.tt=dm) {r v:ℕ} (hr:r<(a5 tm).length) (hc:v<(a5 fm).length) (bh:ca e.w.tt ((a5 tm)[r]'hr) ((a5 fm)[v]'hc)) {q:ℕ} (bs:q.testBit (GS*r+v)=true) (c0:J XS) (cd:∀ u∈c0,b9 tm fm S ca u/\c u.w.tt=dm) : ∀ fB fX fXc fY, fB.testBit (GS*r+v)=false -> fX=a6 fXc (a3 tm)->fXc.testBit r=false -> fY<2^GC->fY.testBit v=false ->
    (c6 e.w.tt e.w.tc e.w.f e.x e.y q c0 fB fX fY).testBit (GS*r+v)=true:=by
 have d1:0<GS:=(by norm_num [GS]);have ch:v<GS:=lt_trans (lTL hc fy) (by norm_num [GC,GS]);have cc:(GS*r+v)/GS=r:=(by rw[mul_add_div d1,nDL ch,BA]);have cb:(GS*r+v) %GS=v:=(by rw[BG,nML ch]);have c5:e.w.f<2^GC:=(by rw[he.ws.hf,b4];exact lTL (B8 _ _) (by rw[BY];exact nPL (by omega) fy))
 induction c0 with
 | nil =>
  intro fB fX fXc fY z a1 m j a0;unfold c6;dsimp only;simp only[F4]
  have b2:(@rec (fun _=>ℕ) (lor fB (mul fX e.w.f)) fB (beq fX 0)).testBit (GS*r+v)=false:=by
    cases h0:beq fX 0<;>simp only[h0]
    {rw[no,AB,z,AK,a1];change (a6 fXc (a3 tm)*e.w.f).testBit (GS*r+v)=false;rw[(c9 fXc e.w.f (a3 tm) c5).2,cc,cb,m];simp};{exact z}
  set k1:=@rec (fun _=>ℕ) (lor fB (mul fX e.w.f)) fB (beq fX 0)
  have cx:(@rec (fun _=>ℕ) (lor k1 (mul GAllX fY)) k1 (beq fY 0)).testBit (GS*r+v)=false:=by
    cases h0:beq fY 0<;>simp only[h0]
    {rw[no,AB,b2,AK];change (GAllX*fY).testBit (GS*r+v)=false;rw[ae j (lTL hr fx) (lTL hc fy),a0]};{exact b2}
  set k2:=@rec (fun _=>ℕ) (lor k1 (mul GAllX fY)) k1 (beq fY 0);cases h0:beq k2 0<;>simp only[h0]
  {rw[nx,nl,AC,AA,bs,cx];rfl};{exact bs}
 | cons u t ih =>
  intro fB fX fXc fY z a1 m j a0;obtain ⟨h,e3⟩:=cd u (by simp);have iht:=ih (fun x hx=>cd x (by simp[hx]));change (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) 0 (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX (lor fY u.y)) (beq (land u.y e.y) 0)) (@rec (fun _=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB (lor fX u.xs) fY) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t (lor fB (mul u.xs u.y)) fX fY) (beq (land u.y e.y) 0)) (beq (land u.x e.x) 0)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq u.w.tt e.w.tt)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq (land u.y e.w.f) 0)) (c6 e.w.tt e.w.tc e.w.f e.x e.y q t fB fX fY) (beq (land u.x e.w.tc) 0)).testBit (GS*r+v)=true;cases h1:beq (land u.x e.w.tc) 0
  · simp only[h1];cases h2:beq (land u.y e.w.f) 0
    · simp only[h2];cases h3:beq u.w.tt e.w.tt
      · simp only[h3]
        have c3:u.w.tt≠e.w.tt:=fun e2=>by rw[e2,AS] at h3;exact bN h3
        have b0:c u.w.tt=c e.w.tt:=e3.trans e4.symm;have b1:u.y<2^GC:=b9.y_lt fy h.1;cases h4:beq (land u.x e.x) 0;{simp only[h4];obtain ⟨r',d0,d2⟩:=k8 h4;obtain ⟨e6,c1,_,eu1⟩:=h.1.hx r' d0;obtain ⟨_,c2,_,ee1⟩:=he.hx r' d2;cases h5:beq (land u.y e.y) 0;{exfalso;obtain ⟨ci',a2,ax⟩:=k8 h5;obtain ⟨e5,r1,_,eu2⟩:=h.1.hy ci' a2;obtain ⟨_,r2,_,ee2⟩:=he.hy ci' ax;exact s.s1 u.w.tt h.1.mem e.w.tt he.mem c3 b0 _ _ (s.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (s.fk e.w.tt he.mem _ _ _ _ ee1 ee2)};{simp only[h5];have cm:u.y.testBit v=false:=(by cases hb:u.y.testBit v;{rfl};{exfalso;obtain ⟨_,r1,_,eu2⟩:=h.1.hy v hb;exact s.s1 u.w.tt h.1.mem e.w.tt he.mem c3 b0 _ _ (s.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (s.fk e.w.tt he.mem _ _ _ _ ee1 bh)});exact iht fB fX fXc (fY|||u.y) z a1 m (Nat.or_lt_two_pow j b1) (by rw[AB,a0,cm];rfl)}};{simp only[h4];cases h5:beq (land u.y e.y) 0;{simp only[h5];obtain ⟨ci',a2,ax⟩:=k8 h5;obtain ⟨e5,r1,_,eu2⟩:=h.1.hy ci' a2;obtain ⟨_,r2,_,ee2⟩:=he.hy ci' ax;have cs:u.x.testBit r=false:=(by cases hb:u.x.testBit r;{rfl};{exfalso;obtain ⟨_,c1,_,eu1⟩:=h.1.hx r hb;exact s.s1 u.w.tt h.1.mem e.w.tt he.mem c3 b0 _ _ (s.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) (s.fk e.w.tt he.mem _ _ _ _ bh ee2)});exact iht fB (fX|||u.xs) (fXc|||u.x) fY z (by rw[a1,h.2,u8]) (by rw[AB,m,cs];rfl) j a0};{simp only[h5];have c4:(u.xs*u.y).testBit (GS*r+v)=false:=(by rw[h.2,(c9 u.x u.y (a3 tm) b1).2,cc,cb];cases e1:u.x.testBit r;{simp};{cases e0:u.y.testBit v;{simp};{exfalso;obtain ⟨_,c1,_,eu1⟩:=h.1.hx r e1;obtain ⟨_,r1,_,eu2⟩:=h.1.hy v e0;exact s.s1 u.w.tt h.1.mem e.w.tt he.mem c3 b0 _ _ (s.fk u.w.tt h.1.mem _ _ _ _ eu1 eu2) bh}});exact iht (fB|||(u.xs*u.y)) fX fXc fY (by rw[AB,z,c4];rfl) a1 m j a0}}
      {exact iht fB fX fXc fY z a1 m j a0}
    {exact iht fB fX fXc fY z a1 m j a0}
  {exact iht fB fX fXc fY z a1 m j a0}
def m7 (h c:J XS):J XS:=
 List.rec (motive:=fun _=>J XS->J XS) (fun c=>c)
  (fun u _ e c=>@rec (fun _=>J XS) (e (u :: c)) (e c) (beq u.x 0)) h c
lemma R0 (e:J XS):∀ c k,bu e c k=k (m7 e c):=by
 induction e with
 | nil => intro c k;rfl
 | cons u t h => intro c k;change @rec (fun _=>O) (bu t (u :: c) k) (bu t c k) (beq u.x 0)=_;have h1:m7 (u :: t) c=@rec (fun _=>J XS) (m7 t (u :: c)) (m7 t c) (beq u.x 0):=rfl;rw[h1];cases beq u.x 0<;>exact h _ k
lemma p8 (j:J XS):∀ c u,u∈m7 j c->u∈j\/u∈c:=by
 induction j with
 | nil => intro c u e;exact lR e
 | cons a t m =>
  intro c u e;change u∈@rec (fun _=>J XS) (m7 t (a :: c)) (m7 t c) (beq a.x 0) at e;cases h:beq a.x 0<;>rw[h] at e
  {rcases m _ u e with q|ha;{exact lI (mC _ q)};{rcases mC1 ha with rfl|ha';exact lI (by simp);exact lR ha'}};{exact (m _ u e).imp (mC _) id}
lemma Y0 (ett etc ef c:ℕ) (e:J XS) :
  ∀ fB,j0 ett etc ef c e fB=c6 ett etc ef 0 0 c e fB 0 0:=by
 induction e with
 | nil => intro fB;simp[j0,c6,F4]
 | cons u t m =>
  intro fB
  change @rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (j0 ett etc ef c t (lor fB (mul u.xs u.y))) (j0 ett etc ef c t fB) (beq u.w.tt ett)) (j0 ett etc ef c t fB) (beq (land u.y ef) 0)) (j0 ett etc ef c t fB) (beq (land u.x etc) 0) =
   @rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) (@rec (fun _=>ℕ) 0 (c6 ett etc ef 0 0 c t fB 0 (lor 0 u.y)) (beq (land u.y 0) 0)) (@rec (fun _=>ℕ) (c6 ett etc ef 0 0 c t fB (lor 0 u.xs) 0) (c6 ett etc ef 0 0 c t (lor fB (mul u.xs u.y)) 0 0) (beq (land u.y 0) 0)) (beq (land u.x 0) 0)) (c6 ett etc ef 0 0 c t fB 0 0) (beq u.w.tt ett))
   (c6 ett etc ef 0 0 c t fB 0 0) (beq (land u.y ef) 0)) (c6 ett etc ef 0 0 c t fB 0 0) (beq (land u.x etc) 0)
  have j:beq (land u.x 0) 0=true:=(by rw[nl,Nat.and_zero];rfl);have h:beq (land u.y 0) 0=true:=(by rw[nl,Nat.and_zero];rfl);simp only[j,h];cases beq (land u.x etc) 0<;>cases beq (land u.y ef) 0<;>cases beq u.w.tt ett<;>exact m _
lemma x1 (ett etc ef ex ey e:ℕ) (c:J XS) : @rec (fun _=>ℕ) (c6 ett etc ef ex ey e c 0 0 0) (j0 ett etc ef e c 0) (Bool.and (beq ex 0) (beq ey 0)) =
  c6 ett etc ef ex ey e c 0 0 0:=by
 cases j:beq ex 0<;>cases h:beq ey 0<;>simp only[j,h,AM,AP,CS]
 rw[qE j,qE h,Y0]
lemma c7 (c j:J XS) :
  ∀ r k,(b5 c j r).testBit k=true->r.testBit k=true:=by
 induction j with
 | nil => intro r k q;exact q
 | cons e t ih =>
  intro r k q;change (@rec (fun _=>ℕ) (bc (land r e.w.sp) fun m => @rec (fun _=>ℕ) (bc (@rec (fun _=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y m c 0 0 0) (j0 e.w.tt e.w.tc e.w.f m c 0) (Bool.and (beq e.x 0) (beq e.y 0))) fun z => bc (xor r z) fun r'=>b5 c t r') (b5 c t r) (beq m 0)) 0 (beq r 0)).testBit k=true at q;cases a0:beq r 0<;>simp only[a0,F4,x1] at q
  · cases a1:beq (land r e.w.sp) 0<;>simp only[a1,F4] at q
    · have h1:=ih _ k q;rw[nx,AC] at h1;cases s:r.testBit k
      · have v:(c6 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0).testBit k=false:=by
         cases h':(c6 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0).testBit k;{rfl}
         · have:=U6 e.w.tt e.w.tc e.w.f e.x e.y (land r e.w.sp) c 0 0 0 k h'
           rw[nl,AA,s] at this;simp at this
        rw[s,v] at h1;exact bN h1
      {rfl}
    {exact ih r k q}
  {simp at q}
lemma d7 {tm fm hi bh:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (b2:KS tm fm S hi f a1 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {j:J XS} (b0:∀ u∈j,b9 tm fm S a1 u/\c u.w.tt=bh) (s:J XS) : ∀ r (rr:ℕ) (hr:rr<(a5 tm).length) (ci:ℕ) (hc:ci<(a5 fm).length), (b5 j s r).testBit (GS*rr+ci)=true ->
    ∀ e∈s,E5 tm fm S a1 e->c e.w.tt=bh->¬ a1 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=by
 induction s with
 | nil => intro _ _ _ _ _ _ e he;simp at he
 | cons a t ih =>
  intro r rr hr ci hc h e he m a2 z;have q:r.testBit (GS*rr+ci)=true:=c7 j (a :: t) r (GS*rr+ci) h
  have ax:beq r 0=false:=z5 fun h0=>by rw[h0,AD] at q;exact bN q
  change (@rec (fun _=>ℕ) (bc (land r a.w.sp) fun a0 => @rec (fun _=>ℕ) (bc (@rec (fun _=>ℕ) (c6 a.w.tt a.w.tc a.w.f a.x a.y a0 j 0 0 0) (j0 a.w.tt a.w.tc a.w.f a0 j 0) (Bool.and (beq a.x 0) (beq a.y 0))) fun bs => bc (xor r bs) fun r'=>b5 j t r') (b5 j t r) (beq a0 0)) 0 (beq r 0)).testBit (GS*rr+ci)=true at h;simp only[ax,F4,x1] at h;rcases mC1 he with rfl|het
  · have c0:e.w.sp.testBit (GS*rr+ci)=true:=b6 fy m.ws hr hc (b2.fp e.w.tt m.mem _ _ z);have v:(r&&&e.w.sp).testBit (GS*rr+ci)=true:=(by rw[AA,q,c0];rfl)
    have b1:beq (land r e.w.sp) 0=false:=z5 fun h0=>by rw[← nl,h0,AD] at v;exact bN v
    rw[b1] at h;dsimp only at h;have c1:=Q9 b2 fx fy m a2 hr hc z v j b0 0 0 0 0 (by simp) (r6 _).symm (by simp) (by positivity) (by simp);have h1:=c7 j t _ (GS*rr+ci) h;simp only[nx,nl,AC,q,c1] at h1;exact bN h1
  · cases c2:beq (land r a.w.sp) 0<;>simp only[c2,F4] at h
    {exact ih _ rr hr ci hc h e het m a2 z};{exact ih r rr hr ci hc h e het m a2 z}
lemma F8 (h:J XS):∀ r,u6 h r=b5 [] h r:=by
 induction h with
 | nil => intro r;rfl
 | cons e t ih =>
  intro r
  change @rec (fun _=>ℕ) (bc (xor r (land r e.w.sp)) fun q=>u6 t q) 0 (beq r 0) =
   @rec (fun _=>ℕ) (bc (land r e.w.sp) fun j => @rec (fun _=>ℕ) (bc (@rec (fun _=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y j [] 0 0 0) (j0 e.w.tt e.w.tc e.w.f j [] 0) (Bool.and (beq e.x 0) (beq e.y 0))) fun s => bc (xor r s) fun q=>b5 [] t q) (b5 [] t r) (beq j 0)) 0 (beq r 0)
  simp only[F4,x1]
  have m:∀ c,c6 e.w.tt e.w.tc e.w.f e.x e.y c [] 0 0 0=c:=fun c=>by simp[c6,F4]
  cases z:beq r 0<;>simp only[z,m]
  cases v:beq (land r e.w.sp) 0<;>simp only[v]
  {exact ih _};{have h0:=qE v;rw[h0,nx,Nat.xor_zero];exact ih r}
lemma X0 (e c:J XS) (r:ℕ) (k:ℕ->O) :
  E6 e c r k=k (b5 (m7 e []) c r):=by
 unfold E6;rw[R0];cases h:m7 e []<;>simp only[b8,F8]
lemma s7 (c poss1 poss2:J XS) (r:ℕ) (k:ℕ->O) :
  k6 c poss1 poss2 r k=k (b5 (m7 c []) poss2 (b5 (m7 c []) poss1 r)):=by
 unfold k6;rw[R0];cases h:m7 c []<;>simp only[b8,F8]
lemma M4 (h:ℕ) (m:J XS) (k:ℕ->ℕ->J (XS×ℕ)->O) :
  ∀ q v j,r7 h m k q v j=j5 [] h m k q v j:=by
 induction m with
 | nil => intro q v j;rfl
 | cons e t ih =>
  intro q v j
  change (st (land h e.w.sp) fun c => @rec (fun _=>O) (st (lor v (land q c)) fun z=>st (lor q c) fun a0=>r7 h t k a0 z ((e,c) :: j)) (r7 h t k q v ((e,0) :: j)) (beq c 0)) =
   (st (land h e.w.sp) fun c => @rec (fun _=>O) (st (@rec (fun _=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y c [] 0 0 0) (j0 e.w.tt e.w.tc e.w.f c [] 0) (Bool.and (beq e.x 0) (beq e.y 0))) fun r => @rec (fun _=>O) (st (lor v (land q r)) fun z=>st (lor q r) fun a0=>j5 [] h t k a0 z ((e,r) :: j)) (j5 [] h t k q v ((e,0) :: j)) (beq r 0)) (j5 [] h t k q v ((e,0) :: j)) (beq c 0))
  simp only[b8,x1];have s:c6 e.w.tt e.w.tc e.w.f e.x e.y (land h e.w.sp) [] 0 0 0=land h e.w.sp:=(by simp[c6,F4]);rw[s];cases hc:beq (land h e.w.sp) 0<;>simp only[hc]<;>exact ih _ _ _
lemma y3 {tm fm hi dm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {c4:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ea:KS tm fm S hi f c4 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {q:J XS} (e4:∀ u∈q,b9 tm fm S c4 u/\c u.w.tt=dm) (s:ℕ) (c5:J XS) : ∀ c1 c2 (z:J (XS×ℕ)) (k:ℕ->ℕ->J (XS×ℕ)->O), (∀ b,c1.testBit b=true->s.testBit b=true) -> (∀ b,c2.testBit b=true->c1.testBit b=true) -> ∃ b1 b0 m, j5 q s c5 k c1 c2 z=k b1 b0 (m++z) /\ m.map fst=c5.reverse /\ (∀ p∈m,∀ b,p.2.testBit b=true->s.testBit b=true) /\ (∀ p∈m,∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), s.testBit (GS*rr+ci)=true->E5 tm fm S c4 p.1->c p.1.w.tt=dm -> c4 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->p.2.testBit (GS*rr+ci)=true) /\ (∀ b,b1.testBit b=(c1.testBit b||decide (∃ p∈m,p.2.testBit b=true))) /\ (∀ b,b0.testBit b=true ↔ c2.testBit b=true\/(c1.testBit b=true/\∃ p∈m,p.2.testBit b=true) \/
        ∃ (i j:ℕ) (hi:i<m.length) (hj:j<m.length),i≠j/\(m[i]'hi).2.testBit b=true/\(m[j]'hj).2.testBit b=true):=by
 induction c5 with
 | nil => intro c1 c2 z k _ _;refine ⟨c1,c2,[],rfl,rfl,by simp,by simp,fun b=>by simp,fun b=>by simp⟩
 | cons e t ih =>
  intro c1 c2 z k es eq
  change ∃ b1 b0 m,
    (st (land s e.w.sp) fun v => @rec (fun _=>O) (st (@rec (fun _=>ℕ) (c6 e.w.tt e.w.tc e.w.f e.x e.y v q 0 0 0) (j0 e.w.tt e.w.tc e.w.f v q 0) (Bool.and (beq e.x 0) (beq e.y 0))) fun okf => @rec (fun _=>O) (st (lor c2 (land c1 okf)) fun b0 => st (lor c1 okf) fun b1=>j5 q s t k b1 b0 ((e,okf) :: z)) (j5 q s t k c1 c2 ((e,0) :: z)) (beq okf 0)) (j5 q s t k c1 c2 ((e,0) :: z)) (beq v 0))=k b1 b0 (m++z)/\_
  simp only[b8,x1];set v:=s&&&e.w.sp;set okf:=if beq v 0 then 0 else c6 e.w.tt e.w.tc e.w.f e.x e.y v q 0 0 0
  have a0:∀ b,okf.testBit b=true->s.testBit b=true:=fun b hb=>by
    dsimp only[okf] at hb;split_ifs at hb with h0;{simp at hb}
    · have:=U6 e.w.tt e.w.tc e.w.f e.x e.y v q 0 0 0 b hb
      rw[AA,AE] at this;exact this.1
  have c3:∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), s.testBit (GS*rr+ci)=true->E5 tm fm S c4 e->c e.w.tt=dm ->
      c4 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->okf.testBit (GS*rr+ci)=true:=fun rr hr ci hc bs b2 ef a1=>by
    have eb:=b6 fy b2.ws hr hc (ea.fp e.w.tt b2.mem _ _ a1);have bh:v.testBit (GS*rr+ci)=true:=(by rw[AA,bs,eb];rfl)
    have e7:beq v 0=false:=z5 fun h0=>by rw[h0,AD] at bh;exact bN bh
    dsimp only[okf];rw[e7];simp only[AJ,↓reduceIte];exact Q9 ea fx fy b2 ef hr hc a1 bh q e4 0 0 0 0 (by simp) (r6 _).symm (by simp) (by positivity) (by simp)
  have c0 : @rec (fun _=>O) (@rec (fun _=>O) (j5 q s t k (c1.lor (c6 e.w.tt e.w.tc e.w.f e.x e.y (s&&&e.w.sp) q 0 0 0)) (c2.lor (c1&&&c6 e.w.tt e.w.tc e.w.f e.x e.y (s&&&e.w.sp) q 0 0 0)) ((e,c6 e.w.tt e.w.tc e.w.f e.x e.y (s&&&e.w.sp) q 0 0 0) :: z)) (j5 q s t k c1 c2 ((e,0) :: z)) ((c6 e.w.tt e.w.tc e.w.f e.x e.y (s&&&e.w.sp) q 0 0 0).beq 0)) (j5 q s t k c1 c2 ((e,0) :: z)) ((s&&&e.w.sp).beq 0) =
      j5 q s t k (c1|||okf) (c2|||(c1&&&okf)) ((e,okf) :: z):=by
    cases d0:beq (s&&&e.w.sp) 0<;>simp only[d0]
    · dsimp only[okf,v];rw[d0];simp only[AJ,↓reduceIte];cases e2:beq (c6 e.w.tt e.w.tc e.w.f e.x e.y (s&&&e.w.sp) q 0 0 0) 0<;>simp only[e2]
      {rfl};{have ec:=qE e2;rw[ec];simp}
    {dsimp only[okf,v];rw[d0];simp}
  simp only[nl];rw[c0];have e9:∀ b,(c1|||okf).testBit b=true->s.testBit b=true:=fun b hb=>(by rw[AB,AF] at hb;exact hb.elim (es b) (a0 b));have e8:∀ b,(c2|||(c1&&&okf)).testBit b=true->(c1|||okf).testBit b=true:=fun b hb=>(by simp only[AB,AA,AF,AE] at hb ⊢;rcases hb with h|⟨h,_⟩;exact lI (eq b h);exact lI h);obtain ⟨b1,b0,r,cx,e3,e0,e6,d2,d1⟩:=ih (c1|||okf) (c2|||(c1&&&okf)) ((e,okf) :: z) k e9 e8;refine ⟨b1,b0,r++[(e,okf)],?_,?_,?_,?_,?_,?_⟩;{simpa only[BS,BX] using cx};{simp[e3]};{intro p hp b hb;rw[BJ,BW] at hp;rcases hp with hp|rfl;exact e0 p hp b hb;exact a0 b hb};{intro p hp rr hr ci hc bs cb e5 a1;rw[BJ,BW] at hp;rcases hp with hp|rfl;exact e6 p hp rr hr ci hc bs cb e5 a1;exact c3 rr hr ci hc bs cb e5 a1};{intro b;rw[d2 b,AB];cases c1.testBit b<;>cases e1:okf.testBit b<;>simp[e1]}
  · intro b;rw[d1 b];simp only[AB,AA,AF,AE];constructor;{rintro ((h2|⟨h1,hok⟩)|⟨h1|hok,p,hp,ca⟩|⟨i,j,cc,ch,cm,ax,a2⟩);{exact lI h2};{exact lR (lI ⟨h1,(e,okf),by simp,hok⟩)};{exact lR (lI ⟨h1,p,by simp[hp],ca⟩)};{obtain ⟨i,cc,rfl⟩:=getElem_of_mem hp;refine lR (lR ⟨i,r.length,by simp;omega,by simp,by omega,?_,?_⟩);{simp[List.getElem_append_left cc,ca]};{simp[hok]}};{refine lR (lR ⟨i,j,by simp;omega,by simp;omega,cm,?_,?_⟩);{simp only[List.getElem_append_left cc];exact ax};{simp only[List.getElem_append_left ch];exact a2}}}
    · rintro (h2|⟨h1,p,hp,ca⟩|⟨i,j,cc,ch,cm,ax,a2⟩);{exact lI (lI h2)};{rw[BJ,BW] at hp;rcases hp with hp|rfl;{exact lR (lI ⟨lI h1,p,hp,ca⟩)};{exact lI (lR ⟨h1,ca⟩)}}
      · simp only[List.length_append,List.length_singleton] at cc ch;by_cases hil:i<r.length
        · by_cases hjl:j<r.length;{refine lR (lR ⟨i,j,hil,hjl,cm,?_,?_⟩);{simp only[List.getElem_append_left hil] at ax;exact ax};{simp only[List.getElem_append_left hjl] at a2;exact a2}}
          · have cd:j=r.length:=by omega
            subst cd;simp only[List.getElem_append_left hil,List.getElem_append_right (le_refl _),Nat.sub_self,DA] at ax a2;exact lR (lI ⟨lR a2,r[i]'hil,gM hil,ax⟩)
        · have cs:i=r.length:=by omega
          subst cs;have hjl:j<r.length:=(by omega);simp only[List.getElem_append_left hjl,List.getElem_append_right (le_refl _),Nat.sub_self,DA] at ax a2;exact lR (lI ⟨lR ax,r[j]'hjl,gM hjl,a2⟩)
lemma cp (c:J XS) (j:ℕ) (e:J XS) (k:ℕ->ℕ->J (XS×ℕ)->O) (r q:ℕ) (m:J (XS×ℕ)) :
  ez c j e k r q m=j5 (m7 c []) j e k r q m:=by
 unfold ez;rw[R0];cases h:m7 c []<;>simp only[M4]
lemma eh {tm fm hi x:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {t:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ax:KS tm fm S hi f t c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {m:J XS} (a0:∀ u∈m,b9 tm fm S t u/\c u.w.tt=x) (q:ℕ) (r:J XS) : ∀ z c2 (v:J (XS×ℕ)) (k:ℕ->ℕ->J (XS×ℕ)->O), (∀ b,z.testBit b=true->q.testBit b=true) -> (∀ b,c2.testBit b=true->z.testBit b=true) -> ∃ c1' c2' e, ez m q r k z c2 v=k c1' c2' (e++v) /\ e.map fst=r.reverse /\ (∀ p∈e,∀ b,p.2.testBit b=true->q.testBit b=true) /\ (∀ p∈e,∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), q.testBit (GS*rr+ci)=true->E5 tm fm S t p.1->c p.1.w.tt=x -> t p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->p.2.testBit (GS*rr+ci)=true) /\ (∀ b,c1'.testBit b=(z.testBit b||decide (∃ p∈e,p.2.testBit b=true))) /\ (∀ b,c2'.testBit b=true ↔ c2.testBit b=true\/(z.testBit b=true/\∃ p∈e,p.2.testBit b=true) \/
  ∃ (i j:ℕ) (hi:i<e.length) (hj:j<e.length),i≠j/\(e[i]'hi).2.testBit b=true/\(e[j]'hj).2.testBit b=true):=by
 intro z c2 v k a2 a1;have s:∀ u∈m7 m [],b9 tm fm S t u/\c u.w.tt=x:=fun u hu=>a0 u ((p8 m [] u hu).elim id (fun h=>by simp at h));simpa only[cp] using y3 ax fx fy s q r z c2 v k a2 a1
lemma y0 {c:J (XS×ℕ)} {c1 v:ℕ} (a1:∀ b,c1.testBit b=decide (∃ p∈c,p.2.testBit b=true)) (a0:∀ b,v.testBit b=true ↔ ∃ (i j:ℕ) (hi:i<c.length) (hj:j<c.length),i≠j/\(c[i]'hi).2.testBit b=true/\(c[j]'hj).2.testBit b=true) (a2:((c.map fst).map (fun e=>e.w.tt)).Nodup) {b:ℕ} (x:(c1^^^v).testBit b=true) {p q:XS×ℕ} (hp:p∈c) (hq:q∈c) (m:p.2.testBit b=true) (z:q.2.testBit b=true) :
   p.1.w.tt=q.1.w.tt:=by
 have t:c1.testBit b=true:=(by rw[a1 b];exact dT ⟨p,hp,m⟩);have s:v.testBit b=false:=(by rw[AC,t] at x;cases h:v.testBit b<;>simp_all)
 obtain ⟨i,hi,rfl⟩:=getElem_of_mem hp;obtain ⟨j,hj,rfl⟩:=getElem_of_mem hq;by_cases r:i=j;{subst r;rfl}
 · exfalso
   have:=(a0 b).2 ⟨i,j,hi,hj,r,m,z⟩
   rw[s] at this;exact bN this
lemma b9.growMask {tm fm:ℕ} {S:I ℕ} {b2:ℕ->ℕ->ℕ->Prop} (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {e:XS} (he:b9 tm fm S b2 e) {u:ℕ} (a1:∀ k,u.testBit k=true->(fM tm fm).testBit k=true) (s:∀ r (hr:r<(a5 tm).length) q (hc:q<(a5 fm).length), u.testBit (GS*r+q)=true->b2 e.w.tt ((a5 tm)[r]'hr) ((a5 fm)[q]'hc)) :
   b9 tm fm S b2 ⟨e.w,e.x|||(a9 u %GAllY),e.y|||g3 u,e.xs|||a9 u⟩:=by
 obtain ⟨z,bh,t⟩:=C7 fy a1;have m:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have ax:=H5 (u:=u) (bits:=a3 tm) (by rw[m];exact fx) (by rw[m];exact z) (by rw[m];exact bh);refine ⟨⟨he.1.mem,he.1.ws,fun r bs=>?_,fun q c0=>?_⟩,?_⟩
 · rw[AB,AF] at bs;rcases bs with h1|h2;{exact he.1.hx r h1}
   · have c:r<(a5 tm).length:=by
      by_contra b0
      have a2:a9 u %GAllY<2^(a5 tm).length:=by
       have:=n6 (a9 u %GAllY) (a3 tm) (by rw[m];exact fx)
       rw[← ax.1,m] at this;rw[this];exact mod_lt _ (two_pow_pos _)
      have h0:=nLT (lTL a2 (nPL (by omega) (nNG b0)));rw[h2] at h0;exact bN h0
     have h3:=ax.2 r (by rw[m];exact c);rw[h2] at h3;obtain ⟨q,h,v⟩:=of_decide_eq_true h3.symm;have j:q<(a5 fm).length:=(by have hb:=(t (GS*r+q) v).2;have a0:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans h (by norm_num [GC,GS]:GC<GS))]);rwa[a0] at hb);exact ⟨c,q,j,s r c q j v⟩
 · rw[AB,AF] at c0;rcases c0 with h1|h2;{exact he.1.hy q h1}
   · have h:q<GC:=by
      by_contra b0;have b1:g3 u<2^GC:=(by unfold g3;simp only[z7,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));have h0:=nLT (lTL b1 (nPL (by omega) (nNG b0)));rw[h2] at h0;exact bN h0
     rw[N0 fx z h] at h2;obtain ⟨r,c,v⟩:=of_decide_eq_true h2;have j:q<(a5 fm).length:=(by have hb:=(t (GS*r+q) v).2;have a0:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans h (by norm_num [GC,GS]:GC<GS))]);rwa[a0] at hb);exact ⟨j,r,c,s r c q j v⟩
 {rw[u8,← he.2,← ax.1]}
lemma d4.or_mask {tm fm hi:ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {bs bh Yh u:ℕ} (h:d4 tm fm hi Pi bs bh Yh) (a0:∀ k,u.testBit k=true->(fM tm fm).testBit k=true) (v:∀ r (hr:r<(a5 tm).length) q (hc:q<(a5 fm).length), u.testBit (GS*r+q)=true->Pi hi ((a5 tm)[r]'hr) ((a5 fm)[q]'hc)) :
   d4 tm fm hi Pi (bs|||(a9 u %GAllY)) (bh|||a9 u) (Yh|||g3 u):=by
 obtain ⟨w,b0,s⟩:=C7 fy a0;have j:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have a2:=H5 (u:=u) (bits:=a3 tm) (by rw[j];exact fx) (by rw[j];exact w) (by rw[j];exact b0);have z:g3 u<2^GC:=(by unfold g3;simp only[z7,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));refine ⟨by rw[u8,← h.hxs,← a2.1],Nat.or_lt_two_pow h.hy_lt z,fun r b1=>?_,fun q b2=>?_⟩
 · rw[AB,AF] at b1;rcases b1 with h1|h2;{exact h.hx r h1}
   · have c:r<(a5 tm).length:=by
      by_contra ax
      have a1:a9 u %GAllY<2^(a5 tm).length:=by
       have:=n6 (a9 u %GAllY) (a3 tm) (by rw[j];exact fx)
       rw[← a2.1,j] at this;rw[this];exact mod_lt _ (two_pow_pos _)
      have h0:=nLT (lTL a1 (nPL (by omega) (nNG ax)));rw[h2] at h0;exact bN h0
     have h3:=a2.2 r (by rw[j];exact c);rw[h2] at h3;obtain ⟨q,e,t⟩:=of_decide_eq_true h3.symm;have m:q<(a5 fm).length:=(by have hb:=(s (GS*r+q) t).2;have x:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans e (by norm_num [GC,GS]:GC<GS))]);rwa[x] at hb);exact ⟨c,(a5 fm)[q],v r c q m t⟩
 · rw[AB,AF] at b2;rcases b2 with h1|h2;{exact h.hy q h1}
   · have e:q<GC:=by
      by_contra ax;have h0:=nLT (lTL z (nPL (by omega) (nNG ax)));rw[h2] at h0;exact bN h0
     rw[N0 fx w e] at h2;obtain ⟨r,c,t⟩:=of_decide_eq_true h2;have m:q<(a5 fm).length:=(by have hb:=(s (GS*r+q) t).2;have x:(GS*r+q) %GS=q:=(by rw[BG,nML (lt_trans e (by norm_num [GC,GS]:GC<GS))]);rwa[x] at hb);exact ⟨m,(a5 tm)[r],v r c q m t⟩
lemma T8 {tm fm:ℕ} {S:I ℕ} {m:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {z:ℕ} (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {uq:ℕ} (r:∀ k,uq.testBit k=true->(fM tm fm).testBit k=true) (es:J (XS×ℕ)) (b0:∀ p∈es,b9 tm fm S m p.1/\c p.1.w.tt=z /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&uq).testBit (GS*rr+ci)=true->m p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) : ∀ (k:J XS->O->O) (h:J XS) (ch:O), (∀ e∈h,b9 tm fm S m e/\c e.w.tt=z) -> ∃ res ch',H0 uq es k h ch=k res ch' /\ res.map (fun e=>e.w.tt)=(es.map (fun p=>p.1.w.tt)).reverse++h.map (fun e=>e.w.tt) /\
      ∀ e∈res,b9 tm fm S m e/\c e.w.tt=z:=by
 induction es with
 | nil => intro k h ch v;exact ⟨h,ch,rfl,by simp,v⟩
 | cons p t ih =>
  intro k h ch v;obtain ⟨a2,a0,a1⟩:=b0 p (by simp);change ∃ res ch',(st (land p.2 uq) fun u => @rec (fun _=>O) (st (a9 u) fun rm => st (lor p.1.x (Nat.mod rm GAllY)) fun nx => st (lor p.1.y (g3 u)) fun ny => @rec (fun _=>O) (st (lor p.1.xs rm) fun nxs=>H0 uq t k (⟨p.1.w,nx,ny,nxs⟩ :: h) true) (@rec (fun _=>O) (st (lor p.1.xs rm) fun nxs=>H0 uq t k (⟨p.1.w,nx,ny,nxs⟩ :: h) true) (H0 uq t k (p.1 :: h) ch) (beq ny p.1.y)) (beq nx p.1.x)) (H0 uq t k (p.1 :: h) ch) (beq u 0))=k res ch'/\_;simp only[b8];have s:b9 tm fm S m ⟨p.1.w,p.1.x|||(a9 (p.2&&&uq) %GAllY),p.1.y|||g3 (p.2&&&uq),p.1.xs|||a9 (p.2&&&uq)⟩:=a2.growMask fx fy (fun b hb=>r b (by rw[AA,AE] at hb;exact hb.2)) a1
  have j:∀ (e':XS) (ax:O),e'.w.tt=p.1.w.tt->b9 tm fm S m e'->c e'.w.tt=z -> ∃ res ch',H0 uq t k (e' :: h) ax=k res ch' /\ res.map (fun e=>e.w.tt)=((p :: t).map (fun q=>q.1.w.tt)).reverse++h.map (fun e=>e.w.tt) /\
       ∀ e∈res,b9 tm fm S m e/\c e.w.tt=z:=fun e' ax b2 c0 b1=>by
    obtain ⟨res,ch',h1,h2,h3⟩:=ih (fun q hq=>b0 q (by simp[hq])) k (e' :: h) ax (fun e he=>by rcases mC1 he with rfl|he;exact ⟨c0,b1⟩;exact v e he);refine ⟨res,ch',h1,?_,h3⟩;simp[h2,b2]
  cases hu:beq (land p.2 uq) 0<;>simp only[hu]
  · cases bs:beq (lor p.1.x (Nat.mod (a9 (land p.2 uq)) GAllY)) p.1.x<;>simp only[bs,b8]
    {exact j _ true rfl s a0}
    · cases bh:beq (lor p.1.y (g3 (land p.2 uq))) p.1.y<;>simp only[bh,b8]
      {exact j _ true rfl s a0};{exact j p.1 ch rfl a2 a0}
  {exact j p.1 ch rfl a2 a0}
lemma K3 {tm fm hi:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {b1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ca:KS tm fm S hi f b1 c Pi) (h5:u5 tm fm S P false hi f b1 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {m:ℕ} (ey:∀ x∈P,∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length), y8 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->m.testBit (GS*r+ci)=true) :
  let t:=fM tm fm
  ∀ e3 (j:J XS),
    (j.map (fun e=>e.w.tt)).Nodup ->
    (∀ e∈j,b9 tm fm S b1 e/\c e.w.tt=0) ->
    (∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) ->
    A9 t m e3 j=true->False:=by
 intro t e3
 have a0:∀ (j:J XS),(∀ e∈j,b9 tm fm S b1 e/\c e.w.tt=0) -> (∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) -> ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (t^^^(t&&&m)).testBit (GS*rr+ci)=true ->
      ∃ e∈j,b1 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=by
  intro j _ a2 rr hr ci hc ec;have g0:TF tm fm ((a5 tm)[rr]) ((a5 fm)[ci]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨fc,cx⟩:=ca.own _ _ g0;have e5:f ((a5 tm)[rr]) ((a5 fm)[ci])∉P:=fun gc=>(by have gk:=ey _ gc rr hr ci hc (ca.fp _ fc _ _ cx);rw[AC,AA,gk,CS,Bool.xor_self] at ec;exact bN ec);obtain ⟨e,he,ft⟩:=a2 _ fc e5;exact ⟨e,he,ft▸cx⟩
 have z:∀ b,(t^^^(t&&&m)).testBit b=true->t.testBit b=true:=fun b hb=>by
  rw[AC,AA] at hb
  cases hf:t.testBit b with
  | false => rw[hf] at hb;simp at hb
  | true => rfl
 induction e3 with
 | zero =>
  intro j _ s a2 h
  change @rec (fun _=>O)
    (st (xor t (land t m)) fun v => @rec (fun _=>O) (E6 j j v fun u=>Bool.not (beq u 0)) false (beq v 0))
    true (C3 j [])=true at h
  rw[t5 ca (fun u hu=>⟨(s u hu).1.1,(s u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8,nx,nl] at h;set v:=t^^^(t&&&m);cases b2:beq v 0<;>simp only[b2] at h
  · rw[X0] at h;set d:=m7 j [];have e9:∀ u∈d,b9 tm fm S b1 u/\c u.w.tt=0:=fun u hu=>s u ((p8 j [] u hu).elim id (fun h=>by simp at h));have f3:beq (b5 d j v) 0=false:=(by cases hb:beq (b5 d j v) 0<;>simp_all)
    have d0:∃ k,(b5 d j v).testBit k=true:=by
      by_contra ef;push Not at ef
      have h0:b5 d j v=0:=tE fun k=>by rw[AD];cases hb:(b5 d j v).testBit k;rfl;exact absurd hb (ef k)
      rw[h0] at f3;exact bN f3
    obtain ⟨k,hk⟩:=d0;have cm:=z k (c7 d j v k hk);rw[B7 fy k,AE,CP,CP] at cm;have cs:GS*(k/GS)+k %GS=k:=nDM k GS;obtain ⟨e,he,d2⟩:=a0 j s a2 (k/GS) cm.1 (k %GS) cm.2 (by rw[cs];exact c7 d j v k hk);exact d7 ca fx fy e9 j v (k/GS) cm.1 (k %GS) cm.2 (by rwa[cs]) e he (s e he).1.1 (s e he).2 d2
  {exact bN h}
 | succ n ih =>
  intro j fa s a2 h
  change @rec (fun _=>O)
    (st (xor t (land t m)) fun v => @rec (fun _=>O) (ez j v j (fun c1 c2 es => @rec (fun _=>O) true (st (xor c1 c2) fun uq => @rec (fun _=>O) (H0 uq es (fun ndef ch => @rec (fun _=>O) false (A9 t m n ndef) ch) [] false) false (beq uq 0)) (beq c1 v)) 0 0 []) false (beq v 0))
    true (C3 j [])=true at h
  rw[t5 ca (fun u hu=>⟨(s u hu).1.1,(s u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8,nx,nl] at h;set v:=t^^^(t&&&m);cases b2:beq v 0<;>simp only[b2] at h
  · obtain ⟨c1,c2,es,e1,ax,eb,dm,b0,bh⟩:=
      eh ca fx fy s v j 0 0 [] _ (fun _ hb=>by simp at hb) (fun _ hb=>by simp at hb)
    simp only[BR,AD,AK,AP,AJ,false_and,CQ] at e1 b0 bh;rw[e1] at h
    have a1:c1=v:=by
      apply tE;intro b;rw[b0 b];cases f2:v.testBit b
      · simp only[decide_eq_false_iff_not];rintro ⟨p,hp,g2⟩
        have:=eb p hp b g2;rw[f2] at this;exact bN this
      {have e2:=z b f2;rw[B7 fy b,AE,CP,CP] at e2;have hb_eq:GS*(b/GS)+b %GS=b:=nDM b GS;obtain ⟨e,he,d2⟩:=a0 j s a2 (b/GS) e2.1 (b %GS) e2.2 (by rwa[hb_eq]);have e7:e∈es.map fst:=(by rw[ax,BQ];exact he);obtain ⟨p,hp,rfl⟩:=mP1 e7;have cc:=dm p hp (b/GS) e2.1 (b %GS) e2.2 (by rwa[hb_eq]) (s p.1 he).1.1 (s p.1 he).2 d2;rw[hb_eq] at cc;have d0:∃ x∈es,x.2.testBit b=true:=⟨p,hp,cc⟩;exact dT d0}
    rw[a1,AS] at h;dsimp only at h;rw[b8,nx] at h;cases f0:beq (v^^^c2) 0<;>simp only[f0] at h
    · have e4:((es.map fst).map (fun e=>e.w.tt)).Nodup:=by
        rw[ax,BP,BV];exact fa
      have cb:∀ b,(v^^^c2).testBit b=true->t.testBit b=true:=fun b hb=>by
        have ff:c1.testBit b=true:=by
         cases h1:c1.testBit b
         · exfalso
           have h2:c2.testBit b=false:=by
            cases h4:c2.testBit b;rfl;obtain ⟨i,_,hi,_,_,gs,_⟩:=(bh b).1 h4
            have:=b0 b;rw[h1] at this
            have d0:∃ p∈es,p.2.testBit b=true:=⟨es[i]'hi,gM hi,gs⟩;exact absurd (dT d0) (by rw[← this];decide)
           rw[← a1,AC,h1,h2] at hb;exact bN hb
         {rfl}
        exact z b (a1▸ff)
      have e6:∀ p∈es,b9 tm fm S b1 p.1/\c p.1.w.tt=0 /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length),
           (p.2&&&(v^^^c2)).testBit (GS*rr+ci)=true->b1 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc):=fun p hp=>by
        have cd:p.1∈j:=by
         have:p.1∈es.map fst:=mM hp
         rwa[ax,BQ] at this
        refine ⟨(s p.1 cd).1,(s p.1 cd).2,fun rr hr ci hc c4=>?_⟩;rw[AA,AE] at c4;have bs:=eb p hp _ c4.1;obtain ⟨e0,ex,d1⟩:=a0 j s a2 rr hr ci hc bs;have e8:e0∈es.map fst:=(by rw[ax,BQ];exact ex);obtain ⟨q,hq,c0⟩:=mP1 e8;have g1:=dm q hq rr hr ci hc bs (c0▸(s e0 ex).1.1) (c0▸(s e0 ex).2) (c0▸d1);have eq:=y0 b0 bh e4 (a1.symm▸c4.2) hp hq c4.1 g1;rw[eq,c0];exact d1
      obtain ⟨ndef,ch',f1,c3,c5⟩:=T8 fx fy cb es e6 _ [] false (by simp);rw[f1] at h;cases ch';{dsimp only at h;exact bN h}
      · dsimp only at h;have ew:(ndef.map (fun e=>e.w.tt)).Nodup:=(by rw[c3,BN,BR,BV];have h1:es.map (fun p=>p.1.w.tt)=(es.map fst).map (fun e=>e.w.tt):=(by rw[BZ];rfl);rw[h1,ax,BP,BV];exact fa)
        have ea:∀ x∈S,x∉P->∃ e∈ndef,e.w.tt=x:=fun x fn fr=>by
         obtain ⟨e,he,rfl⟩:=a2 x fn fr
         have:e.w.tt∈ndef.map (fun u=>u.w.tt):=(by rw[c3,BN,BR,BQ];have h1:es.map (fun p=>p.1.w.tt)=(es.map fst).map (fun e=>e.w.tt):=(by rw[BZ];rfl);rw[h1,ax,BP,BQ];exact mM he)
         exact mP1 this
        exact ih ndef ew c5 ea h
    {exact bN h}
  {exact bN h}
lemma ba {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (d0:KS tm fm S hi f a1 c Pi) (e1:1≤hi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {uq:ℕ} (bh:∀ k,uq.testBit k=true->(fM tm fm).testBit k=true) (es:J (XS×ℕ)) (cc:∀ p∈es,b9 tm fm S a1 p.1/\c p.1.w.tt=hi /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&uq).testBit (GS*rr+ci)=true->a1 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) : ∀ (k:J XS->ℕ->ℕ->O->O) (j:J XS) (ax s Yh:ℕ) (ch:O), (∀ e∈j,b9 tm fm S a1 e/\c e.w.tt=hi) -> d4 tm fm hi Pi ax s Yh -> ∃ res v h m ch',P3 uq es k j s Yh ch=k res h m ch' /\ res.map (fun e=>e.w.tt)=(es.map (fun p=>p.1.w.tt)).reverse++j.map (fun e=>e.w.tt) /\ (∀ e∈res,b9 tm fm S a1 e/\c e.w.tt=hi) /\ (∀ e∈res,∃ e0,(e0∈es.map fst\/e0∈j)/\e.w.sp=e0.w.sp) /\
      d4 tm fm hi Pi v h m:=by
 induction es with
 | nil => intro k j ax s Yh ch c1 f9;exact ⟨j,ax,s,Yh,ch,rfl,by simp,c1,fun e he=>⟨e,lR he,rfl⟩,f9⟩
 | cons p t ih =>
  intro k j ax s Yh ch c1 f9;obtain ⟨a2,b2,bs⟩:=cc p (by simp);change ∃ res v h m ch',(st (land p.2 uq) fun u => @rec (fun _=>O) (st (a9 u) fun rm => st (lor p.1.x (Nat.mod rm GAllY)) fun nx => st (lor p.1.y (g3 u)) fun ny => @rec (fun _=>O) (st (lor p.1.xs rm) fun nxs => st (lor s rm) fun h => st (lor Yh ny) fun m => P3 uq t k (⟨p.1.w,nx,ny,nxs⟩ :: j) h m true) (@rec (fun _=>O) (st (lor p.1.xs rm) fun nxs => st (lor s rm) fun h => st (lor Yh ny) fun m => P3 uq t k (⟨p.1.w,nx,ny,nxs⟩ :: j) h m true) (P3 uq t k (p.1 :: j) s Yh ch) (beq ny p.1.y)) (beq nx p.1.x)) (P3 uq t k (p.1 :: j) s Yh ch) (beq u 0))=k res h m ch'/\_;simp only[b8];have b0:∀ b,(p.2&&&uq).testBit b=true->(fM tm fm).testBit b=true:=fun b hb=>bh b (by rw[AA,AE] at hb;exact hb.2);have c0:b9 tm fm S a1 ⟨p.1.w,p.1.x|||(a9 (p.2&&&uq) %GAllY),p.1.y|||g3 (p.2&&&uq),p.1.xs|||a9 (p.2&&&uq)⟩:=a2.growMask fx fy b0 bs;have a0:d4 tm fm hi Pi (ax|||(a9 (p.2&&&uq) %GAllY)) (s|||a9 (p.2&&&uq)) (Yh|||(p.1.y|||g3 (p.2&&&uq))):=(by have h1:=f9.or_mask fx fy b0 (fun rr hr ci hc hb=>b2▸d0.s2 p.1.w.tt a2.1.mem (by omega) _ _ (bs rr hr ci hc hb));have c3:=b9.y_lt fy a2.1;have c4:g3 (p.2&&&uq)<2^GC:=(by unfold g3;simp only[z7,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));refine ⟨h1.hxs,Nat.or_lt_two_pow f9.hy_lt (Nat.or_lt_two_pow c3 c4),h1.hx,fun ci cs=>?_⟩;rw[AB,AF] at cs;rcases cs with h0|h2;{exact f9.hy ci h0};{rw[AB,AF] at h2;rcases h2 with hpy|hfy;{obtain ⟨cm,r,_,cd⟩:=a2.1.hy ci hpy;exact ⟨cm,(a5 tm)[r],b2▸d0.s2 p.1.w.tt a2.1.mem (by omega) _ _ cd⟩};{exact h1.hy ci (by rw[AB,hfy,AL])}})
  have z:∀ (e':XS) (c2 b1 c5:ℕ) (cb:O),e'.w=p.1.w->b9 tm fm S a1 e'->c e'.w.tt=hi -> d4 tm fm hi Pi c2 b1 c5 -> ∃ res v h m ch',P3 uq t k (e' :: j) b1 c5 cb=k res h m ch' /\ res.map (fun e=>e.w.tt)=((p :: t).map (fun q=>q.1.w.tt)).reverse++j.map (fun e=>e.w.tt) /\ (∀ e∈res,b9 tm fm S a1 e/\c e.w.tt=hi) /\ (∀ e∈res,∃ e0,(e0∈(p :: t).map fst\/e0∈j)/\e.w.sp=e0.w.sp) /\
       d4 tm fm hi Pi v h m:=fun e' c2 b1 c5 cb hw dm cx fb=>by
    obtain ⟨res,v,h,m,ch',h1,h2,h3,h4,h5⟩:=ih (fun q hq=>cc q (by simp[hq])) k (e' :: j) c2 b1 c5 cb
      (fun e he=>by rcases mC1 he with rfl|he;exact ⟨dm,cx⟩;exact c1 e he) fb
    refine ⟨res,v,h,m,ch',h1,by simp[h2,hw],h3,fun e he=>?_,h5⟩;obtain ⟨e0,he0|he0,ca⟩:=h4 e he;{exact ⟨e0,lI (mC _ he0),ca⟩};{rcases mC1 he0 with rfl|he0;{exact ⟨p.1,lI (by simp),ca.trans (congrArg WS.sp hw)⟩};{exact ⟨e0,lR he0,ca⟩}}
  cases hu:beq (land p.2 uq) 0<;>simp only[hu]
  · cases d2:beq (lor p.1.x (Nat.mod (a9 (land p.2 uq)) GAllY)) p.1.x<;>simp only[d2,b8]
    {exact z _ _ _ _ true rfl c0 b2 a0}
    · cases d1:beq (lor p.1.y (g3 (land p.2 uq))) p.1.y<;>simp only[d1,b8]
      {exact z _ _ _ _ true rfl c0 b2 a0};{exact z p.1 ax s Yh ch rfl a2 b2 f9}
  {exact z p.1 ax s Yh ch rfl a2 b2 f9}
lemma Z6 {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {bh:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ec:KS tm fm S hi f bh c Pi) (ea:1≤hi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {c0 b2:ℕ} (cd:∀ k,c0.testBit k=true->(fM tm fm).testBit k=true) (cc:∀ k,b2.testBit k=true->(fM tm fm).testBit k=true) (es0:J (XS×ℕ)) : ∀ (esH:J (XS×ℕ)) (k:J XS->J XS->J XS->ℕ->ℕ->ℕ->O->O) (fr d0 s:J XS) (cm bs Yh j:ℕ) (ch:O), es0.map fst=esH.map fst -> (∀ p∈es0,b9 tm fm S bh p.1/\(c p.1.w.tt=0\/c p.1.w.tt=hi) /\ ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&c0).testBit (GS*rr+ci)=true->c p.1.w.tt=0/\bh p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) -> (∀ p∈esH, ∀ rr (hr:rr<(a5 tm).length) ci (hc:ci<(a5 fm).length), (p.2&&&b2).testBit (GS*rr+ci)=true->c p.1.w.tt=hi/\bh p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)) -> (∀ e∈fr,b9 tm fm S bh e/\(c e.w.tt=0\/c e.w.tt=hi)) -> (∀ e∈d0,b9 tm fm S bh e/\c e.w.tt=0) -> (∀ e∈s,b9 tm fm S bh e/\c e.w.tt=hi) -> d4 tm fm hi Pi cm bs Yh -> (∀ e∈s,∀ b,e.w.sp.testBit b=true->j.testBit b=true) -> ∃ a1 a2 v t m z h ch', K6 c0 b2 es0 k esH fr d0 s bs Yh j ch=k a1 a2 v m z h ch' /\ (a1.map (fun e=>e.w.tt)++a2.map (fun e=>e.w.tt)++v.map (fun e=>e.w.tt)).Perm (es0.map (fun p=>p.1.w.tt)++fr.map (fun e=>e.w.tt)++d0.map (fun e=>e.w.tt)++s.map (fun e=>e.w.tt)) /\ (∀ e∈a1,b9 tm fm S bh e/\(c e.w.tt=0\/c e.w.tt=hi)) /\ (∀ e∈a2,b9 tm fm S bh e/\c e.w.tt=0) /\ (∀ e∈v,b9 tm fm S bh e/\c e.w.tt=hi) /\ d4 tm fm hi Pi t m z /\
     (∀ e∈v,∀ b,e.w.sp.testBit b=true->h.testBit b=true):=by
 induction es0 with
 | nil => intro esH k fr d0 s cm bs Yh j ch _ _ _ d2 dm cx f9 fe;exact ⟨fr,d0,s,cm,bs,Yh,j,ch,rfl,by simp,d2,dm,cx,f9,fe⟩
 | cons p0 t0 ih =>
  intro esH k fr d0 s cm bs Yh j ch d1 cb ca d2 dm cx f9 fe
  cases esH with
  | nil => simp at d1
  | cons pH tH =>
   simp only[BM,List.cons.injEq] at d1;obtain ⟨e5,c2⟩:=d1;obtain ⟨e6,e4,c4⟩:=cb p0 (by simp);have a0:=ca pH (by simp);rw[← e5] at a0
   change ∃ a1 a2 v t m z h ch',
     (st (land p0.2 c0) fun u0 => st (land pH.2 b2) fun uH => @rec (fun _=>O) (@rec (fun _=>O) true (st (a9 u0) fun rm => st (lor p0.1.x (Nat.mod rm GAllY)) fun nx => st (lor p0.1.y (g3 u0)) fun ny => st (lor p0.1.xs rm) fun nxs => K6 c0 b2 t0 k tH fr (⟨p0.1.w,nx,ny,nxs⟩ :: d0) s bs Yh j true) (beq uH 0)) (@rec (fun _=>O) (st (a9 uH) fun rm => st (lor p0.1.x (Nat.mod rm GAllY)) fun nx => st (lor p0.1.y (g3 uH)) fun ny => st (lor p0.1.xs rm) fun nxs => st (lor bs nxs) fun m => st (lor Yh ny) fun z => st (lor j p0.1.w.sp) fun h => K6 c0 b2 t0 k tH fr d0 (⟨p0.1.w,nx,ny,nxs⟩ :: s) m z h true) (K6 c0 b2 t0 k tH (p0.1 :: fr) d0 s bs Yh j ch) (beq uH 0)) (beq u0 0))=k a1 a2 v m z h ch'/\_
   simp only[b8]
   have r:∀ (a:ℕ),beq a 0=false->∃ b,a.testBit b=true:=fun a ha=>by
     by_contra e3;push Not at e3
     have h0:a=0:=tE fun b=>by rw[AD];cases hb:a.testBit b;rfl;exact absurd hb (e3 b)
     rw[h0] at ha;exact bN ha
   have c1:∀ b,(p0.2&&&c0).testBit b=true->(fM tm fm).testBit b=true:=fun b hb=>cd b (by rw[AA,AE] at hb;exact hb.2);have ax:∀ b,(pH.2&&&b2).testBit b=true->(fM tm fm).testBit b=true:=fun b hb=>cc b (by rw[AA,AE] at hb;exact hb.2);cases e9:beq (land p0.2 c0) 0<;>simp only[e9]
   · obtain ⟨b0,eb⟩:=r _ e9;have e0:=c1 b0 eb;rw[B7 fy b0,AE,CP,CP] at e0;have e7:c p0.1.w.tt=0:=(c4 (b0/GS) e0.1 (b0 %GS) e0.2 (by rwa[BH])).1;cases cs:beq (land pH.2 b2) 0<;>simp only[cs,b8]
     {exfalso;obtain ⟨bH,e8⟩:=r _ cs;have b1:=ax bH e8;rw[B7 fy bH,AE,CP,CP] at b1;have c3:c p0.1.w.tt=hi:=(a0 (bH/GS) b1.1 (bH %GS) b1.2 (by rwa[BH])).1;omega}
     · have e2:=e6.growMask fx fy c1 (fun rr hr ci hc hb=>(c4 rr hr ci hc hb).2)
       obtain ⟨a1,a2,v,t,m,z,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k fr (_ :: d0) s cm bs Yh j true c2 (fun q hq=>cb q (by simp[hq])) (fun q hq=>ca q (by simp[hq]))
         d2 (fun e he=>by rcases mC1 he with rfl|he;exact ⟨e2,e7⟩;exact dm e he) cx f9 fe
       refine ⟨a1,a2,v,t,m,z,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (fun q=>q.1.w.tt)++fr.map (fun e=>e.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (d0.map (fun e=>e.w.tt)++s.map (fun e=>e.w.tt)))
   · cases cs:beq (land pH.2 b2) 0<;>simp only[cs,b8]
     · obtain ⟨bH,e8⟩:=r _ cs;have b1:=ax bH e8;rw[B7 fy bH,AE,CP,CP] at b1;have c3:c p0.1.w.tt=hi:=(a0 (bH/GS) b1.1 (bH %GS) b1.2 (by rwa[BH])).1;have c5:=e6.growMask fx fy ax (fun rr hr ci hc hb=>(a0 rr hr ci hc hb).2);have e1:=f9.or_wire ec ea fy c5 c3
       obtain ⟨a1,a2,v,t,m,z,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k fr d0 (_ :: s) _ _ _ (j|||p0.1.w.sp) true c2 (fun q hq=>cb q (by simp[hq])) (fun q hq=>ca q (by simp[hq]))
         d2 dm (fun e he=>by rcases mC1 he with rfl|he;exact ⟨c5,c3⟩;exact cx e he) e1
         (fun e he b hb=>by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fe e he b hb))
       refine ⟨a1,a2,v,t,m,z,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (fun q=>q.1.w.tt)++fr.map (fun e=>e.w.tt)++d0.map (fun e=>e.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (s.map (fun e=>e.w.tt)))
     · obtain ⟨a1,a2,v,t,m,z,h,ch',h1,h2,h3,h4,h5,h6,h7⟩:=
        ih tH k (p0.1 :: fr) d0 s cm bs Yh j ch c2 (fun q hq=>cb q (by simp[hq])) (fun q hq=>ca q (by simp[hq]))
         (fun e he=>by rcases mC1 he with rfl|he;exact ⟨e6,e4⟩;exact d2 e he) dm cx f9 fe
       refine ⟨a1,a2,v,t,m,z,h,ch',h1,h2.trans ?_,h3,h4,h5,h6,h7⟩;simp only[BM,CB];have p1:=pAC (l₁:=[p0.1.w.tt]) (l₂:=t0.map (fun q=>q.1.w.tt));simpa only[BS,BX,CB,CA] using (p1.symm.append_right (fr.map (fun e=>e.w.tt)++d0.map (fun e=>e.w.tt)++s.map (fun e=>e.w.tt)))
lemma W7 {tm fm hi:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {c5:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (c1:KS tm fm S hi f c5 c Pi) (hk:u5 tm fm S P true hi f c5 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {z:ℕ} (ff:∀ x∈P,∀ r (hr:r<(a5 tm).length),∀ t (hc:t<(a5 fm).length), y8 x ((a5 tm)[r]'hr) ((a5 fm)[t]'hc)->z.testBit (GS*r+t)=true) :
  let c4:=fM tm fm
  ∀ nd (fr d0 a2:J XS) (ke bs Yh v:ℕ),
    V4 tm fm hi S P c5 c Pi fr d0 a2 ke bs Yh v (z|||(v|||r5 fr)) ->
    W8 c4 z nd fr d0 a2 bs Yh v=true->False:=by
 intro c4 nd;have pq:1≤hi:=hk.2.1 rfl
 have ew:∀ b,(c4^^^(c4&&&z)).testBit b=true->c4.testBit b=true:=fun b hb=>by
  rw[AC,AA] at hb
  cases hf:c4.testBit b with
  | false => rw[hf] at hb;simp at hb
  | true => rfl
 have e8:∀ (ec:O) (go:J XS->J XS->J XS->ℕ->ℕ->ℕ->O), (∀ pw q0 nt q6 p2 q1 ca, V4 tm fm hi S P c5 c Pi pw q0 nt q6 p2 q1 ca (z|||(ca|||r5 pw)) -> go pw q0 nt p2 q1 ca=true->False) -> ∀ (fr d0 a2:J XS) (ke bs Yh v:ℕ), V4 tm fm hi S P c5 c Pi fr d0 a2 ke bs Yh v (z|||(v|||r5 fr)) ->
      C9 c4 z go fr d0 a2 bs Yh v ec=true->False:=by
  intro ec go pr fr d0 a2 ke bs Yh v fc h;unfold C9 at h;rw[t5 c1 (fun u hu=>⟨(fc.hd0 u hu).1.1,(fc.hd0 u hu).2⟩) [] (by simp)] at h;rw[t5 c1 (fun u hu=>⟨(fc.hsH u hu).1.1,(fc.hsH u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8] at h;simp only[no] at h;rw[z9 c1 hk fc.f9 fc.f4] at h;dsimp only at h;rw[V6] at h;dsimp only at h;have m:=V5 c1 hk fy ff fc;set r:=T0 (z|||(v|||r5 fr)) bs Yh fr d0;set a1:=r.1;set bh:=r.2.1;set qj:=r.2.2;set s:=c4^^^(c4&&&z)
  have d2:∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length), s.testBit (GS*rr+t)=true -> (∃ e∈bh++a1,c e.w.tt=0/\c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc)) \/
      (∃ e∈a2++a1,c e.w.tt=hi/\c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc)):=by
    intro rr hr t hc ny;have qb:TF tm fm ((a5 tm)[rr]) ((a5 fm)[t]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨nn,km⟩:=c1.own _ _ qb;have ht:f ((a5 tm)[rr]) ((a5 fm)[t])∉P:=fun qf=>(by have np:=ff _ qf rr hr t hc (c1.fp _ nn _ _ km);rw[AC,AA,np,CS,Bool.xor_self] at ny;exact bN ny);rcases hk.2.2 _ nn ht with ea|⟨_,p0⟩;{obtain ⟨e,he,jy⟩:=m.f7 _ nn ht ea;exact lI ⟨e,he,jy▸ea,jy▸km⟩};{obtain ⟨e,he,jy⟩:=m.f8 _ nn ht p0;exact lR ⟨e,he,jy▸p0,jy▸km⟩}
  have h6:∀ (u0 uH:ℕ), (∀ b,u0.testBit b=true->s.testBit b=true) -> (∀ b,uH.testBit b=true->s.testBit b=true) -> (∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length), u0.testBit (GS*rr+t)=true->∀ e∈bh++a1,c e.w.tt=0->¬ c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc)) -> (∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length), uH.testBit (GS*rr+t)=true->∀ e∈a2++a1,c e.w.tt=hi->¬ c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc)) -> (u0&&&uH)=0 /\ d4 tm fm hi Pi (ke|||(a9 u0 %GAllY)) (bs|||a9 u0) (Yh|||g3 u0) /\
      ((bs|||a9 u0)*(Yh|||g3 u0))&&&uH=0:=by
    intro u0 uH mq py k1 k0;have js:∀ b,u0.testBit b=true->c4.testBit b=true:=fun b hb=>ew b (mq b hb)
    have kn:(u0&&&uH)=0:=by
      apply tE;intro b;rw[AA,AD]
      cases h1:u0.testBit b;· simp
      cases h2:uH.testBit b;· simp
      exfalso;have kr:=js b h1;rw[B7 fy b,AE,CP,CP] at kr;have hg:GS*(b/GS)+b %GS=b:=nDM b GS;rcases d2 (b/GS) kr.1 (b %GS) kr.2 (by rw[hg];exact mq b h1) with ⟨e0,he0,ea,cd⟩|⟨eH,hv,fn,cc⟩;{exact k1 (b/GS) kr.1 (b %GS) kr.2 (by rwa[hg]) e0 he0 ea cd};{exact k0 (b/GS) kr.1 (b %GS) kr.2 (by rwa[hg]) eH hv fn cc}
    have f9:d4 tm fm hi Pi (ke|||(a9 u0 %GAllY)) (bs|||a9 u0) (Yh|||g3 u0):=
      m.f9.or_mask fx fy js fun rr hr t hc hb=>by
        rcases d2 rr hr t hc (mq _ hb) with ⟨e0,he0,ea,cd⟩|⟨eH,hv,fn,cc⟩;{exact absurd cd (k1 rr hr t hc hb e0 he0 ea)}
        · have pn:eH.w.tt∈S:=by rw[BJ] at hv;exact hv.elim (fun x=>(m.hsH eH x).1.1.mem) (fun x=>(m.hfr eH x).1.1.mem)
          exact fn▸c1.s2 eH.w.tt pn (by omega) _ _ cc
    have kf:((bs|||a9 u0)*(Yh|||g3 u0))&&&uH=0:=by
      apply tE;intro b;rw[AA,AD]
      cases h2:uH.testBit b;· simp
      cases h1:((bs|||a9 u0)*(Yh|||g3 u0)).testBit b;· simp
      exfalso;rw[f9.hxs,(c9 _ _ (a3 tm) f9.hy_lt).2] at h1;simp only[AE,CP] at h1;obtain ⟨⟨_,q9⟩,q7⟩:=h1;obtain ⟨nw,f1,qe⟩:=f9.hx (b/GS) q9;obtain ⟨nz,t1,qd⟩:=f9.hy (b %GS) q7;obtain ⟨y,pa,qr,_,mn⟩:=c1.s3 hi _ _ pq (c1.fq hi _ _ _ _ qe qd);have hg:GS*(b/GS)+b %GS=b:=nDM b GS;have ky:s.testBit b=true:=py b h2;have kw:y∉P:=fun q8=>(by have np:=ff y q8 (b/GS) nw (b %GS) nz (c1.fp y pa _ _ mn);rw[hg] at np;rw[AC,AA,np,CS,Bool.xor_self] at ky;exact bN ky);have pz:c y=hi:=(by rcases hk.2.2 y pa kw with h0|⟨_,hh⟩;omega;exact hh);obtain ⟨e,he,jy⟩:=m.f8 y pa kw pz;exact k0 (b/GS) nw (b %GS) nz (by rwa[hg]) e he (jy▸pz) (jy▸mn)
    exact ⟨kn,f9,kf⟩
  have e7 : (k6 bh bh a1 s fun u0 => k6 a2 a2 a1 s fun uH => @rec (fun _=>O) true (@rec (fun _=>O) (Bool.not (beq ((mul (bs|||a9 u0) (Yh|||g3 u0))&&&uH) 0)) false (beq (bs|||a9 u0) 0))
           (beq (u0&&&uH) 0))=true->False:=by
    intro hu;rw[s7,s7] at hu;set ef:=m7 bh [];set e2:=m7 a2 [];have k3:∀ u∈ef,b9 tm fm S c5 u/\c u.w.tt=0:=fun u hu=>m.hd0 u ((p8 bh [] u hu).elim id (fun h=>by simp at h));have jz:∀ u∈e2,b9 tm fm S c5 u/\c u.w.tt=hi:=fun u hu=>m.hsH u ((p8 a2 [] u hu).elim id (fun h=>by simp at h));set u0:=b5 ef a1 (b5 ef bh s);set uH:=b5 e2 a1 (b5 e2 a2 s)
    obtain ⟨kn,_,kf⟩:=h6 u0 uH
      (fun b hb=>c7 ef bh s b (c7 ef a1 _ b hb))
      (fun b hb=>c7 e2 a2 s b (c7 e2 a1 _ b hb))
      (fun rr hr t hc hb e he ea d1=>by
        rw[BJ] at he;rcases he with hd|hf;{exact d7 c1 fx fy k3 bh s rr hr t hc (c7 ef a1 _ _ hb) e hd (m.hd0 e hd).1.1 ea d1}
        · exact d7 c1 fx fy k3 a1 _ rr hr t hc hb e hf (m.hfr e hf).1.1 ea d1)
      (fun rr hr t hc hb e he fn d1=>by
        rw[BJ] at he;rcases he with hs|hf;{exact d7 c1 fx fy jz a2 s rr hr t hc (c7 e2 a1 _ _ hb) e hs (m.hsH e hs).1.1 fn d1}
        · exact d7 c1 fx fy jz a1 _ rr hr t hc hb e hf (m.hfr e hf).1.1 fn d1)
    have qg:beq (u0&&&uH) 0=true:=(by rw[kn];rfl);rw[qg] at hu;dsimp only at hu;cases pb:beq (bs|||a9 u0) 0<;>rw[pb] at hu<;>dsimp only at hu
    {change Bool.not (beq (((bs|||a9 u0)*(Yh|||g3 u0))&&&uH) 0)=true at hu;rw[kf] at hu;exact bN hu};{exact bN hu}
  cases p1:qj
  · simp only[p1,b8,nx,nl] at h;cases kk:beq s 0<;>rw[kk] at h<;>dsimp only at h
    · cases ec;{dsimp only at h;exact e7 h}
      · dsimp only at h;rw[R0,R0] at h;set ef:=m7 bh [];set e2:=m7 a2 [];have k3:∀ u∈ef,b9 tm fm S c5 u/\c u.w.tt=0:=fun u hu=>m.hd0 u ((p8 bh [] u hu).elim id (fun h=>by simp at h));have jz:∀ u∈e2,b9 tm fm S c5 u/\c u.w.tt=hi:=fun u hu=>m.hsH u ((p8 a2 [] u hu).elim id (fun h=>by simp at h))
        have pg:∀ (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O), List.rec (motive:=fun _=>O) (r7 s bh (fun f3 gc b0=>r7 s a1 (fun cx es a0=>k cx es b0 a0) f3 gc []) 0 0 []) (fun _ _ _=>j5 ef s bh (fun f3 gc b0=>j5 ef s a1 (fun cx es a0=>k cx es b0 a0) f3 gc []) 0 0 []) ef =
            j5 ef s bh (fun f3 gc b0=>j5 ef s a1 (fun cx es a0=>k cx es b0 a0) f3 gc []) 0 0 []:=fun k=>by
          cases hd:ef with
          | nil => simp only[M4]
          | cons _ _ => rfl
        have pf:∀ (k:ℕ->ℕ->J (XS×ℕ)->J (XS×ℕ)->O), List.rec (motive:=fun _=>O) (r7 s a2 (fun f2 g2 ax=>r7 s a1 (fun cs eq b1=>k cs eq ax b1) f2 g2 []) 0 0 []) (fun _ _ _=>j5 e2 s a2 (fun f2 g2 ax=>j5 e2 s a1 (fun cs eq b1=>k cs eq ax b1) f2 g2 []) 0 0 []) e2 =
            j5 e2 s a2 (fun f2 g2 ax=>j5 e2 s a1 (fun cs eq b1=>k cs eq ax b1) f2 g2 []) 0 0 []:=fun k=>by
          cases hs:e2 with
          | nil => simp only[M4]
          | cons _ _ => rfl
        rw[pg] at h;obtain ⟨f3,gc,b0,kd,e6,nk,mc,cm,kt⟩:=y3 c1 fx fy k3 s bh 0 0 [] _ (fun _ hb=>by simp at hb) (fun _ hb=>by simp at hb);simp only[BR,AD,AK,AP,AJ,false_and,CQ] at kd cm kt;rw[kd] at h;have h8:∀ b,f3.testBit b=true->s.testBit b=true:=fun b hb=>(by rw[cm b,CP] at hb;obtain ⟨p,hp,c0⟩:=hb;exact nk p hp b c0);have mm:∀ b,gc.testBit b=true->f3.testBit b=true:=fun b hb=>(by obtain ⟨i,_,hi',_,_,pu,_⟩:=(kt b).1 hb;rw[cm b];exact dT ⟨b0[i]'hi',gM hi',pu⟩);obtain ⟨cx,es,a0,kc,e5,nj,mb,kv,hz⟩:=y3 c1 fx fy k3 s a1 f3 gc [] _ h8 mm;simp only[BR] at kc;rw[kc,pf] at h;obtain ⟨f2,g2,ax,kb,dm,nh,m2,ch,ks⟩:=y3 c1 fx fy jz s a2 0 0 [] _ (fun _ hb=>by simp at hb) (fun _ hb=>by simp at hb);simp only[BR,AD,AK,AP,AJ,false_and,CQ] at kb ch ks;rw[kb] at h;have h7:∀ b,f2.testBit b=true->s.testBit b=true:=fun b hb=>(by rw[ch b,CP] at hb;obtain ⟨p,hp,c0⟩:=hb;exact nh p hp b c0);have mk:∀ b,g2.testBit b=true->f2.testBit b=true:=fun b hb=>(by obtain ⟨i,_,hi',_,_,pu,_⟩:=(ks b).1 hb;rw[ch b];exact dT ⟨ax[i]'hi',gM hi',pu⟩);obtain ⟨cs,eq,b1,ka,hn,ng,m1,ku,hw⟩:=y3 c1 fx fy jz s a1 f2 g2 [] _ h7 mk;simp only[BR] at ka;rw[ka] at h;set u0:=s^^^cx;set uH:=s^^^cs;have kq:∀ b,cx.testBit b=true->s.testBit b=true:=fun b hb=>(by rw[kv b,AF] at hb;rcases hb with h1|h2;{exact h8 b h1};{rw[CP] at h2;obtain ⟨p,hp,c0⟩:=h2;exact nj p hp b c0});have kp:∀ b,cs.testBit b=true->s.testBit b=true:=fun b hb=>(by rw[ku b,AF] at hb;rcases hb with h1|h2;{exact h7 b h1};{rw[CP] at h2;obtain ⟨p,hp,c0⟩:=h2;exact ng p hp b c0})
        have e4:∀ b,u0.testBit b=true ↔ s.testBit b=true/\cx.testBit b=false:=fun b=>by
          rw[AC];cases h1:s.testBit b<;>cases h2:cx.testBit b<;>simp
          exact absurd (kq b h2) (by rw[h1];decide)
        have e3:∀ b,uH.testBit b=true ↔ s.testBit b=true/\cs.testBit b=false:=fun b=>by
          rw[AC];cases h1:s.testBit b<;>cases h2:cs.testBit b<;>simp
          exact absurd (kp b h2) (by rw[h1];decide)
        have k1:∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length),
            u0.testBit (GS*rr+t)=true->∀ e∈bh++a1,c e.w.tt=0->¬ c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=by
          intro rr hr t hc hb e he ea d1;obtain ⟨b2,ft⟩:=(e4 _).1 hb;rw[kv,cm,CT,decide_eq_false_iff_not,decide_eq_false_iff_not] at ft;rw[BJ] at he;rcases he with hd|hf;{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[e6,BQ];exact hd);exact ft.1 ⟨p,hp,mc p hp rr hr t hc b2 (m.hd0 p.1 hd).1.1 ea d1⟩};{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[e5,BQ];exact hf);exact ft.2 ⟨p,hp,mb p hp rr hr t hc b2 (m.hfr p.1 hf).1.1 ea d1⟩}
        have k0:∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length),
            uH.testBit (GS*rr+t)=true->∀ e∈a2++a1,c e.w.tt=hi->¬ c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=by
          intro rr hr t hc hb e he fn d1;obtain ⟨b2,ft⟩:=(e3 _).1 hb;rw[ku,ch,CT,decide_eq_false_iff_not,decide_eq_false_iff_not] at ft;rw[BJ] at he;rcases he with hs|hf;{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[dm,BQ];exact hs);exact ft.1 ⟨p,hp,m2 p hp rr hr t hc b2 (m.hsH p.1 hs).1.1 fn d1⟩};{obtain ⟨p,hp,rfl⟩:=mP1 (by rw[hn,BQ];exact hf);exact ft.2 ⟨p,hp,m1 p hp rr hr t hc b2 (m.hfr p.1 hf).1.1 fn d1⟩}
        obtain ⟨my,h4,fa⟩:=h6 u0 uH (fun b hb=>((e4 b).1 hb).1) (fun b hb=>((e3 b).1 hb).1) k1 k0;have n1:beq (u0&&&uH) 0=true:=(by rw[my];rfl);rw[n1] at h;dsimp only at h
        have ns:@rec (fun _=>O) (Bool.not (beq ((mul (bs|||a9 u0) (Yh|||g3 u0))&&&uH) 0)) false (beq (bs|||a9 u0) 0)=false:=by
          cases pb:beq (bs|||a9 u0) 0<;>simp only[pb]
          change Bool.not (beq (((bs|||a9 u0)*(Yh|||g3 u0))&&&uH) 0)=false;rw[fa];rfl
        rw[ns] at h;dsimp only at h;set nf:=uH&&&(cx^^^es);set ne:=u0&&&(cs^^^eq);have mw:V4 tm fm hi S P c5 c Pi a1 bh a2 (ke|||(a9 u0 %GAllY)) (bs|||a9 u0) (Yh|||g3 u0) v (z|||(v|||r5 a1)):=⟨m.ndF,m.nd0,m.ndH,m.hfr,m.hd0,m.hsH,m.f5,m.f6,m.f7,m.f8,h4,m.fe,m.f4⟩;cases nr:Bool.and (beq nf 0) (beq ne 0)<;>simp only[nr] at h
        · have gs:∀ b,nf.testBit b=true->c4.testBit b=true:=fun b hb=>by
            rw[AA,AE] at hb;exact ew b ((e3 b).1 hb.1).1
          have gk:∀ b,ne.testBit b=true->c4.testBit b=true:=fun b hb=>(by rw[AA,AE] at hb;exact ew b ((e4 b).1 hb.1).1)
          have kh:∀ (p q:XS×ℕ) (b:ℕ),nf.testBit b=true -> (p∈b0\/p∈a0)->(q∈b0\/q∈a0) ->
              p.2.testBit b=true->q.2.testBit b=true->p.1.w.tt=q.1.w.tt:=by
            intro p q b jh hp hq c0 ex;rw[AA,AE] at jh;have nc:cx.testBit b=true:=(by rw[kv b,cm b,AF];rcases hp with h1|h2;{exact lI (dT ⟨p,h1,c0⟩)};{exact lR (dT ⟨p,h2,c0⟩)});have e9:es.testBit b=false:=(by have h2:=jh.2;rw[AC,nc] at h2;cases pv:es.testBit b;rfl;rw[pv] at h2;exact bN h2);have pm:((b0.map fst).map (fun e=>e.w.tt)).Nodup:=(by rw[e6,BP,BV];exact m.nd0);rcases hp with hp|hp<;>rcases hq with hq|hq
            · have pt:gc.testBit b=false:=by cases h2:gc.testBit b;rfl;have:=(hz b).2 (lI h2);rw[e9] at this;exact bN this
              have g1:f3.testBit b=true:=(by rw[cm b];exact dT ⟨p,hp,c0⟩);exact y0 cm kt pm (by rw[AC,g1,pt];rfl) hp hq c0 ex
            · exfalso;have g1:f3.testBit b=true:=(by rw[cm b];exact dT ⟨p,hp,c0⟩)
              have:=(hz b).2 (lR (lI ⟨g1,q,hq,ex⟩));rw[e9] at this;exact bN this
            · exfalso;have g1:f3.testBit b=true:=(by rw[cm b];exact dT ⟨q,hq,ex⟩)
              have:=(hz b).2 (lR (lI ⟨g1,p,hp,c0⟩));rw[e9] at this;exact bN this
            · obtain ⟨i,hi',rfl⟩:=getElem_of_mem hp;obtain ⟨j,pp,rfl⟩:=getElem_of_mem hq
              by_cases mx:i=j;· subst mx;rfl
              · exfalso
                have:=(hz b).2 (lR (lR ⟨i,j,hi',pp,mx,c0,ex⟩))
                rw[e9] at this;exact bN this
          have kg:∀ (p q:XS×ℕ) (b:ℕ),ne.testBit b=true -> (p∈ax\/p∈b1)->(q∈ax\/q∈b1) ->
              p.2.testBit b=true->q.2.testBit b=true->p.1.w.tt=q.1.w.tt:=by
            intro p q b jh hp hq c0 ex;rw[AA,AE] at jh;have nc:cs.testBit b=true:=(by rw[ku b,ch b,AF];rcases hp with h1|h2;{exact lI (dT ⟨p,h1,c0⟩)};{exact lR (dT ⟨p,h2,c0⟩)});have e9:eq.testBit b=false:=(by have h2:=jh.2;rw[AC,nc] at h2;cases pv:eq.testBit b;rfl;rw[pv] at h2;exact bN h2);have pj:((ax.map fst).map (fun e=>e.w.tt)).Nodup:=(by rw[dm,BP,BV];exact m.ndH);rcases hp with hp|hp<;>rcases hq with hq|hq
            · have ps:g2.testBit b=false:=by cases h2:g2.testBit b;rfl;have:=(hw b).2 (lI h2);rw[e9] at this;exact bN this
              have g0:f2.testBit b=true:=(by rw[ch b];exact dT ⟨p,hp,c0⟩);exact y0 ch ks pj (by rw[AC,g0,ps];rfl) hp hq c0 ex
            · exfalso;have g0:f2.testBit b=true:=(by rw[ch b];exact dT ⟨p,hp,c0⟩)
              have:=(hw b).2 (lR (lI ⟨g0,q,hq,ex⟩));rw[e9] at this;exact bN this
            · exfalso;have g0:f2.testBit b=true:=(by rw[ch b];exact dT ⟨q,hq,ex⟩)
              have:=(hw b).2 (lR (lI ⟨g0,p,hp,c0⟩));rw[e9] at this;exact bN this
            · obtain ⟨i,hi',rfl⟩:=getElem_of_mem hp;obtain ⟨j,pp,rfl⟩:=getElem_of_mem hq
              by_cases mx:i=j;· subst mx;rfl
              · exfalso
                have:=(hw b).2 (lR (lR ⟨i,j,hi',pp,mx,c0,ex⟩))
                rw[e9] at this;exact bN this
          have me:∀ p,(p∈b0\/p∈a0) -> ∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length),
                (p.2&&&nf).testBit (GS*rr+t)=true->c p.1.w.tt=0/\c5 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=fun p hp rr hr t hc eb=>by
            rw[AA,AE] at eb;have nu:uH.testBit (GS*rr+t)=true:=(by have h2:=eb.2;rw[AA,AE] at h2;exact h2.1);have b2:=((e3 _).1 nu).1;obtain ⟨e0,he0,nb,cd⟩:∃ e∈bh++a1,c e.w.tt=0/\c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=(by rcases d2 rr hr t hc b2 with h0|⟨eH,hv,fn,cc⟩;{exact h0};{exact absurd cc (k0 rr hr t hc nu eH hv fn)});rw[BJ] at he0;have ⟨q,hq,ph,ex⟩:∃ q,(q∈b0\/q∈a0)/\q.1=e0/\q.2.testBit (GS*rr+t)=true:=(by rcases he0 with hd|hf;{obtain ⟨q,hq,cb⟩:=mP1 (by rw[e6,BQ];exact hd);exact ⟨q,lI hq,cb,mc q hq rr hr t hc b2 (cb▸(m.hd0 e0 hd).1.1) (cb▸nb) (cb▸cd)⟩};{obtain ⟨q,hq,cb⟩:=mP1 (by rw[e5,BQ];exact hf);exact ⟨q,lR hq,cb,mb q hq rr hr t hc b2 (cb▸(m.hfr e0 hf).1.1) (cb▸nb) (cb▸cd)⟩});have kj:=kh p q (GS*rr+t) eb.2 hp hq eb.1 ex;rw[kj,ph];exact ⟨nb,cd⟩
          have md:∀ p,(p∈ax\/p∈b1) -> ∀ rr (hr:rr<(a5 tm).length) t (hc:t<(a5 fm).length),
                (p.2&&&ne).testBit (GS*rr+t)=true->c p.1.w.tt=hi/\c5 p.1.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=fun p hp rr hr t hc eb=>by
            rw[AA,AE] at eb;have nv:u0.testBit (GS*rr+t)=true:=(by have h2:=eb.2;rw[AA,AE] at h2;exact h2.1);have b2:=((e4 _).1 nv).1;obtain ⟨eH,hv,na,cc⟩:∃ e∈a2++a1,c e.w.tt=hi/\c5 e.w.tt ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc):=(by rcases d2 rr hr t hc b2 with ⟨e0,he0,ea,cd⟩|hH;{exact absurd cd (k1 rr hr t hc nv e0 he0 ea)};{exact hH});rw[BJ] at hv;have ⟨q,hq,ph,ex⟩:∃ q,(q∈ax\/q∈b1)/\q.1=eH/\q.2.testBit (GS*rr+t)=true:=(by rcases hv with hs|hf;{obtain ⟨q,hq,cb⟩:=mP1 (by rw[dm,BQ];exact hs);exact ⟨q,lI hq,cb,m2 q hq rr hr t hc b2 (cb▸(m.hsH eH hs).1.1) (cb▸na) (cb▸cc)⟩};{obtain ⟨q,hq,cb⟩:=mP1 (by rw[hn,BQ];exact hf);exact ⟨q,lR hq,cb,m1 q hq rr hr t hc b2 (cb▸(m.hfr eH hf).1.1) (cb▸na) (cb▸cc)⟩});have kj:=kg p q (GS*rr+t) eb.2 hp hq eb.1 ex;rw[kj,ph];exact ⟨na,cc⟩
          obtain ⟨nd0,qn,pe,mv,mt⟩:=T8 fx fy gs b0
            (fun p hp=>by
              have c2:p.1∈bh:=(by rw[← BQ,← e6];exact mM hp)
              exact ⟨(m.hd0 p.1 c2).1,(m.hd0 p.1 c2).2,fun rr hr t hc hb=>(me p (lI hp) rr hr t hc hb).2⟩)
            _ [] _ (by simp)
          rw[pe] at h
          obtain ⟨p3,q5,q3,qq,qm,pc,mu,ms,mr,fb⟩:=ba c1 pq fx fy gk ax
            (fun p hp=>by
              have c2:p.1∈a2:=(by rw[← BQ,← dm];exact mM hp)
              exact ⟨(m.hsH p.1 c2).1,(m.hsH p.1 c2).2,fun rr hr t hc hb=>(md p (lI hp) rr hr t hc hb).2⟩)
            _ [] _ _ _ qn (by simp) h4
          rw[pc] at h
          have n2:∀ e∈p3,∀ b,e.w.sp.testBit b=true->v.testBit b=true:=fun e he b hb=>by
            obtain ⟨e0,he0|he0,qc⟩:=mr e he
            · have hm:e0∈a2:=by rwa[dm,BQ] at he0
              exact m.fe e0 hm b (qc▸hb)
            {simp at he0}
          obtain ⟨j2,j3,j1,q4,q2,qp,ca,qk,pd,nm,k2,h5,ey,fd,kz⟩:=
            Z6 c1 pq fx fy gs gk a0 b1 _ [] nd0 p3 q5 q3 qq v qm
              (by rw[e5,hn])
              (fun p hp=>by
                have c2:p.1∈a1:=(by rw[← BQ,← e5];exact mM hp)
                exact ⟨(m.hfr p.1 c2).1,(m.hfr p.1 c2).2,me p (lR hp)⟩)
              (fun p hp=>md p (lR hp)) (by simp) mt ms fb n2
          rw[pd] at h;cases qk;{dsimp only at h;exact bN h}
          · dsimp only at h;have mh:nd0.map (fun e=>e.w.tt)=bh.map (fun e=>e.w.tt):=(by rw[mv,BN,BR];rw[show b0.map (fun p=>p.1.w.tt)=(b0.map fst).map (fun e=>e.w.tt) by simp[BZ]];rw[e6,BP,List.reverse_reverse]);have mg:p3.map (fun e=>e.w.tt)=a2.map (fun e=>e.w.tt):=(by rw[mu,BN,BR];rw[show ax.map (fun p=>p.1.w.tt)=(ax.map fst).map (fun e=>e.w.tt) by simp[BZ]];rw[dm,BP,List.reverse_reverse])
            have e1:(j2.map (fun e=>e.w.tt)++j3.map (fun e=>e.w.tt)++j1.map (fun e=>e.w.tt)).Perm
                (a1.map (fun e=>e.w.tt)++bh.map (fun e=>e.w.tt)++a2.map (fun e=>e.w.tt)):=by
              refine nm.trans ?_;simp only[BN,BR,mh,mg];have hr:(a0.map (fun p=>p.1.w.tt)).Perm (a1.map (fun e=>e.w.tt)):=(by rw[show a0.map (fun p=>p.1.w.tt)=(a0.map fst).map (fun e=>e.w.tt) by simp[BZ]];rw[e5,BP];exact List.reverse_perm _);exact (hr.append_right _).append_right _
            have mf:(a1.map (fun e=>e.w.tt)++bh.map (fun e=>e.w.tt)++a2.map (fun e=>e.w.tt)).Nodup:=by
              rw[BT,BT]
              refine ⟨⟨m.ndF,m.nd0,fun a ha b hb=>by
                obtain ⟨e,he,rfl⟩:=mP1 ha;obtain ⟨u,hu,rfl⟩:=mP1 hb;exact m.f5 e he u hu⟩,m.ndH,?_⟩
              intro a ha b hb;rw[BJ] at ha;obtain ⟨u,hu,rfl⟩:=mP1 hb;rcases ha with hf|hd;{obtain ⟨e,he,rfl⟩:=mP1 hf;exact m.f6 e he u hu};{obtain ⟨e,he,rfl⟩:=mP1 hd;intro f0;have h1:=(m.hd0 e he).2;have h2:=(m.hsH u hu).2;rw[f0] at h1;omega}
            have c3:=e1.nodup_iff.2 mf;rw[BT,BT] at c3
            have nq:∀ x∈S,x∉P->c x=0->∃ e∈j3++j2,e.w.tt=x:=fun x mp j4 hcx=>by
              obtain ⟨e,he,rfl⟩:=m.f7 x mp j4 hcx;have c2:e.w.tt∈j2.map (fun u=>u.w.tt)++j3.map (fun u=>u.w.tt)++j1.map (fun u=>u.w.tt):=(by rw[e1.mem_iff];simp only[BJ] at he ⊢;rcases he with hd|hf;exact lI (lR (mM hd));exact lI (lI (mM hf)));simp only[BJ,BL] at c2;rcases c2 with (⟨u,hu,f0⟩|⟨u,hu,f0⟩)|⟨u,hu,f0⟩;{exact ⟨u,mR _ hu,f0⟩};{exact ⟨u,mL _ hu,f0⟩}
              · have:=(ey u hu).2;rw[f0] at this;omega
            have ma:∀ x∈S,x∉P->c x=hi->∃ e∈j1++j2,e.w.tt=x:=fun x mp j4 hcx=>by
              obtain ⟨e,he,rfl⟩:=m.f8 x mp j4 hcx;have c2:e.w.tt∈j2.map (fun u=>u.w.tt)++j3.map (fun u=>u.w.tt)++j1.map (fun u=>u.w.tt):=(by rw[e1.mem_iff];simp only[BJ] at he ⊢;rcases he with hs|hf;exact lR (mM hs);exact lI (lI (mM hf)));simp only[BJ,BL] at c2;rcases c2 with (⟨u,hu,f0⟩|⟨u,hu,f0⟩)|⟨u,hu,f0⟩;{exact ⟨u,mR _ hu,f0⟩}
              · have:=(h5 u hu).2;rw[f0] at this;omega
              {exact ⟨u,mL _ hu,f0⟩}
            have mj:∀ x∈S,(x∈P\/c x=hi)->∀ rr (hr:rr<(a5 tm).length),∀ t (hc:t<(a5 fm).length),
                y8 x ((a5 tm)[rr]'hr) ((a5 fm)[t]'hc)->(z|||(ca|||r5 j2)).testBit (GS*rr+t)=true:=by
              intro x mp qa rr hr t hc kx;rw[AB,AB,AF,AF];rcases qa with j4|hcx;{exact lI (ff x j4 rr hr t hc kx)};{by_cases j4:x∈P;{exact lI (ff x j4 rr hr t hc kx)};{obtain ⟨w0,px,rfl⟩:=ma x mp j4 hcx;rw[BJ] at px;rcases px with hs|hf;{exact lR (lI (kz w0 hs _ (b6 fy (ey w0 hs).1.1.ws hr hc kx)))};{exact lR (lR ((p6 j2 _).2 ⟨w0,hf,b6 fy (k2 w0 hf).1.1.ws hr hc kx⟩))}}}
            exact pr j2 j3 j1 q4 q2 qp ca ⟨c3.1.1,c3.1.2.1,c3.2.1,k2,h5,ey, fun e he u hu=>c3.1.2.2 _ (mM he) _ (mM hu), fun e he u hu=>c3.2.2 _ (mL _ (mM he)) _ (mM hu), nq,ma,fd,kz,mj⟩ h
        · cases qh:Bool.or (Bool.not (beq (bs|||a9 u0) bs)) (Bool.not (beq (Yh|||g3 u0) Yh))<;>rw[qh] at h<;>dsimp only at h
          {exact bN h};{exact pr a1 bh a2 _ _ _ v mw h}
    {exact bN h}
  · simp only[p1] at h;rw[t5 c1 (fun u hu=>⟨(m.hd0 u hu).1.1,(m.hd0 u hu).2⟩) [] (by simp)] at h;dsimp only at h;rw[b8] at h;rw[z9 c1 hk m.f9 m.f4] at h;dsimp only at h;cases ec
    · dsimp only at h;simp only[b8,nx,nl,no] at h;cases kk:beq s 0<;>rw[kk] at h<;>dsimp only at h
      {exact e7 h};{exact bN h}
    {exact pr a1 bh a2 ke bs Yh v m h}
 induction nd with
 | zero => exact e8 false (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ _ _ hf => bN hf)
 | succ n ih => exact e8 true (W8 c4 z n) ih
lemma S5 {tm fm hi:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {c4:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (e4:KS tm fm S hi f c4 c Pi) (cd:u5 tm fm S P true hi f c4 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {v c1:ℕ} {j:J XS} (c2:∀ x∈P,∀ r (hr:r<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length), y8 x ((a5 tm)[r]'hr) ((a5 fm)[ci]'hc)->v.testBit (GS*r+ci)=true) (nt:J K1) :
  let c0:=fM tm fm
  ∀ xc1 xs1 y1 sp1 m d0,
    ((j++d0++m++a8 nt).map (fun e=>e.w.tt)).Nodup ->
    (∀ e∈j,b9 tm fm S c4 e/\(c e.w.tt=0\/c e.w.tt=hi)) ->
    (∀ e∈d0,b9 tm fm S c4 e/\c e.w.tt=0) ->
    (∀ e∈m,b9 tm fm S c4 e/\c e.w.tt=hi) ->
    (∀ e∈a8 nt,b9 tm fm S c4 e) ->
    (∀ cm∈nt,T7 hi c cm) ->
    (∀ x∈S,x∉P->∃ e∈j++d0++m++a8 nt,e.w.tt=x) ->
    d4 tm fm hi Pi xc1 xs1 y1 ->
    (∀ e∈m,∀ k,e.w.sp.testBit k=true->sp1.testBit k=true) ->
    z6 c0 v c1 j nt xs1 y1 sp1 m d0=true->False:=by
 intro c0;have e6:1≤hi:=cd.2.1 rfl
 induction nt with
 | nil =>
  intro xc1 xs1 y1 sp1 m d0 z cb cc ca _ _ ax f9 b2 h;simp only[a8,CX,BR] at z ax;have cs:(j.map (fun e=>e.w.tt)).Nodup:=(by rw[CH,BT] at z;rw[CH,BT] at z;exact z.1.1);have d1:(d0.map (fun e=>e.w.tt)).Nodup:=(by rw[CH,BT] at z;rw[CH,BT] at z;exact z.1.2.1);have cx:(m.map (fun e=>e.w.tt)).Nodup:=(by rw[CH,BT] at z;exact z.2.1);have f5:∀ e∈j,∀ u∈d0,e.w.tt≠u.w.tt:=fun e s u hu=>(by rw[CH,BT] at z;rw[CH,BT] at z;exact z.1.2.2 _ (mM s) _ (mM hu));have f6:∀ e∈j,∀ u∈m,e.w.tt≠u.w.tt:=fun e s u hu=>(by rw[CH,BT] at z;exact z.2.2 _ (mM (mL _ s)) _ (mM hu))
  have f7:∀ x∈S,x∉P->c x=0->∃ e∈d0++j,e.w.tt=x:=fun x b1 a1 hcx=>by
    obtain ⟨e,s,rfl⟩:=ax x b1 a1;simp only[BJ] at s ⊢;rcases s with (hf|h0)|hs;{exact ⟨e,lR hf,rfl⟩};{exact ⟨e,lI h0,rfl⟩}
    · have:=(ca e hs).2;omega
  have f8:∀ x∈S,x∉P->c x=hi->∃ e∈m++j,e.w.tt=x:=fun x b1 a1 hcx=>by
    obtain ⟨e,s,rfl⟩:=ax x b1 a1;simp only[BJ] at s ⊢;rcases s with (hf|h0)|hs;{exact ⟨e,lR hf,rfl⟩}
    · have:=(cc e h0).2;omega
    {exact ⟨e,lI hs,rfl⟩}
  have f4:∀ x∈S,(x∈P\/c x=hi)->∀ rr (hr:rr<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
      y8 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->(v|||(sp1|||r5 j)).testBit (GS*rr+ci)=true:=by
    intro x b1 e5 rr hr ci hc c5;rw[AB,AB,AF,AF];rcases e5 with a1|hcx;{exact lI (c2 x a1 rr hr ci hc c5)};{by_cases a1:x∈P;{exact lI (c2 x a1 rr hr ci hc c5)};{obtain ⟨w0,dm,rfl⟩:=f8 x b1 a1 hcx;rw[BJ] at dm;rcases dm with hs|hf;{exact lR (lI (b2 w0 hs _ (b6 fy (ca w0 hs).1.1.ws hr hc c5)))};{exact lR (lR ((p6 j _).2 ⟨w0,hf,b6 fy (cb w0 hf).1.1.ws hr hc c5⟩))}}}
  exact W7 e4 cd fx fy c2 c1 j d0 m xc1 xs1 y1 sp1 ⟨cs,d1,cx,cb,cc,ca,f5,f6,f7,f8,f9,b2,f4⟩ h
 | cons cm t ih =>
  intro xc1 xs1 y1 sp1 m d0 z cb cc ca q c3 ax f9 b2 h;have a2:=c3 cm (by simp)
  have bh:∀ L:J XS,(∀ e∈L,b9 tm fm S c4 e/\c e.w.tt=hi) ->
      d4 tm fm hi Pi (xc1|||ap L) (xs1|||Q8 L) (y1|||dr L):=fun L hL=>by
    induction L with
    | nil => simpa[ap,Q8,dr] using f9
    | cons e ls ihL => have h1:=ihL (fun x hx=>hL x (by simp[hx]));have h2:=h1.or_wire e4 e6 fy (hL e (by simp)).1 (hL e (by simp)).2;have e2:(xc1|||ap ls)|||e.x=xc1|||ap (e :: ls):=(by change (xc1|||ap ls)|||e.x=xc1|||(e.x|||ap ls);rw[AW,Nat.or_comm (ap ls) e.x]);have e1:(xs1|||Q8 ls)|||e.xs=xs1|||Q8 (e :: ls):=(by change (xs1|||Q8 ls)|||e.xs=xs1|||(e.xs|||Q8 ls);rw[AW,Nat.or_comm (Q8 ls) e.xs]);have e8:(y1|||dr ls)|||e.y=y1|||dr (e :: ls):=(by change (y1|||dr ls)|||e.y=y1|||(e.y|||dr ls);rw[AW,Nat.or_comm (dr ls) e.y]);rw[e2,e1,e8] at h2;exact h2
  have ch:(∀ x∈cm.a,c x.w.tt=hi)/\(∀ y∈cm.b,c y.w.tt=0) \/
        (∀ x∈cm.a,c x.w.tt=0)/\(∀ y∈cm.b,c y.w.tt=hi):=by
    cases ha:cm.a with
    | nil =>
      cases hb:cm.b with
      | nil => exact lI ⟨by simp,by simp⟩
      | cons b0 bs => rcases a2.2.2.2.2 b0 (by simp[hb]) with h0|hhi';{exact lI ⟨by simp,fun y hy=>by rw[a2.2.1 y (hb.symm▸hy) b0 (by simp[hb]),h0]⟩};{exact lR ⟨by simp,fun y hy=>by rw[a2.2.1 y (hb.symm▸hy) b0 (by simp[hb]),hhi']⟩}
    | cons a0 as => rcases a2.2.2.2.1 a0 (by simp[ha]) with h0|hhi';{refine lR ⟨fun x hx=>by rw[a2.1 x (ha.symm▸hx) a0 (by simp[ha]),h0],fun y hy=>?_⟩;have h1:=a2.2.2.1 a0 (by simp[ha]) y hy;have h2:=a2.2.2.2.2 y hy;omega};{refine lI ⟨fun x hx=>by rw[a2.1 x (ha.symm▸hx) a0 (by simp[ha]),hhi'],fun y hy=>?_⟩;have h1:=a2.2.2.1 a0 (by simp[ha]) y hy;have h2:=a2.2.2.2.2 y hy;omega}
  change @rec (fun _=>O) false
    (st (lor xs1 (Q8 cm.b)) fun xs1B => st (lor y1 (dr cm.b)) fun y1B => st (lor sp1 (r5 cm.b)) fun sp1B => z6 c0 v c1 j t xs1B y1B sp1B (j6 cm.b m) (j6 cm.a d0))
    (st (lor xs1 (Q8 cm.a)) fun xs1A => st (lor y1 (dr cm.a)) fun y1A => st (lor sp1 (r5 cm.a)) fun sp1A => z6 c0 v c1 j t xs1A y1A sp1A (j6 cm.a m) (j6 cm.b d0))=true at h
  cases hA:z6 c0 v c1 j t (xs1|||Q8 cm.a) (y1|||dr cm.a) (sp1|||r5 cm.a) (j6 cm.a m) (j6 cm.b d0);{simp only[b8,no,hA] at h;exact bN h}
  · simp only[b8,no,hA] at h;rcases ch with ⟨e3,e7⟩|⟨e9,e0⟩
    · have hp:(j++j6 cm.b d0++j6 cm.a m++a8 t).Perm (j++d0++m++a8 (cm :: t)):=by
       simp only[a8,CY,d5];have p1:((cm.a++cm.b)++(d0++m)).Perm ((cm.b++d0)++(cm.a++m)):=(by have q1:=(pAC (l₁:=cm.a) (l₂:=cm.b)).append_right (d0++m);have q2:=Perm.append_left cm.b ((pAC (l₁:=cm.a) (l₂:=d0)).append_right m);simp only[BS] at q1 q2 ⊢;exact q1.trans q2);have p2:=Perm.append_left j ((pAC (l₁:=d0++m) (l₂:=cm.a++cm.b)).trans p1);simpa only[BS] using (p2.append_right (t.flatMap (fun c=>c.a++c.b))).symm
      exact ih (xc1|||ap cm.a) (xs1|||Q8 cm.a) (y1|||dr cm.a) (sp1|||r5 cm.a) (j6 cm.a m) (j6 cm.b d0) ((hp.map _).nodup_iff.2 z) cb (fun e s=>by rw[d5,BJ] at s;rcases s with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR h1)⟩),e7 e h1⟩;exact cc e h2) (fun e s=>by rw[d5,BJ] at s;rcases s with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI h1)⟩),e3 e h1⟩;exact ca e h2) (fun e s=>q e (by obtain ⟨c,hc,d2⟩:=mem_flatMap.1 s;exact mem_flatMap.2 ⟨c,mC _ hc,d2⟩)) (fun c hc=>c3 c (by simp[hc])) (fun x b1 a1=>by obtain ⟨e,s,rfl⟩:=ax x b1 a1;exact ⟨e,hp.mem_iff.2 s,rfl⟩) (bh cm.a (fun e s=>⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI s)⟩),e3 e s⟩)) (fun e s b hb=>by rw[AB,AF];rw[d5,BJ] at s;rcases s with h1|h2;exact lR ((p6 cm.a _).2 ⟨e,h1,hb⟩);exact lI (b2 e h2 b hb)) hA
    · have hp:(j++j6 cm.a d0++j6 cm.b m++a8 t).Perm (j++d0++m++a8 (cm :: t)):=by
       simp only[a8,CY,d5];have p1:((cm.a++cm.b)++(d0++m)).Perm ((cm.a++d0)++(cm.b++m)):=(by have q2:=Perm.append_left cm.a ((pAC (l₁:=cm.b) (l₂:=d0)).append_right m);simpa only[BS] using q2);have p2:=Perm.append_left j ((pAC (l₁:=d0++m) (l₂:=cm.a++cm.b)).trans p1);simpa only[BS] using (p2.append_right (t.flatMap (fun c=>c.a++c.b))).symm
      exact ih (xc1|||ap cm.b) (xs1|||Q8 cm.b) (y1|||dr cm.b) (sp1|||r5 cm.b) (j6 cm.b m) (j6 cm.a d0) ((hp.map _).nodup_iff.2 z) cb (fun e s=>by rw[d5,BJ] at s;rcases s with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lI h1)⟩),e9 e h1⟩;exact cc e h2) (fun e s=>by rw[d5,BJ] at s;rcases s with h1|h2;exact ⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR h1)⟩),e0 e h1⟩;exact ca e h2) (fun e s=>q e (by obtain ⟨c,hc,d2⟩:=mem_flatMap.1 s;exact mem_flatMap.2 ⟨c,mC _ hc,d2⟩)) (fun c hc=>c3 c (by simp[hc])) (fun x b1 a1=>by obtain ⟨e,s,rfl⟩:=ax x b1 a1;exact ⟨e,hp.mem_iff.2 s,rfl⟩) (bh cm.b (fun e s=>⟨q e (mem_flatMap.2 ⟨cm,by simp,mem_append.2 (lR s)⟩),e0 e s⟩)) (fun e s b hb=>by rw[AB,AF];rw[d5,BJ] at s;rcases s with h1|h2;exact lR ((p6 cm.b _).2 ⟨e,h1,hb⟩);exact lI (b2 e h2 b hb)) h
lemma K4 {tm fm hi:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {e2:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ec:KS tm fm S hi f e2 c Pi) (cx:u5 tm fm S P true hi f e2 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {a0:ℕ} {prom m:J XS} (c2:∀ e∈prom,p7 tm fm e.w) (c3:∀ x∈P,∃ e∈prom,e.w.tt=x) (e8:(m.map (fun e=>e.w.tt)).Nodup) (a2:∀ e∈m,b9 tm fm S e2 e/\(c e.w.tt=0\/c e.w.tt=hi)) (eb:∀ x∈S,x∉P->∃ e∈m,e.w.tt=x) :
  let s:=fM tm fm
  B1 s a0 prom m=true->False:=by
 intro s h;unfold B1 at h;rw[b8] at h;set j:=r5 prom
 have d1:∀ (l:J XS) (cs:J K1), ((l.filter (fun e=>!beq e.x 0)++a8 cs).map (fun e=>e.w.tt)).Nodup -> (∀ e∈l,e∈m)->(∀ e∈a8 cs,e∈m) -> (∀ cm∈cs,T7 hi c cm/\A6 cm) -> ∃ v,B0 s j a0 m l cs=B0 s j a0 m [] v /\ (a8 v).Perm (l.filter (fun e=>!beq e.x 0)++a8 cs) /\
     (∀ cm∈v,T7 hi c cm/\A6 cm):=by
  intro l;induction l with
  | nil => intro cs _ _ _ c5;exact ⟨cs,rfl,Perm.refl _,c5⟩
  | cons e t ih =>
   intro cs r hl d2 c5
   change ∃ v,@rec (fun _=>O)
     (A3 true (B0 s j a0 m t) e cs [e] [] [])
     (B0 s j a0 m t cs) (beq e.x 0)=_/\_
   cases hx:beq e.x 0
   · simp only[hx,CG,CW,↓reduceIte,CB] at r ⊢;have ea:=hl e (by simp);obtain ⟨e9,c0⟩:=a2 e ea;have bh:((a8 cs++[e]++[]++a8 []).map (fun (u:XS)=>u.w.tt)).Nodup:=(by simp only[a8,CX,BR];rw[BM,BU] at r;have ch:(a8 cs).Sublist (t.filter (fun x=>!beq x.x 0)++a8 cs):=List.sublist_append_right _ _;have ca:=r.2.sublist (ch.map _);have a1:e.w.tt∉(a8 cs).map (fun (u:XS)=>u.w.tt):=fun hm=>r.1 ((ch.map _).subset hm);exact ((pAC (l₁:=a8 cs) (l₂:=[e])).map _).nodup_iff.2 (nodup_cons.2 ⟨a1,ca⟩));have e0:T7 hi c ⟨[e],[]⟩:=⟨fun x hx y hy=>by simp at hx hy;rw[hx,hy],by simp,by simp,fun x hx=>by simp at hx;rw[hx];exact c0,by simp⟩;have cd:A6 ⟨[e],[]⟩:=⟨fun _=>rfl,fun h0=>absurd rfl h0⟩
     obtain ⟨e3,eq,ax,e7⟩:=U9 ec (cx.2.1 rfl) true _ e e9.1 c0 cs [e] [] [] bh
      (fun u hu=>by simp only[a8,CX,BR,BJ,BW] at hu;rcases hu with h1|rfl;exact (a2 u (d2 u h1)).1.1;exact e9.1)
      c5 (by simp) e0 cd (by simp) (fun x hx=>by simp at hx;rw[hx]) (by simp)
     have b0:(t.filter (fun x=>!beq x.x 0)++a8 e3).Perm (e :: (t.filter (fun x=>!beq x.x 0)++a8 cs)):=(by have p1:(a8 e3).Perm (e :: a8 cs):=ax.trans (by simpa only[a8,CX,BR,BX] using pAC (l₁:=a8 cs) (l₂:=[e]));exact (Perm.append_left _ p1).trans pMd)
     obtain ⟨v,e5,c4,e6⟩:=ih e3 ((b0.map _).nodup_iff.2 r) (fun u hu=>hl u (by simp[hu]))
      (fun u hu=>by have:=ax.subset hu;simp only[a8,CX,BR,BJ,BW] at this;rcases this with h1|rfl;exact d2 u h1;exact ea) e7
     exact ⟨v,eq.trans e5,c4.trans b0,e6⟩
   {simp only[hx,CG,CV,AJ,↓reduceIte] at r ⊢;exact ih cs r (fun u hu=>hl u (by simp[hu])) d2 c5}
 have b2:((m.filter (fun e=>!beq e.x 0)++a8 []).map (fun e=>e.w.tt)).Nodup:=(by simp only[a8,CX,BR];exact e8.sublist (filter_sublist.map _));obtain ⟨v,cc,z,cb⟩:=d1 m [] b2 (fun _ h=>h) (by simp[a8]) (by simp);rw[cc] at h;change x5 m [] (fun ew=>u7 v ew [] (fun e1 nt=>z6 s j a0 e1 nt 0 0 0 [] []))=true at h;rw[V7,K8] at h;set pr:=m0 v (k4 m []) [];obtain ⟨b1,bs,_⟩:=N3 v (k4 m []) [] (by simp);have q:(pr.1++a8 pr.2).Perm m:=(by refine b1.trans ?_;simp only[a8,CX,BR] at z ⊢;exact ((z.append_right _).trans pAC).trans (T3 m))
 have dm:∀ x∈P,∀ rr (hr:rr<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
   y8 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->j.testBit (GS*rr+ci)=true:=fun x d0 rr hr ci hc e4=>by
  obtain ⟨w,hw,rfl⟩:=c3 x d0;exact (p6 prom _).2 ⟨w,hw,b6 fy (c2 w hw) hr hc e4⟩
 have c1:d4 tm fm hi Pi 0 0 0:=d4.zero tm fm hi Pi;exact S5 ec cx fx fy dm pr.2 0 0 0 0 [] [] (by simpa only[BR] using (q.map _).nodup_iff.2 e8) (fun e he=>a2 e (q.subset (mL _ he))) (by simp) (by simp) (fun e he=>(a2 e (q.subset (mR _ he))).1) (fun cm es=>((bs cm es).elim (cb cm) (fun h0=>by simp at h0)).1) (fun x ef d0=>by obtain ⟨e,he,rfl⟩:=eb x ef d0;exact ⟨e,by simpa only[BR] using q.mem_iff.2 he,rfl⟩) c1 (by simp) h
lemma P0 {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {ca:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S 2 f ca c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {cb c0 c1 c2:J XS} {c4 fn ax y1 a0 ff bh y2 c5:ℕ} (j:jc tm fm S ca c Pi cb c4 c0 c1 fn ax y1 a0 c2 ff bh y2 c5) :
  let v:=fM tm fm
  G9 v cb c4 c0 c1 ax y1 a0 c2 bh y2 c5=true->False:=by
 intro v h;unfold G9 at h;simp only[b8,T2] at h;obtain ⟨_,e5,g0,e0,eb,f7,hcov1,hcov2⟩:=T1 q fy j;set r:=Q1 (lor a0 c4) (lor (lor a0 c4) c5) ax y1 bh y2 c1 c2 cb c0
 have ft:b3 ax y1 (a0|||r5 r.f1)=true:=
  d8 q le_rfl j.fb fun x e3 g2 e7 s hr t hc b1=>(by have f0:c x=1:=(by omega);obtain ⟨e,he,rfl⟩:=hcov1 x e3 f0;rw[AB,AF];rw[BJ] at he;rcases he with h1|h2;{exact lI (j.hcov1 e h1 _ (b6 fy (j.hc1 e h1).1.1.ws hr hc b1))};{exact lR ((p6 r.f1 _).2 ⟨e,h2,b6 fy (j.hfr e (e0 e h2)).1.ws hr hc b1⟩)})
 have fr:b3 bh y2 ((a0|||r5 r.f1)|||(c5|||r5 r.f2))=true:=
  d8 q (by omega) j.fd fun x e3 g2 e7 s hr t hc b1=>(by have f0:c x=1\/c x=2:=(by omega);rw[AB,AB,AB,AF,AF,AF];rcases f0 with h1|h2;{obtain ⟨e,he,rfl⟩:=hcov1 x e3 h1;rw[BJ] at he;rcases he with ha|hb;{exact lI (lI (j.hcov1 e ha _ (b6 fy (j.hc1 e ha).1.1.ws hr hc b1)))};{exact lI (lR ((p6 r.f1 _).2 ⟨e,hb,b6 fy (j.hfr e (e0 e hb)).1.ws hr hc b1⟩))}};{obtain ⟨e,he,rfl⟩:=hcov2 x e3 h2;rw[BJ] at he;rcases he with ha|hb;{exact lR (lI (j.hcov2 e ha _ (b6 fy (j.hc2 e ha).1.1.ws hr hc b1)))};{exact lR (lR ((p6 r.f2 _).2 ⟨e,hb,b6 fy (j.hfr e (eb e hb)).1.ws hr hc b1⟩))}})
 have ew:C3 r.d0 []=false:=t5 q (fun u hu=>⟨(e5 u hu).1.1,(e5 u hu).2⟩) [] (by simp);rw[ew] at h;dsimp only at h;simp only[no,nl] at h;rw[ft] at h;dsimp only at h;rw[fr] at h;dsimp only at h;rw[s7,s7,s7] at h;set cx:=m7 r.d0 [];set e9:=m7 c1 [];set e8:=m7 c2 [];have ec:∀ u∈cx,b9 tm fm S ca u/\c u.w.tt=0:=fun u hu=>e5 u ((p8 r.d0 [] u hu).elim id (fun h=>by simp at h));have eq:∀ u∈e9,b9 tm fm S ca u/\c u.w.tt=1:=fun u hu=>j.hc1 u ((p8 c1 [] u hu).elim id (fun h=>by simp at h));have ef:∀ u∈e8,b9 tm fm S ca u/\c u.w.tt=2:=fun u hu=>j.hc2 u ((p8 c2 [] u hu).elim id (fun h=>by simp at h));set u0:=b5 cx r.nfr (b5 cx r.d0 v);set u1:=b5 e9 r.f1 (b5 e9 c1 v);set u2:=b5 e8 r.f2 (b5 e8 c2 v);have b0:∀ b,u0.testBit b=true->v.testBit b=true:=fun b hb=>c7 cx r.d0 v b (c7 cx r.nfr _ b hb)
 have dm:∀ s (hr:s<(a5 tm).length) t (hc:t<(a5 fm).length),
   u0.testBit (GS*s+t)=true->∀ y∈S,c y=0->¬ ca y ((a5 tm)[s]'hr) ((a5 fm)[t]'hc):=by
  intro s hr t hc hu y b2 hcy a1;obtain ⟨e,he,rfl⟩:=f7 y b2 hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy ec r.d0 v s hr t hc (c7 cx r.nfr _ _ hu) e h1 (e5 e h1).1.1 hcy a1};{exact d7 q fx fy ec r.nfr _ s hr t hc hu e h2 (j.hfr e (g0 e h2)).1 hcy a1}
 have cm:∀ s (hr:s<(a5 tm).length) t (hc:t<(a5 fm).length),
   u1.testBit (GS*s+t)=true->∀ y∈S,c y=1->¬ ca y ((a5 tm)[s]'hr) ((a5 fm)[t]'hc):=by
  intro s hr t hc hu y b2 hcy a1;obtain ⟨e,he,rfl⟩:=hcov1 y b2 hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy eq c1 v s hr t hc (c7 e9 r.f1 _ _ hu) e h1 (j.hc1 e h1).1.1 hcy a1};{exact d7 q fx fy eq r.f1 _ s hr t hc hu e h2 (j.hfr e (e0 e h2)).1 hcy a1}
 have d2:∀ s (hr:s<(a5 tm).length) t (hc:t<(a5 fm).length),
   u2.testBit (GS*s+t)=true->∀ y∈S,c y=2->¬ ca y ((a5 tm)[s]'hr) ((a5 fm)[t]'hc):=by
  intro s hr t hc hu y b2 hcy a1;obtain ⟨e,he,rfl⟩:=hcov2 y b2 hcy;rw[BJ] at he;rcases he with h1|h2;{exact d7 q fx fy ef c2 v s hr t hc (c7 e8 r.f2 _ _ hu) e h1 (j.hc2 e h1).1.1 hcy a1};{exact d7 q fx fy ef r.f2 _ s hr t hc hu e h2 (j.hfr e (eb e h2)).1 hcy a1}
 have e4:(u0&&&u1)&&&u2=0:=by
  apply tE;intro b;rw[AA,AA,AD]
  cases h0:u0.testBit b;· simp
  cases h1:u1.testBit b;· simp
  cases h2:u2.testBit b;· simp
  exfalso;have c3:=b0 b h0;rw[B7 fy b,AE,CP,CP] at c3;have a2:GS*(b/GS)+b %GS=b:=nDM b GS;have d1:TF tm fm ((a5 tm)[b/GS]) ((a5 fm)[b %GS]):=⟨((b7 tm _).1 (gM c3.1)).2,((b7 fm _).1 (gM c3.2)).2⟩;obtain ⟨z,m⟩:=q.own _ _ d1;have ea:=q.lab _ z
  have:c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=0\/c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=1\/c (f ((a5 tm)[b/GS]) ((a5 fm)[b %GS]))=2:=(by omega)
  rcases this with gc|hc1|hc2;{exact dm (b/GS) c3.1 (b %GS) c3.2 (by rwa[a2]) _ z gc m};{exact cm (b/GS) c3.1 (b %GS) c3.2 (by rwa[a2]) _ z hc1 m};{exact d2 (b/GS) c3.1 (b %GS) c3.2 (by rwa[a2]) _ z hc2 m}
 have e1:beq ((u0&&&u1)&&&u2) 0=true:=(by rw[e4];rfl);rw[e1] at h;dsimp only at h
 have ch:d4 tm fm 1 Pi (fn|||(a9 (u0&&&u2) %GAllY)) (ax|||a9 (u0&&&u2)) (y1|||g3 (u0&&&u2)):=
  j.fb.or_mask fx fy (fun b hb=>b0 b (by rw[AA,AE] at hb;exact hb.1))
   fun s hr t hc hb=>by
    rw[AA,AE] at hb;have d1:TF tm fm ((a5 tm)[s]) ((a5 fm)[t]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨z,m⟩:=q.own _ _ d1;have ea:=q.lab _ z
    have f3:c (f ((a5 tm)[s]) ((a5 fm)[t]))=1:=by
     have:c (f ((a5 tm)[s]) ((a5 fm)[t]))=0\/c (f ((a5 tm)[s]) ((a5 fm)[t]))=1\/c (f ((a5 tm)[s]) ((a5 fm)[t]))=2:=(by omega)
     rcases this with h0|h1|h2;{exact absurd m (dm s hr t hc hb.1 _ z h0)};{exact h1};{exact absurd m (d2 s hr t hc hb.2 _ z h2)}
    exact f3▸q.s2 _ z (by omega) _ _ m
 have fc:((ax|||a9 (u0&&&u2))*(y1|||g3 (u0&&&u2)))&&&u1=0:=by
  apply tE;intro b;rw[AA,AD]
  cases h2:u1.testBit b;· simp
  cases h1:((ax|||a9 (u0&&&u2))*(y1|||g3 (u0&&&u2))).testBit b;· simp
  exfalso;rw[ch.hxs,(c9 _ _ (a3 tm) ch.hy_lt).2] at h1;simp only[AE,CP] at h1;obtain ⟨cc,f1,ey⟩:=ch.hx (b/GS) h1.1.2;obtain ⟨cs,t1,ex⟩:=ch.hy (b %GS) h1.2;obtain ⟨y,b2,g1,e6,bs⟩:=q.s3 1 _ _ (by omega) (q.fq 1 _ _ _ _ ey ex);have a2:GS*(b/GS)+b %GS=b:=nDM b GS;exact cm (b/GS) cc (b %GS) cs (by rwa[a2]) y b2 (by omega) bs
 have e2:@rec (fun _=>O) (Bool.not (beq ((mul (ax|||a9 (u0&&&u2)) (y1|||g3 (u0&&&u2)))&&&u1) 0)) false (beq (ax|||a9 (u0&&&u2)) 0)=false:=by
  cases es:beq (ax|||a9 (u0&&&u2)) 0<;>simp only[es]
  change Bool.not (beq (((ax|||a9 (u0&&&u2))*(y1|||g3 (u0&&&u2)))&&&u1) 0)=false;rw[fc];rfl
 rw[e2] at h;dsimp only at h
 have cd:d4 tm fm 2 Pi (ff|||(a9 (u0&&&u1) %GAllY)) (bh|||a9 (u0&&&u1)) (y2|||g3 (u0&&&u1)):=
  j.fd.or_mask fx fy (fun b hb=>b0 b (by rw[AA,AE] at hb;exact hb.1))
   fun s hr t hc hb=>by
    rw[AA,AE] at hb;have d1:TF tm fm ((a5 tm)[s]) ((a5 fm)[t]):=⟨((b7 tm _).1 (gM hr)).2,((b7 fm _).1 (gM hc)).2⟩;obtain ⟨z,m⟩:=q.own _ _ d1;have ea:=q.lab _ z
    have f3:c (f ((a5 tm)[s]) ((a5 fm)[t]))=2:=by
     have:c (f ((a5 tm)[s]) ((a5 fm)[t]))=0\/c (f ((a5 tm)[s]) ((a5 fm)[t]))=1\/c (f ((a5 tm)[s]) ((a5 fm)[t]))=2:=(by omega)
     rcases this with h0|h1|h2;{exact absurd m (dm s hr t hc hb.1 _ z h0)};{exact absurd m (cm s hr t hc hb.2 _ z h1)};{exact h2}
    exact f3▸q.s2 _ z (by omega) _ _ m
 have fa:((bh|||a9 (u0&&&u1))*(y2|||g3 (u0&&&u1)))&&&(u1&&&u2)=0:=by
  apply tE;intro b;rw[AA,AA,AD]
  cases gs:u1.testBit b;· simp
  cases gk:u2.testBit b;· simp
  cases h1:((bh|||a9 (u0&&&u1))*(y2|||g3 (u0&&&u1))).testBit b;· simp
  exfalso;rw[cd.hxs,(c9 _ _ (a3 tm) cd.hy_lt).2] at h1;simp only[AE,CP] at h1;obtain ⟨cc,f1,ey⟩:=cd.hx (b/GS) h1.1.2;obtain ⟨cs,t1,ex⟩:=cd.hy (b %GS) h1.2;obtain ⟨y,b2,g1,e6,bs⟩:=q.s3 2 _ _ (by omega) (q.fq 2 _ _ _ _ ey ex);have a2:GS*(b/GS)+b %GS=b:=nDM b GS
  have:c y=1\/c y=2:=(by omega)
  rcases this with hcy|hcy;{exact cm (b/GS) cc (b %GS) cs (by rwa[a2]) y b2 hcy bs};{exact d2 (b/GS) cc (b %GS) cs (by rwa[a2]) y b2 hcy bs}
 cases es:beq (bh|||a9 (u0&&&u1)) 0<;>simp only[es] at h
 {change Bool.not (beq (((bh|||a9 (u0&&&u1))*(y2|||g3 (u0&&&u1)))&&&(u1&&&u2)) 0)=true at h;rw[fa] at h;exact bN h};{exact bN h}
lemma ad {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {ch:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (c5:KS tm fm S 2 f ch c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {m:J XS} {s:ℕ} (f2:∀ e∈m,b9 tm fm S ch e) (fg:∀ e∈m,∀ k,e.w.sp.testBit k=true->s.testBit k=true) (cs:J (XS×ℕ)) (fa:dj s cs) :
  let bh:=fM tm fm
  ∀ c0 v e9 a0 y1 j c2 e8 r y2 covC2,
    ((m++c0++v++c2++cs.map fst).map (fun e=>e.w.tt)).Nodup ->
    (∀ e∈c0,b9 tm fm S ch e/\c e.w.tt=0) ->
    (∀ e∈v,b9 tm fm S ch e/\c e.w.tt=1) ->
    (∀ e∈c2,b9 tm fm S ch e/\c e.w.tt=2) ->
    (∀ p∈cs,b9 tm fm S ch p.1) ->
    (∀ x∈S,∃ e∈c0++v++c2++m++cs.map fst,e.w.tt=x) ->
    d4 tm fm 1 Pi e9 a0 y1 ->
    (∀ e∈v,∀ k,e.w.sp.testBit k=true->j.testBit k=true) ->
    d4 tm fm 2 Pi e8 r y2 ->
    (∀ e∈c2,∀ k,e.w.sp.testBit k=true->covC2.testBit k=true) ->
    A8 bh m s cs c0 v a0 y1 j c2 r y2 covC2=true->False:=by
 intro bh
 induction cs with
 | nil =>
  intro c0 v e9 a0 y1 j c2 e8 r y2 covC2 eb c4 cm cc _ ax ea fh e3 fj h;simp only[BN,BR] at eb
  exact P0 c5 fx fy
    ⟨eb,f2,c4,cm,cc,fun x z=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BN,BR,BJ] at he ⊢
      exact ⟨e,by tauto,rfl⟩,
     ea,e3,fg,fh,fj⟩ h
 | cons p t ih =>
  intro c0 v e9 a0 y1 j c2 e8 r y2 covC2 eb c4 cm cc ec ax ea fh e3 fj h;obtain ⟨a2,e6⟩:=fa;have d0:=ec p (by simp);have ft:=c5.lab p.1.w.tt d0.1.mem
  have dm:∀ (d1:J XS) (cov1':ℕ), (∀ e∈d1,b9 tm fm S ch e/\c e.w.tt=1) -> (∀ e∈d1,∀ b,e.w.sp.testBit b=true->cov1'.testBit b=true) -> (∀ x∈S,c x=1->∃ e∈d1++m++t.map fst,e.w.tt=x) -> ∀ x∈S,1≤c x->c x≤1->∀ rr (hr:rr<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
        y8 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->(cov1'|||p.2).testBit (GS*rr+ci)=true:=by
    intro d1 cov1' cd bs ca x z h1 fc rr hr ci hc c3;obtain ⟨e,he,rfl⟩:=ca x z (by omega);rw[AB,AF];simp only[BJ,BL] at he;rcases he with (ef|h2')|⟨q,hq,rfl⟩;{exact lI (bs e ef _ (b6 fy (cd e ef).1.1.ws hr hc c3))};{exact lR ((a2 _).2 (lI (fg e h2' _ (b6 fy (f2 e h2').1.ws hr hc c3))))};{exact lR ((a2 _).2 (lR ((p6 _ _).2 ⟨q.1,mM hq,b6 fy (ec q (by simp[hq])).1.ws hr hc c3⟩)))}
  have cb:∀ (d1 ew:J XS) (cov1' cov2':ℕ), (∀ e∈d1,b9 tm fm S ch e/\c e.w.tt=1) -> (∀ e∈ew,b9 tm fm S ch e/\c e.w.tt=2) -> (∀ e∈d1,∀ b,e.w.sp.testBit b=true->cov1'.testBit b=true) -> (∀ e∈ew,∀ b,e.w.sp.testBit b=true->cov2'.testBit b=true) -> (∀ x∈S,(c x=1\/c x=2)->∃ e∈d1++ew++m++t.map fst,e.w.tt=x) -> ∀ x∈S,1≤c x->c x≤2->∀ rr (hr:rr<(a5 tm).length),∀ ci (hc:ci<(a5 fm).length),
        y8 x ((a5 tm)[rr]'hr) ((a5 fm)[ci]'hc)->((cov1'|||p.2)|||cov2').testBit (GS*rr+ci)=true:=by
    intro d1 ew cov1' cov2' cd e7 bs cx a1 x z h1 fc rr hr ci hc c3;obtain ⟨e,he,rfl⟩:=a1 x z (by omega);rw[AB,AB,AF,AF];simp only[BJ,BL] at he;rcases he with ((ef|h2')|h3')|⟨q,hq,rfl⟩;{exact lI (lI (bs e ef _ (b6 fy (cd e ef).1.1.ws hr hc c3)))};{exact lR (cx e h2' _ (b6 fy (e7 e h2').1.1.ws hr hc c3))};{exact lI (lR ((a2 _).2 (lI (fg e h3' _ (b6 fy (f2 e h3').1.ws hr hc c3)))))};{exact lI (lR ((a2 _).2 (lR ((p6 _ _).2 ⟨q.1,mM hq,b6 fy (ec q (by simp[hq])).1.ws hr hc c3⟩))))}
  have eq:A8 bh m s (p :: t) c0 v a0 y1 j c2 r y2 covC2=true -> (g5 p.1 c0=true\/b3 a0 y1 (j|||p.2)=false\/b3 r y2 ((j|||p.2)|||covC2)=false \/ A8 bh m s t (p.1 :: c0) v a0 y1 j c2 r y2 covC2=true) /\ (g5 p.1 v=true\/b3 (a0|||p.1.xs) (y1|||p.1.y) ((j|||p.1.w.sp)|||p.2)=false \/ b3 r y2 (((j|||p.1.w.sp)|||p.2)|||covC2)=false \/ A8 bh m s t c0 (p.1 :: v) (a0|||p.1.xs) (y1|||p.1.y) (j|||p.1.w.sp) c2 r y2 covC2=true) /\ (g5 p.1 c2=true\/b3 (r|||p.1.xs) (y2|||p.1.y) (j|||((covC2|||p.1.w.sp)|||p.2))=false \/
        A8 bh m s t c0 v a0 y1 j (p.1 :: c2) (r|||p.1.xs) (y2|||p.1.y) (covC2|||p.1.w.sp)=true):=by
    intro hh
    set b0:=@rec (fun _=>O)
      (st (lor j p.2) fun e2 => @rec (fun _=>O) true (st (lor e2 covC2) fun e1 => @rec (fun _=>O) true (A8 bh m s t (p.1 :: c0) v a0 y1 j c2 r y2 covC2) (b3 r y2 e1)) (b3 a0 y1 e2)) true (g5 p.1 c0)
    set b1:=@rec (fun _=>O)
      (st (lor a0 p.1.xs) fun nx1=>st (lor y1 p.1.y) fun ny1=>st (lor j p.1.w.sp) fun nc1 => st (lor nc1 p.2) fun e2 => @rec (fun _=>O) true (st (lor e2 covC2) fun e1 => @rec (fun _=>O) true (A8 bh m s t c0 (p.1 :: v) nx1 ny1 nc1 c2 r y2 covC2) (b3 r y2 e1)) (b3 nx1 ny1 e2)) true (g5 p.1 v)
    set b2:=@rec (fun _=>O)
      (st (lor r p.1.xs) fun nx2=>st (lor y2 p.1.y) fun ny2=>st (lor covC2 p.1.w.sp) fun nc2 => st (lor j (lor nc2 p.2)) fun e1 => @rec (fun _=>O) true (A8 bh m s t c0 v a0 y1 j (p.1 :: c2) nx2 ny2 nc2) (b3 nx2 ny2 e1)) true (g5 p.1 c2)
    have f1:A8 bh m s (p :: t) c0 v a0 y1 j c2 r y2 covC2 = @rec (fun _=>O) false (@rec (fun _=>O) false b2 b1) b0:=rfl;rw[f1] at hh;cases e5:b0;{rw[e5] at hh;exact bN hh};{rw[e5] at hh;dsimp only at hh;cases e4:b1;{rw[e4] at hh;exact bN hh};{rw[e4] at hh;dsimp only at hh;refine ⟨?_,?_,?_⟩;{dsimp only[b0] at e5;cases h0:g5 p.1 c0;{simp only[h0,b8,no] at e5;cases h1:b3 a0 y1 (j|||p.2);{exact lR (lI rfl)};{simp only[h1,b8,no] at e5;cases h2:b3 r y2 ((j|||p.2)|||covC2);{exact lR (lR (lI rfl))};{simp only[h2] at e5;exact lR (lR (lR e5))}}};{exact lI rfl}};{dsimp only[b1] at e4;cases h0:g5 p.1 v;{simp only[h0,b8,no] at e4;cases h1:b3 (a0|||p.1.xs) (y1|||p.1.y) ((j|||p.1.w.sp)|||p.2);{exact lR (lI rfl)};{simp only[h1,b8,no] at e4;cases h2:b3 r y2 (((j|||p.1.w.sp)|||p.2)|||covC2);{exact lR (lR (lI rfl))};{simp only[h2] at e4;exact lR (lR (lR e4))}}};{exact lI rfl}};{dsimp only[b2] at hh;cases h0:g5 p.1 c2;{simp only[h0,b8,no] at hh;cases h1:b3 (r|||p.1.xs) (y2|||p.1.y) (j|||((covC2|||p.1.w.sp)|||p.2));{exact lR (lI rfl)};{simp only[h1] at hh;exact lR (lR hh)}};{exact lI rfl}}}}
  obtain ⟨fr,fn,ff⟩:=eq h;have e0:c p.1.w.tt=0\/c p.1.w.tt=1\/c p.1.w.tt=2:=(by omega);rcases e0 with f0|hcp1|hcp2
  · have ca:∀ x∈S,c x=1->∃ e∈v++m++t.map fst,e.w.tt=x:=fun x z es=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      · have:=(c4 e h0).2;omega
      {exact ⟨e,lI (lI h1),rfl⟩}
      · have:=(cc e h2).2;omega
      {exact ⟨e,lI (lR hf),rfl⟩};{omega};{exact ⟨e,lR ht,rfl⟩}
    have a1:∀ x∈S,(c x=1\/c x=2)->∃ e∈v++c2++m++t.map fst,e.w.tt=x:=fun x z es=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      · have:=(c4 e h0).2;omega
      {exact ⟨e,lI (lI (lI h1)),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{omega};{exact ⟨e,lR ht,rfl⟩}
    rcases fr with hh|hr1f|hr2f|hrec;{rw[t7 c5 d0.1 f0 (fun u hu=>⟨(c4 u hu).1.1,(c4 u hu).2⟩)] at hh;exact bN hh};{rw[d8 c5 (by omega) ea (dm v j cm fh ca)] at hr1f;exact bN hr1f};{rw[d8 c5 (by omega) e3 (cb v c2 j covC2 cm cc fh fj a1)] at hr2f;exact bN hr2f}
    · have d2:((m++(p.1 :: c0)++v++c2++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++(p.1 :: c0)++v++c2++t.map fst).Perm (m++c0++v++c2++(p :: t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=c0++v++c2);have q2:=Perm.append_left m (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 eb
      exact ih e6 (p.1 :: c0) v e9 a0 y1 j c2 e8 r y2 covC2 d2 (fun e he=>by rcases mC1 he with rfl|he;exact ⟨d0,f0⟩;exact c4 e he) cm cc (fun q hq=>ec q (by simp[hq]))
        (fun x z=>by
         obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI (lR h0)))),rfl⟩};{exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lI (lI rfl)))),rfl⟩}
         · exact ⟨e,lR ht,rfl⟩)
        ea fh e3 fj hrec
  · have cd:∀ e∈p.1 :: v,b9 tm fm S ch e/\c e.w.tt=1:=fun e he=>by rcases mC1 he with rfl|he;exact ⟨d0,hcp1⟩;exact cm e he
    have bs:∀ e∈p.1 :: v,∀ b,e.w.sp.testBit b=true->(j|||p.1.w.sp).testBit b=true:=fun e he b hb=>(by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fh e he b hb))
    have ca:∀ x∈S,c x=1->∃ e∈(p.1 :: v)++m++t.map fst,e.w.tt=x:=fun x z es=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      · have:=(c4 e h0).2;omega
      {exact ⟨e,lI (lI (lR h1)),rfl⟩}
      · have:=(cc e h2).2;omega
      {exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI rfl)),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have a1:∀ x∈S,(c x=1\/c x=2)->∃ e∈(p.1 :: v)++c2++m++t.map fst,e.w.tt=x:=fun x z es=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      · have:=(c4 e h0).2;omega
      {exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lI rfl))),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have ey:=ea.or_wire c5 (by omega) fy d0 hcp1;rcases fn with hh|hr1f|hr2f|hrec;{rw[t7 c5 d0.1 hcp1 (fun u hu=>⟨(cm u hu).1.1,(cm u hu).2⟩)] at hh;exact bN hh};{rw[d8 c5 (by omega) ey (dm (p.1 :: v) (j|||p.1.w.sp) cd bs ca)] at hr1f;exact bN hr1f};{rw[d8 c5 (by omega) e3 (cb (p.1 :: v) c2 (j|||p.1.w.sp) covC2 cd cc bs fj a1)] at hr2f;exact bN hr2f}
    · have d2:((m++c0++(p.1 :: v)++c2++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++c0++(p.1 :: v)++c2++t.map fst).Perm (m++c0++v++c2++(p :: t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=v++c2);have q2:=Perm.append_left (m++c0) (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 eb
      exact ih e6 c0 (p.1 :: v) (e9|||p.1.x) (a0|||p.1.xs) (y1|||p.1.y) (j|||p.1.w.sp) c2 e8 r y2 covC2 d2 c4 cd cc (fun q hq=>ec q (by simp[hq]))
        (fun x z=>by
         obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI h0))),rfl⟩};{exact ⟨e,lI (lI (lI (lR (lR h1)))),rfl⟩};{exact ⟨e,lI (lI (lR h2)),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lI (lR (lI rfl)))),rfl⟩}
         · exact ⟨e,lR ht,rfl⟩)
        ey bs e3 fj hrec
  · have e7:∀ e∈p.1 :: c2,b9 tm fm S ch e/\c e.w.tt=2:=fun e he=>by rcases mC1 he with rfl|he;exact ⟨d0,hcp2⟩;exact cc e he
    have cx:∀ e∈p.1 :: c2,∀ b,e.w.sp.testBit b=true->(covC2|||p.1.w.sp).testBit b=true:=fun e he b hb=>(by rw[AB,AF];rcases mC1 he with rfl|he;exact lR hb;exact lI (fj e he b hb))
    have a1:∀ x∈S,(c x=1\/c x=2)->∃ e∈v++(p.1 :: c2)++m++t.map fst,e.w.tt=x:=fun x z es=>by
      obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht)
      · have:=(c4 e h0).2;omega
      {exact ⟨e,lI (lI (lI h1)),rfl⟩};{exact ⟨e,lI (lI (lR (lR h2))),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lR (lI rfl))),rfl⟩};{exact ⟨e,lR ht,rfl⟩}
    have ex:=e3.or_wire c5 (by omega) fy d0 hcp2;rcases ff with hh|hr2f|hrec;{rw[t7 c5 d0.1 hcp2 (fun u hu=>⟨(cc u hu).1.1,(cc u hu).2⟩)] at hh;exact bN hh}
    · have f3:j|||((covC2|||p.1.w.sp)|||p.2)=(j|||p.2)|||(covC2|||p.1.w.sp):=by
        rw[Nat.or_comm (covC2|||p.1.w.sp) p.2,← AW]
      rw[f3,d8 c5 (by omega) ex (cb v (p.1 :: c2) j (covC2|||p.1.w.sp) cm e7 fh cx a1)] at hr2f;exact bN hr2f
    · have d2:((m++c0++v++(p.1 :: c2)++t.map fst).map (fun e=>e.w.tt)).Nodup:=by
        have hp:(m++c0++v++(p.1 :: c2)++t.map fst).Perm (m++c0++v++c2++(p :: t).map fst):=(by have q1:=pAC (l₁:=[p.1]) (l₂:=c2);have q2:=Perm.append_left (m++c0++v) (q1.append_right (t.map fst));simpa only[BM,BS,BX,CB,CA] using q2);exact (hp.map _).nodup_iff.2 eb
      exact ih e6 c0 v e9 a0 y1 j (p.1 :: c2) (e8|||p.1.x) (r|||p.1.xs) (y2|||p.1.y) (covC2|||p.1.w.sp) d2 c4 cm e7 (fun q hq=>ec q (by simp[hq]))
        (fun x z=>by
         obtain ⟨e,he,rfl⟩:=ax x z;simp only[BJ,BM,BK] at he ⊢;rcases he with (((h0|h1)|h2)|hf)|(rfl|ht);{exact ⟨e,lI (lI (lI (lI h0))),rfl⟩};{exact ⟨e,lI (lI (lI (lR h1))),rfl⟩};{exact ⟨e,lI (lI (lR (lR h2))),rfl⟩};{exact ⟨e,lI (lR hf),rfl⟩};{exact ⟨p.1,lI (lI (lR (lI rfl))),rfl⟩}
         · exact ⟨e,lR ht,rfl⟩)
        ea fh ex cx hrec
lemma P1 {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {b2:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (b1:KS tm fm S 2 f b2 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {xs:J XS} (a1:(xs.map (fun e=>e.w.tt)).Nodup) (a0:∀ e∈xs,b9 tm fm S b2 e) (ax:∀ x∈S,∃ e∈xs,e.w.tt=x) :
   let z:=fM tm fm
   w8 z xs=true->False:=by
 intro z h;unfold w8 at h;cases a2:cf xs
 · simp only[a2] at h;obtain ⟨js,q,s,j⟩:=K0 xs xs _;rw[s,b8] at h;obtain ⟨v,_,r,m,_,b0⟩:=W1 (r5 q) js _;rw[r] at h;have t:((q++([]:J XS)++([]:J XS)++([]:J XS)++v.map fst).map (fun e=>e.w.tt)).Nodup:=(by simp only[BR,m];exact ((List.perm_append_comm.trans j).map _).nodup_iff.2 a1)
   exact ad b1 fx fy (fun e he=>a0 e (j.subset (mR _ he))) (fun e he b hb=>(p6 q b).2 ⟨e,he,hb⟩) v b0 [] [] 0 0 0 0 [] 0 0 0 0 t (by simp) (by simp) (by simp) (fun p hp=>a0 p.1 (j.subset (mL _ (m▸mM hp))))
    (fun x bh=>by
     obtain ⟨e,he,rfl⟩:=ax x bh
     have:=j.mem_iff.2 he;rw[BJ] at this
     simp only[CA,BJ,m]
     exact ⟨e,this.elim lR lI,rfl⟩)
    (d4.zero tm fm 1 Pi) (by simp) (d4.zero tm fm 2 Pi) (by simp) h
 {exact ce b1 a1 (fun e he=>(a0 e he).1) a2}
lemma E7 {m t e n:ℕ} {v:J XS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {F:ℕ->ℕ->ℕ->ℕ->J ℕ->O} (z:∀ y v1 v2 r q,F y v1 v2 r q=true->∃ c' w',ret c' w'=true)
   (h:C2 m t e n v cur ws ret F=true):∃ c' w',ret c' w'=true:=by
 unfold C2 at h;cases h0:beq n e<;>simp only[h0] at h
 · cases h1:beq (add n 1) e<;>simp only[h1] at h
   · cases h2:beq (add n 2) e<;>simp only[h2] at h
     {exact z 0 1 1 cur ws h}
     · obtain ⟨kill,r,q,j⟩:=r9 h;cases kill;{dsimp only at j;exact z 0 1 1 r q j}
       · dsimp only at j;cases s:w8 m v<;>simp only[s] at j
         {exact bN j};{exact ⟨r,q,j⟩}
   · obtain ⟨kill,r,q,j⟩:=r9 h;cases kill;{dsimp only at j;rcases V9 _ (ret r q) v [] j with x|⟨v1,v2,a0⟩;{exact ⟨r,q,x⟩};{exact z _ v1 v2 r q a0}}
     · dsimp only at j;cases s:B1 m t [] v<;>simp only[s] at j
       {exact bN j};{exact ⟨r,q,j⟩}
 · cases hr:bj v []<;>simp only[hr] at h
   · obtain ⟨kill,r,q,j⟩:=r9 h;cases kill;{dsimp only at j;exact z 0 1 1 r q j}
     · dsimp only at j;cases s:A9 m 0 t v<;>simp only[s] at j
       {exact bN j};{exact ⟨r,q,j⟩}
   {exact ⟨cur,ws,h⟩}
lemma D1 {tm fm e n j z:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (m:KS tm fm S j f a0 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) (hj:j+n≤e) {xs:J XS} (a1:(xs.map (fun a=>a.w.tt)).Nodup) (v:∀ a∈xs,b9 tm fm S a0 a) (a2:∀ x∈S,∃ a∈xs,a.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {F:ℕ->ℕ->ℕ->ℕ->J ℕ->O} (hF:∀ y v1 v2 c1 w1, (y=0\/(y=1/\n+1=e/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true)) -> (∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) -> F y v1 v2 c1 w1=true->False) :
   let t:=fM tm fm
   C2 t z e n xs cur ws ret F=true->False:=by
 intro t h;unfold C2 at h;cases h0:beq n e
 · simp only[h0] at h;cases h1:beq (add n 1) e
   · simp only[h1] at h;cases h2:beq (add n 2) e;{simp only[h2] at h;exact hF 0 1 1 cur ws (lI rfl) (fun u hu=>by simp[g8] at hu) h}
     · simp only[h2] at h;have cb:n+2=e:=qE h2;have c2:j≤2:=(by omega);have b1:KS tm fm S 2 f a0 c Pi:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) c2⟩;obtain ⟨kill,c1,w1,q⟩:=r9 h;cases kill;{exact hF 0 1 1 c1 w1 (lI rfl) (fun u hu=>by simp[g8] at hu) q}
       · cases r:w8 t xs<;>simp only[r] at q
         {exact bN q};{exact P1 b1 fx fy a1 v a2 r}
   · simp only[h1] at h;have c0:n+1=e:=qE h1;have c3:j≤1:=(by omega);have s:KS tm fm S 1 f a0 c Pi:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) c3⟩;obtain ⟨kill,c1,w1,q⟩:=r9 h;cases kill
     · obtain ⟨v1,v2,c5,bs,b2⟩:=T4 s a1 (fun a ha=>(v a ha).1)
         (fun v1 v2=>F (@rec (fun _=>ℕ) 0 1 (beq v1 0)) v1 v2 c1 w1) (ret c1 w1)
       rw[c5] at q;refine hF (@rec (fun _=>ℕ) 0 1 (beq v1 0)) v1 v2 c1 w1 ?_ b2 q;cases bh:beq v1 0;{exact lI rfl};{exact lR ⟨rfl,c0,bs (qE bh)⟩}
     · cases r:B1 t z [] xs<;>simp only[r] at q
       {exact bN q}
       · have ax:u5 tm fm S ∅ true 1 f a0 c Pi:=
          ⟨s,fun _=>le_rfl,fun x hx _=>by have:=s.lab x hx;rcases Nat.eq_zero_or_pos (c x) with h0|hpos;exact lI h0;exact lR ⟨rfl,by omega⟩⟩
         exact K4 s ax fx fy (by simp) (by simp) a1 (fun a ha=>⟨v a ha,by have:=s.lab a.w.tt (v a ha).1.mem;omega⟩) (fun x hx _=>a2 x hx) r
 · simp only[h0] at h;have ca:n=e:=qE h0;have c4:j=0:=(by omega);subst c4;rw[bg m a1 (fun a ha=>(v a ha).1) [] (by simp) (by simp)] at h;dsimp only at h;obtain ⟨kill,c1,w1,q⟩:=r9 h;cases kill;{exact hF 0 1 1 c1 w1 (lI rfl) (fun u hu=>by simp[g8] at hu) q}
   · cases r:A9 t 0 z xs<;>simp only[r] at q
     {exact bN q}
     · have b0:u5 tm fm S ∅ false 0 f a0 c Pi:=
         ⟨m,fun h=>bN h,fun x hx _=>lI (Nat.le_zero.1 (m.lab x hx))⟩
       exact K3 m b0 fx fy (by simp) z xs a1 (fun a ha=>⟨v a ha,Nat.le_zero.1 (m.lab a.w.tt (v a ha).1.mem)⟩) (fun x hx _=>a2 x hx) r
def gq (n x:ℕ):Prop:=∀ i,x.testBit i=true->i %4=0/\i/4<n
lemma jn {n x:ℕ} (h:gq n x):x=pk n (fun j=>(x.testBit (4*j)).toNat):=by
 apply tE;intro i;rw[n8 (fun j _=>by cases x.testBit (4*j)<;>simp)]
 cases c:x.testBit i with
 | true => obtain ⟨e,m⟩:=h i c;rw[iL m,show 4*(i/4)=i by omega,c];simp[e]
 | false =>
  split_ifs with m
  · cases e:i %4 with
    | zero => rw[show 4*(i/4)=i by omega,c];rfl
    | succ k => cases x.testBit (4*(i/4))<;>simp only[Bool.toNat_false,Bool.toNat_true,AD];· symm;rw[Bool.eq_false_iff];intro h1;rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at h1;omega
  {rfl}
lemma dp (n:ℕ):pk n (fun _=>0)=0:=by
 induction n with|zero=>rfl|succ n ih=>simp[pk,ih]
def fl (w:WS) (j:ℕ):ℕ:=(w.c.testBit (4*j)).toNat
lemma cn (w:WS) (j:ℕ):fl w j≤1:=by unfold fl;cases w.c.testBit (4*j)<;>simp
def cnt (v:J WS) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma s9 (w:WS) (v:J WS) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma R8 {v c:J WS} (h:v.Perm c) (j:ℕ):cnt v j=cnt c j:=(h.map _).sum_eq
lemma gv {v:J WS} {a c:WS} (s:a∈v) (r:c∈v) (m:a.tt≠c.tt) (j:ℕ) :
  fl a j+fl c j≤cnt v j:=by
 classical
 have h:c≠a:=fun e=>m (by rw[e]);have q:c∈v.erase a:=(List.mem_erase_of_ne h).2 r;have e:=((List.perm_cons_erase s).trans ((List.perm_cons_erase q).cons a)).map (fun w=>fl w j) |>.sum_eq;change cnt v j=fl a j+(fl c j+_) at e;omega
lemma r3 {m u n:ℕ} (q:m<2^NCELLS) :
   beq (land (a4 (a3 m) u) (a4 (a3 m) n)) 0=true ↔ u&&&(m&&&n)=0:=by
 rw[nl,AT,b4];constructor
 · intro h;apply tE;intro i;rw[AA,AA,AD];by_cases c:m.testBit i=true;{have s:i∈a5 m:=(b7 m i).2 ⟨g9 q c,c⟩;obtain ⟨r,e,rfl⟩:=mem_iff_getElem.1 s;have hb:=congrArg (fun x=>x.testBit r) h;rw[AA,AD,d3,d3,dif_pos e,dif_pos e] at hb;cases t:u.testBit ((a5 m)[r])<;>cases v:n.testBit ((a5 m)[r])<;>simp_all}
   {cases j:m.testBit i<;>simp_all}
 {intro h;apply tE;intro r;rw[AA,AD,d3,d3];split_ifs with e;{have c:=((b7 m _).1 (gM e)).2;have hb:=congrArg (fun x=>x.testBit ((a5 m)[r])) h;rw[AA,AA,AD,c,AN] at hb;exact hb};{simp}}
lemma u9 {fm u n:ℕ} (c:fm<2^NCELLS) : beq (land (a4 (a3 fm) (fm^^^(u&&&fm))) (a4 (a3 fm) n)) 0=true ↔
  u&&&(fm&&&n)=fm&&&n:=by
 rw[r3 c];constructor;{intro h;apply tE;intro i;have hb:=congrArg (fun x=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
 {intro h;apply tE;intro i;have hb:=congrArg (fun x=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
lemma Z1 (c e:J ℕ) (tc f:ℕ) (P:J ℕ) : ∀ s,p9 tc f (a7 c e P (16^s)) =
   16^s*pk P.length (fun j=>y4 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 induction P with
 | nil => intro s;simp[p9,a7,pk]
 | cons p ps ih =>
  intro s;have h:shiftLeft (16^s) 4=16^(s+1):=(by rw[jm,CR,BE];rfl)
  change @rec (fun _=>ℕ)
   (@rec (fun _=>ℕ) (p9 tc f (a7 c e ps (shiftLeft (16^s) 4))) (add (p9 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s)) (beq (land f (a4 e p)) 0))
   (add (p9 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s))
   (beq (land tc (a4 c p)) 0)=_
  rw[h,ih (s+1)];simp only[CC,pk,List.getD_cons_zero,List.getD_cons_succ,BE];cases beq (land tc (a4 c p)) 0<;>cases beq (land f (a4 e p)) 0<;>simp[y4]<;>ring
lemma J6 (c e:J ℕ) (tc f:ℕ) (P:J ℕ) : p9 tc f (a7 c e P 1) =
  pk P.length (fun j=>y4 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 simpa using Z1 c e tc f P 0
def d6 (h:O) (j uf r q m:ℕ) (P:J K2):ℕ->ℕ->ℕ×ℕ:=
 List.rec (motive:=fun _=>ℕ->ℕ->ℕ×ℕ) Prod.mk
  (fun e _ c gc fm =>
   let ptm:=e.ptm;let pfm:=e.pfm;let w:=e.w
   @rec (fun _=>ℕ×ℕ)
    (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ)
      (let dm:=@rec (fun _=>ℕ) pfm ptm h
       @rec (fun _=>ℕ×ℕ)
        (@rec (fun _=>ℕ×ℕ) (c gc fm) (c gc (add fm w)) (beq (land q dm) 0))
        (c gc (add fm w))
        (beq (land r dm) 0))
      (c gc (add fm w))
      (Bool.not (beq (land m w) 0)))
     (c (add gc w) (add fm w))
     (beq (land uf pfm) 0))
    (c (add gc w) (add fm w))
    (beq (land j ptm) 0))
  P
lemma M3 (c uf m j h:ℕ) (P:J K2) (k:ℕ->ℕ->O) : ∀ gc fm,B9 c uf m j h P k gc fm =
   let q:=d6 false c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil => intro gc fm;rfl
 | cons e t ih =>
  intro gc fm;cases e with|mk ptm pfm w =>
  dsimp only[B9,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases s:beq (land m pfm) 0 <;>
  cases r:beq (land j pfm) 0 <;>
  simp only[h1,h2,h3,s,r,CW,CV]<;>exact ih _ _
lemma N9 (c uf m j h:ℕ) (P:J K2) (k:ℕ->ℕ->O) : ∀ gc fm,E4 c uf m j h P k gc fm =
   let q:=d6 true c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil => intro gc fm;rfl
 | cons e t ih =>
  intro gc fm;cases e with|mk ptm pfm w =>
  dsimp only[E4,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases s:beq (land m ptm) 0 <;>
  cases r:beq (land j ptm) 0 <;>
  simp only[h1,h2,h3,s,r,CW,CV]<;>exact ih _ _
lemma V8 (c e:J ℕ) (h:O) (m uf t r q:ℕ) (P:J ℕ) : ∀ s gc fm,
   let z:=d6 h m uf t r q (a7 c e P (16^s)) gc fm
   z.1=gc+16^s*pk P.length (fun j=>y4 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
   z.2=fm+16^s*pk P.length (fun j =>
    let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (fun _=>ℕ) pfm ptm h
    y4 (beq (land m ptm) 0||beq (land uf pfm) 0||!beq (land q (16^(s+j))) 0||beq (land t dm) 0||beq (land r dm) 0)):=by
 induction P with
 | nil => intro s gc fm;simp[d6,a7,pk]
 | cons p ps ih =>
  intro s gc fm;have x:shiftLeft (16^s) 4=16^(s+1):=(by rw[jm,CR,BE];rfl);set ptm:=a4 c p;set pfm:=a4 e p;set dm:=@rec (fun _=>ℕ) pfm ptm h;have h1:=ih (s+1) (gc+16^s) (fm+16^s);have h2:=ih (s+1) gc (fm+16^s);have h3:=ih (s+1) gc fm;dsimp only at h1 h2 h3
  have v : pk ps.length (fun j=>y4 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+1+j))) 0||beq (land t (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)) = pk ps.length (fun j=>y4 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+(j+1)))) 0||beq (land t (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)):=B2 fun j _=>by rw[show s+1+j=s+(j+1) by omega]
  have w:d6 h m uf t r q (a7 c e (p :: ps) (16^s)) gc fm = @rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc fm) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land r dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land t dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (Bool.not (beq (land q (16^s)) 0))) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s)) (beq (land uf pfm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s))
     (beq (land m ptm) 0):=by
   change @rec (fun _=>ℕ×ℕ) _ _ _=_;rw[x];rfl
  dsimp only;rw[w]
  cases c1:beq (land m ptm) 0<;>cases c2:beq (land uf pfm) 0 <;>
  cases c3:beq (land q (16^s)) 0<;>cases c4:beq (land t dm) 0 <;>
  cases c5:beq (land r dm) 0 <;>
   simp only[c1,c2,c3,c4,c5,ptm,pfm,dm,CV,CW,Bool.true_or,AK,y4,CC,pk,List.getD_cons_zero,List.getD_cons_succ,BA,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,v] <;>
   simp only[BE]<;>constructor<;>ring
lemma t8 (c e:J ℕ) (h:O) (m uf r q acc:ℕ) (P:J ℕ) :
  let s:=d6 h m uf r q acc (a7 c e P 1) 0 0
  s.1=pk P.length (fun j=>y4 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
  s.2=pk P.length (fun j =>
   let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (fun _=>ℕ) pfm ptm h
   y4 (beq (land m ptm) 0||beq (land uf pfm) 0||acc.testBit (4*j)||beq (land r dm) 0||beq (land q dm) 0)):=by
 obtain ⟨h1,h2⟩:=V8 c e h m uf r q acc P 0 0 0;refine ⟨by simpa using h1,?_⟩;simp only[pow_zero,BB,BD] at h2;rw[h2];refine B2 fun j _=>?_;have t:16^j=1<<<(4*j):=(by rw[CR,BD,show (16:ℕ)=2^4 by rfl,← Nat.pow_mul]);rw[t,z4,Bool.not_not]
lemma dq {n:ℕ} {f:ℕ->ℕ} (h:∀ j<n,f j≤1):gq n (pk n f):=fun i c=>by
 rw[n8 (fun j q=>by have:=h j q;omega)] at c;split_ifs at c with m;have e:=h (i/4) m
 generalize f (i/4)=d at e c
 interval_cases d
 {simp at c};{rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at c;exact ⟨c,m⟩}
lemma A0 {n:ℕ} {f:ℕ->O} {j:ℕ} (c:j<n) :
  (pk n (fun i=>y4 (f i))).testBit (4*j)=f j:=by
 rw[n8 (fun i _=>by cases f i<;>simp[y4])]
 rw[show 4*j/4=j by omega,show 4*j %4=0 by omega,iL c];cases f j<;>rfl
structure gw (tm fm : ℕ) (P : J ℕ) (w : WS) : Prop where
 ws:p7 tm fm w
 pc:gq P.length w.c
 cd:∀ j<P.length,w.c.testBit (4*j)=true->n9 tm fm (P.getD j 0) w.tt
lemma ck {tm fm:ℕ} {P:J ℕ} {w:WS} (h:gw tm fm P w):w.c=pk P.length (fl w):=jn h.pc
def Cl (P:J ℕ) (tm k:ℕ) (b:ℕ->ℕ) (S:I ℕ):Prop:=∀ j<P.length,∀ q,q+b j<k->¬ w7 Z0 (P.getD j 0) (tm&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure G7 (mz tm fm : ℕ) (P : J ℕ) (k z : ℕ) (v : J WS) (S : I ℕ) : Prop where
 rep:ek v S
 sub:∀ w∈v,w.tt&&&mz=w.tt
 wok:∀ w∈v,gw tm fm P w
 bud:∃ b:ℕ->ℕ,(∀ j<P.length,b j≤7)/\Cl P tm k b S/\z=pk P.length (fun j=>8+b j-cnt v j)
structure jd (mz tm fm g : ℕ) (P : J ℕ) : Prop where
 hmz:mz<2^NCELLS
 htm:tm=T&&&mz
 hfm:fm=mz^^^tm
 fz:tm≠0
 hT1:tm≠mz
 fx:(a5 tm).length≤13
 fy:(a5 fm).length≤GC
 hP:∀ j<P.length,P.getD j 0&&&mz=P.getD j 0/\tm&&&P.getD j 0≠0/\tm&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>8)
lemma jd.htm_lt {mz tm fm g:ℕ} {P:J ℕ} (X:jd mz tm fm g P):tm<2^NCELLS:=lLT (by rw[X.htm];exact Nat.and_le_right) X.hmz
lemma jd.hfm_lt {mz tm fm g:ℕ} {P:J ℕ} (X:jd mz tm fm g P):fm<2^NCELLS:=by have c:=X.htm_lt;rw[X.hfm];exact Nat.xor_lt_two_pow X.hmz c
lemma c8 {mz tm:ℕ} (c:tm=T&&&mz) {f:ℕ} (e:(mz^^^tm).testBit f=true):tm.testBit f=false:=by rw[c,AC,AA] at e;rw[c,AA];revert e;cases T.testBit f<;>cases mz.testBit f<;>decide
lemma de {mz tm fm g k t:ℕ} {P:J ℕ} {v:J WS} {S:I ℕ} {b:ℕ->ℕ} (X:jd mz tm fm g P) (r:ek v S) (hw:∀ w∈v,gw tm fm P w)
  (hc:Cl P tm k b S) (hm:J9 R mz tm t S) (hk:t≤k):∀ j<P.length,cnt v j≤b j:=by
 intro j s;obtain ⟨p1,p2,p3⟩:=X.hP j s
 have m:cnt v j≤(S.filter (n9 tm fm (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (4*j))).length:=by
   clear r hw
   induction v with
   | nil => rfl
   | cons w v ih => rw[s9,ih,CG,fl];cases w.c.testBit (4*j)<;>simp;omega
  rw[e,← List.length_map WS.tt,← List.toFinset_card_of_nodup (r.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x z;simp only[CZ,BL,CD] at z;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=z;rw[Finset.mem_filter];exact ⟨r.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cd j s h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const_dom X.htm X.hfm p1 p2 p3;have a0:¬ q+b j<k:=fun h=>hc j s q h hs;omega
lemma Y7 {mz tm fm g k m z:ℕ} {P:J ℕ} {v:J WS} {S:I ℕ} (X:jd mz tm fm g P) (c:G7 mz tm fm P k z v S) (r:J9 R mz tm m S) (s:m≤k) :
  beq (land z g) g=true:=by
 obtain ⟨b,hb,t,q⟩:=c.bud;have e:=de X c.rep c.wok t r s;change (z&&&g==g)=true;rw[beq_iff_eq,q,X.hg,L2 (fun j h=>by have:=hb j h;omega)];intro j h;have:=e j h;omega
lemma X9 {tm fm:ℕ} (d:O) {a c:WS} (h:p7 tm fm a) (e:p7 tm fm c) (gc:ℕ) :
   let j:=rec (land a.tc c.tc) (lor a.tc c.tc) d;let uf:=rec (lor a.f c.f) (land a.f c.f) d;let ut:=rec (land a.t c.t) (lor a.t c.t) d
   p7 tm fm ⟨op d a.tt c.tt,j,uf,ut,mul ut uf,gc,0⟩:=by
 cases d
 · have hf:fm^^^((a.tt&&&c.tt)&&&fm)=(fm^^^(a.tt&&&fm))|||(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc&&&c.tc=a4 (a3 tm) (a.tt&&&c.tt);rw[h.htc,e.htc,b4,← G6]};{change a.f|||c.f=a4 (a3 fm) (fm^^^((a.tt&&&c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,← J7]};{change a.t&&&c.t=a6 (a.tc&&&c.tc) (a3 tm);rw[h.ht,e.ht,← Y9]}
 · have hf:fm^^^((a.tt|||c.tt)&&&fm)=(fm^^^(a.tt&&&fm))&&&(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc|||c.tc=a4 (a3 tm) (a.tt|||c.tt);rw[h.htc,e.htc,b4,← J7]};{change a.f&&&c.f=a4 (a3 fm) (fm^^^((a.tt|||c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,← G6]};{change a.t|||c.t=a6 (a.tc|||c.tc) (a3 tm);rw[h.ht,e.ht,← u8]}
lemma W2 (x:ℕ) (v:J WS):∀ h,S7 x v h=h (v.filter (fun w=>!beq w.tt x)):=by
 induction v with
 | nil => intro h;rfl
 | cons w v ih => intro h;change @rec (fun _=>O) (S7 x v (fun r=>h (w :: r))) (S7 x v h) (beq w.tt x)=_;rw[ih,ih,CG];cases beq w.tt x<;>rfl
lemma am (x y:ℕ) (v:J WS):∀ h,em x y v h=h (v.filter (fun w=>!(beq w.tt x||beq w.tt y))):=by
 induction v with
 | nil => intro h;rfl
 | cons w v ih => intro h;change @rec (fun _=>O) (@rec (fun _=>O) (em x y v (fun r=>h (w :: r))) (em x y v h) (beq w.tt y)) (em x y v h) (beq w.tt x)=_;rw[ih,ih,CG];cases beq w.tt x<;>cases beq w.tt y<;>rfl
lemma ed (o:WS) (v:J WS) (onDup:O) (h:J WS->O) :
  ep o v onDup h=true->onDup=true\/∃ r,h r=true:=by
 induction v generalizing h with
 | nil => intro c;exact lR ⟨[o],c⟩
 | cons w t ih =>
  intro c
  change @rec (fun _=>O) (ep o t onDup (fun r=>h (w :: r)))
    (@rec (fun _=>O) (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=true at c
  cases h1:ble w.tt o.tt<;>simp only[h1] at c
  {rcases ih (fun r=>h (w :: r)) c with hd|⟨r,e⟩;{exact lI hd};{exact lR ⟨w :: r,e⟩}}
  · cases h2:beq o.tt w.tt<;>simp only[h2] at c
    {exact lR ⟨o :: w :: t,c⟩};{exact lI c}
lemma dz (o:WS) (v:J WS) (e:∀ w∈v,w.tt≠o.tt) :
  ∃ r:J WS,r.Perm (o :: v)/\∀ onDup h,ep o v onDup h=h r:=by
 induction v with
 | nil => exact ⟨[o],Perm.refl _,fun _ _ => rfl⟩
 | cons w t ih =>
  obtain ⟨r,m,j⟩:=ih fun w' c=>e w' (by simp[c])
  cases hb:ble w.tt o.tt with
  | true => refine ⟨o :: w :: t,Perm.refl _,fun onDup h=>?_⟩;change @rec (fun _=>O) _ (@rec (fun _=>O) (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=_;rw[hb,z5 (Ne.symm (e w (by simp)))]
  | false => refine ⟨w :: r,(Perm.cons w m).trans (Perm.swap _ _ _),fun onDup h=>?_⟩;change @rec (fun _=>O) (ep o t onDup (fun r=>h (w :: r))) _ (ble w.tt o.tt)=_;rw[hb];exact j onDup (fun r=>h (w :: r))
lemma E3 {v:J WS} (c:(v.map WS.tt).Nodup) {a:WS} (ha:a∈v) :
  (a :: v.filter (fun w=>!beq w.tt a.tt)).Perm v:=by
 induction v with
 | nil => simp at ha
 | cons w v j =>
  simp only[BM,BU,BL,not_exists,not_and] at c;rcases mC1 ha with rfl|ha
  · have:v.filter (fun w=>!beq w.tt a.tt)=v:=by
     rw[List.filter_eq_self];intro w' h;rw[z5 (c.1 w' h)];rfl
    rw[CG,this];simp
  {rw[CG,z5 (fun e=>c.1 a ha e.symm)];simp only[CW,↓reduceIte];exact (Perm.swap _ _ _).trans ((j c.2 ha).cons w)}
lemma dd {v:J WS} {x y:ℕ}:v.filter (fun w=>!(beq w.tt x||beq w.tt y)) =
  (v.filter (fun w=>!beq w.tt x)).filter (fun w=>!beq w.tt y):=by
 rw[List.filter_filter];congr 1;funext w;cases beq w.tt x<;>cases beq w.tt y<;>rfl
inductive C0 (o a c : WS) (v : J WS) : O->O->J WS->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->C0 o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->C0 o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->C0 o a c v false true r
 | tt {r}:r.Perm (o :: v)->C0 o a c v true true r
lemma C0.cnt {o a c:WS} {v r:J WS} {ka kc:O} (h:C0 o a c v ka kc r) (j:ℕ) :
  cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h => have:=R8 h j;simp only[s9] at this;simp;omega
 | tf h => have:=R8 h j;simp only[s9] at this;simp;omega
 | ft h => have:=R8 h j;simp only[s9] at this;simp;omega
 | tt h => have:=R8 h j;simp only[s9] at this;simp;omega
lemma C0.mem {o a c:WS} {v r:J WS} {ka kc:O} (h:C0 o a c v ka kc r) {w:WS} (e:w∈r):w=o\/w∈v:=by
 have:w∈o :: v:=(by cases h with|ff h=>exact h.subset (by simp[e])|tf h=>exact h.subset (by simp[e])|ft h=>exact h.subset (by simp[e])|tt h=>exact h.subset (by simp[e]))
 simpa using this
lemma C0.len {o a c:WS} {v r:J WS} {ka kc:O} (h:C0 o a c v ka kc r) :
  r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h => have:=h.length_eq;simp at this ⊢;omega
 | tf h => have:=h.length_eq;simp at this ⊢;omega
 | ft h => have:=h.length_eq;simp at this ⊢;omega
 | tt h => have:=h.length_eq;simp at this ⊢;omega
lemma C0.rep {o a c:WS} {v r:J WS} {ka kc:O} (h:C0 o a c v ka kc r) {S S':I ℕ} (hr:ek v S) (ha:a∈v) (hc:c∈v) (_hac:a.tt≠c.tt) (ho:o.tt∉S)
  (hS:∀ x,x∈S' ↔ x=o.tt\/(x∈S/\(x=a.tt->ka=true)/\(x=c.tt->kc=true))):ek r S':=by
 have q:((o :: v).map WS.tt).Nodup:=(by simp only[BM,BU];refine ⟨fun t=>ho ?_,hr.1⟩;rw[← hr.2];simpa using t)
 have s:∀ x,x∈v.map WS.tt ↔ x∈S:=fun x=>by rw[← hr.2];simp
 have t:∀ x,x∈(o :: v).map WS.tt ↔ x=o.tt\/x∈S:=fun x=>by simp only[BM,BK,s]
 have z:a.tt≠o.tt:=fun e=>ho (e▸(s a.tt).1 (mM ha));have w:c.tt≠o.tt:=fun e=>ho (e▸(s c.tt).1 (mM hc))
 cases h with
 | ff h => have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU,BK,not_or] at m;refine ⟨m.2.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[t] at j;simp only[BM,BK] at j;rw[CZ,hS];constructor;{intro h1;have n1:x≠a.tt:=fun e=>m.1.2 (e▸h1);have n2:x≠c.tt:=fun e=>m.2.1 (e▸h1);rcases j.1 (lR (lR h1)) with e|e;{exact lI e};{exact lR ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩}};{rintro (e|⟨e,f1,f2⟩);{rcases j.2 (lI e) with e'|e'|e';{exact absurd (e'.symm.trans e) z};{exact absurd (e'.symm.trans e) w};{exact e'}};{rcases j.2 (lR e) with e'|e'|e';{exact absurd (f1 e') (by simp)};{exact absurd (f2 e') (by simp)};{exact e'}}}
 | tf h =>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[t] at j;simp only[BM,BK] at j;rw[CZ,hS];constructor;{intro h1;have n2:x≠c.tt:=fun e=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,fun _=>rfl,fun e=>absurd e n2⟩}}
  · rintro (e|⟨e,_,f2⟩);{exact (j.2 (lI e)).resolve_left fun e'=>w (e'.symm.trans e)}
    · exact (j.2 (lR e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[t] at j;simp only[BM,BK] at j;rw[CZ,hS];constructor;{intro h1;have n2:x≠a.tt:=fun e=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,fun e=>absurd e n2,fun _=>rfl⟩}}
  · rintro (e|⟨e,f1,_⟩);{exact (j.2 (lI e)).resolve_left fun e'=>z (e'.symm.trans e)}
    · exact (j.2 (lR e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h => refine ⟨(h.map WS.tt).nodup_iff.2 q,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[t] at j;rw[CZ,hS,j];simp
lemma ak {o a c:WS} {v r:J WS} (ho:∀ w∈v,w.tt≠o.tt) (e:r.Perm (o :: v)) (hv:(v.map WS.tt).Nodup) (ha:a∈v) (hc:c∈v) (s:a.tt≠c.tt) : C0 o a c v false false (r.filter (fun w=>!(beq w.tt a.tt||beq w.tt c.tt))) /\ C0 o a c v true false (r.filter (fun w=>!beq w.tt c.tt)) /\
  C0 o a c v false true (r.filter (fun w=>!beq w.tt a.tt))/\C0 o a c v true true r:=by
 have h:(r.map WS.tt).Nodup:=(e.map WS.tt).nodup_iff.2 (nodup_cons.2 ⟨fun x=>by rw[BL] at x;obtain ⟨w,hw,he⟩:=x;exact ho w hw he,hv⟩);have q:a∈r:=e.symm.subset (by simp[ha]);have m:c∈r:=e.symm.subset (by simp[hc]);have t:=E3 h q;have z:=E3 h m;have j:c∈r.filter (fun w=>!beq w.tt a.tt):=mem_filter.2 ⟨m,by rw[z5 s.symm];rfl⟩;have p12:=E3 (h.sublist (filter_sublist.map _)) j;exact ⟨.ff (by rw[dd];exact ((p12.cons a).trans t).trans e),.tf (z.trans e),.ft (t.trans e),.tt e⟩
lemma R9 {mz tm fm tt:ℕ} (s:mz<2^NCELLS) (a1:tm=T&&&mz) (ax:fm=mz^^^tm) {v:J WS} (j:∀ w∈v,p7 tm fm w) (q:∀ w∈v,¬ W6 tm fm w.tt tt) :
  t4 (a4 (a3 tm) tt) (a4 (a3 fm) (fm^^^(tt&&&fm))) v=false:=by
 have c:tm<2^NCELLS:=lLT (by rw[a1];exact Nat.and_le_right) s;have e:fm<2^NCELLS:=(by rw[ax];exact Nat.xor_lt_two_pow s c)
 induction v with
 | nil => rfl
 | cons w h ih =>
  change @rec (fun _=>O) (t4 _ _ h)
   (@rec (fun _=>O) (t4 _ _ h) true (beq (land _ w.f) _))
   (beq (land _ w.tc) _)=false
  cases h1:beq (land (a4 (a3 tm) tt) w.tc) (a4 (a3 tm) tt);{exact ih (fun u m=>j u (by simp[m])) (fun u m=>q u (by simp[m]))};{cases h2:beq (land (a4 (a3 fm) (fm^^^(tt&&&fm))) w.f) (a4 (a3 fm) (fm^^^(tt&&&fm)));{exact ih (fun u m=>j u (by simp[m])) (fun u m=>q u (by simp[m]))};{exfalso;have e1:=qE h1;have e2:=qE h2;have hw:=j w (by simp);refine q w (by simp) ⟨fun t ht a0=>?_,fun f hf a2=>?_⟩;{have hi:t∈a5 tm:=(b7 tm t).2 ⟨g9 c ht,ht⟩;obtain ⟨r,hr,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (fun x=>x.testBit r) e1;rw[nl,AA,hw.fs,b4,d3,dif_pos hr,dif_pos hr,a0] at hb;simpa using hb};{have hi:f∈a5 fm:=(b7 fm f).2 ⟨g9 e hf,hf⟩;obtain ⟨ci,z,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (fun x=>x.testBit ci) e2;rw[nl,AA,hw.fu,b4,d3,dif_pos z,dif_pos z, AC,AA,hf,a2,AP,Bool.xor_false,AN] at hb;cases b0:w.tt.testBit ((a5 fm)[ci])<;>simp_all}}}
lemma R7 {mz tm fm k':ℕ} (s:tm=T&&&mz) (t:fm=mz^^^tm) {S S':I ℕ} {ax:XS} {c:WS} (hc:p7 tm fm c) (z:S3 tm fm S ax) (hb:Bi R false ax.w.tt c.tt S S') (hl:m3 R mz tm k' S') (hk:ax.w.tt∉S') :
  beq (land ax.x c.tc) ax.x=true:=by
 rw[nl,AT];apply tE;intro r;rw[AA];cases hx:ax.x.testBit r;{simp};{simp only[AN];obtain ⟨hr,ci,v,q⟩:=(z.2.2.1 r).1 hx;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM v)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 s (by rwa[← t]));have j:=hb.sub.2.2 h;rw[CL] at j;rcases j with rfl|hwS;{have h1:=m.1;change (ax.w.tt&&&c.tt).testBit ((a5 tm)[r])=true at h1;rw[AA,AE] at h1;rw[hc.fs,dif_pos hr];exact h1.2};{exact absurd m (q.2 w hwS (fun e=>hk (e▸h)))}}
lemma V1 {mz tm fm k':ℕ} (t:tm=T&&&mz) (v:fm=mz^^^tm) {S S':I ℕ} {ax:XS} {c:WS} (hc:p7 tm fm c) (x:S3 tm fm S ax) (hb:Bi R true ax.w.tt c.tt S S') (hl:m3 R mz tm k' S') (hk:ax.w.tt∉S') :
  beq (land ax.y c.f) ax.y=true:=by
 rw[nl,AT];apply tE;intro z;rw[AA];cases hy:ax.y.testBit z;{simp};{simp only[AN];obtain ⟨q,r,hr,s⟩:=(x.2.2.2 z).1 hy;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM q)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 t (by rwa[← v]));have j:=hb.sub.2.2 h;rw[CL] at j;rcases j with rfl|hwS;{have h2:=m.2;change (ax.w.tt|||c.tt).testBit ((a5 fm)[z])=false at h2;rw[AB,CT] at h2;rw[hc.fu,dif_pos q,h2.2];rfl};{exact absurd m (s.2 w hwS (fun e=>hk (e▸h)))}}
lemma cw {ls a b s:ℕ} (h:ls=0\/a=ls\/b=ls\/ls<s):dn ls a b s=true:=by
 unfold dn;simp only[bR];rcases h with rfl|rfl|rfl|hlt;{simp};{cases beq a 0<;>simp}
 {cases beq b 0<;>cases beq a b<;>simp}
 {have c:ble (Nat.succ ls) s=true:=bT (by omega);cases beq ls 0<;>cases beq a ls<;>cases beq b ls<;>simp[c]}
def g7 (a:ℕ) (h:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=fun _=>J XS->J XS->J XS×J XS) Prod.mk
  (fun e _ c p r=>@rec (fun _=>J XS×J XS) (c p (e :: r)) (c (e :: p) r) (beq e.w.tt a)) h
def g6 (a c:ℕ) (j:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=fun _=>J XS->J XS->J XS×J XS) Prod.mk
  (fun e _ h p r => @rec (fun _=>J XS×J XS) (@rec (fun _=>J XS×J XS) (h p (e :: r)) (h (e :: p) r) (beq e.w.tt c)) (h (e :: p) r) (beq e.w.tt a)) j
lemma k7 (a:ℕ) (c:J XS):∀ p r (k:J XS->J XS->O),
  v8 a c p r k=k (g7 a c p r).1 (g7 a c p r).2:=by
 induction c with
 | nil => intro p r k;rfl
 | cons e t h => intro p r k;dsimp only[v8,g7];cases beq e.w.tt a<;>exact h _ _ k
lemma x0 (a c:ℕ) (h:J XS):∀ p r (k:J XS->J XS->O),
  E8 a c h p r k=k (g6 a c h p r).1 (g6 a c h p r).2:=by
 induction h with
 | nil => intro p r k;rfl
 | cons e t j => intro p r k;dsimp only[E8,g6];cases beq e.w.tt a<;>[cases beq e.w.tt c<;>exact j _ _ k;exact j _ _ k]
lemma P6 (a:ℕ) (c:J XS):∀ p r, (∀ e∈p,e.w.tt=a)->(∀ e∈r,e.w.tt≠a) -> ((g7 a c p r).1++(g7 a c p r).2).Perm (c++p++r) /\
  (∀ e∈(g7 a c p r).1,e.w.tt=a)/\(∀ e∈(g7 a c p r).2,e.w.tt≠a):=by
 induction c with
 | nil => intro p r m j;exact ⟨Perm.refl _,m,j⟩
 | cons e t ih => intro p r m j;dsimp only[g7];cases h:beq e.w.tt a;{simp only[h];obtain ⟨h1,h2,h3⟩:=ih p (e :: r) m (fun u hu=>by rcases mC1 hu with rfl|hu;intro he;rw[he,AS] at h;exact bN h;exact j u hu);refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd};{simp only[h];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact qE h;exact m u hu) j;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma v0 (a:ℕ) (c:J XS) : ((g7 a c [] []).1++(g7 a c [] []).2).Perm c /\
  (∀ e∈(g7 a c [] []).1,e.w.tt=a)/\(∀ e∈(g7 a c [] []).2,e.w.tt≠a):=by
 simpa only[BR] using P6 a c [] [] (by simp) (by simp)
lemma P5 (a b:ℕ) (c:J XS):∀ p r, (∀ e∈p,e.w.tt=a\/e.w.tt=b)->(∀ e∈r,e.w.tt≠a/\e.w.tt≠b) -> ((g6 a b c p r).1++(g6 a b c p r).2).Perm (c++p++r) /\ (∀ e∈(g6 a b c p r).1,e.w.tt=a\/e.w.tt=b) /\
  (∀ e∈(g6 a b c p r).2,e.w.tt≠a/\e.w.tt≠b):=by
 induction c with
 | nil => intro p r q m;exact ⟨Perm.refl _,q,m⟩
 | cons e t ih =>
  intro p r q m;dsimp only[g6];cases j:beq e.w.tt a
  · cases hb:beq e.w.tt b
    · simp only[j,hb]
      obtain ⟨h1,h2,h3⟩:=ih p (e :: r) q (fun u hu=>by
       rcases mC1 hu with rfl|hu;{exact ⟨fun h=>by rw[h,AS] at j;exact bN j,fun h=>by rw[h,AS] at hb;exact bN hb⟩}
       · exact m u hu)
      refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd
    {simp only[j,hb];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact lR (qE hb);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
  {simp only[j];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact lI (qE j);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma J3 (a b:ℕ) (c:J XS) : ((g6 a b c [] []).1++(g6 a b c [] []).2).Perm c /\ (∀ e∈(g6 a b c [] []).1,e.w.tt=a\/e.w.tt=b) /\
  (∀ e∈(g6 a b c [] []).2,e.w.tt≠a/\e.w.tt≠b):=by
 simpa only[BR] using P5 a b c [] [] (by simp) (by simp)
lemma R1 (a c:ℕ) (xs:J XS) : ∀ m,((xs++m).map (fun e=>e.w.tt)).Nodup->(∀ e∈m,e.w.tt≠a/\e.w.tt≠c) -> n5 a c xs m=false ->
    ∃ x∈xs++m,∃ y∈xs++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\x4 x y=true:=by
 induction xs with
 | nil => intro m _ _ h;exact bN h
 | cons f t ih =>
  intro m s hm h;change @rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (n5 a c t (f :: m)) false (C4 f m)) (n5 a c t m) (beq f.x 0)) (n5 a c t m) (beq f.w.tt c)) (n5 a c t m) (beq f.w.tt a)=false at h;have a2:((t++m).map (fun e=>e.w.tt)).Nodup:=(by rw[CB,BM,BU] at s;exact s.2)
  have j:n5 a c t m=false ->
      ∃ x∈f :: t++m,∃ y∈f :: t++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\x4 x y=true:=fun ht=>by
    obtain ⟨x,hx,y,hy,r⟩:=ih m a2 hm ht;exact ⟨x,mC _ hx,y,mC _ hy,r⟩
  cases q:beq f.w.tt a
  · cases v:beq f.w.tt c
    · have a0:f.w.tt≠a:=fun e=>by rw[e,AS] at q;exact bN q
      have z:f.w.tt≠c:=fun e=>by rw[e,AS] at v;exact bN v
      cases b0:beq f.x 0
      · simp only[q,v,b0] at h;cases hh:C4 f m
        · simp only[hh] at h;have a1:(t++f :: m).Perm (f :: (t++m)):=pMd
          obtain ⟨x,hx,y,hy,r⟩:=ih (f :: m) ((a1.map _).nodup_iff.2 s)
           (fun u hu=>by rcases mC1 hu with rfl|hu;exact ⟨a0,z⟩;exact hm u hu) h
          exact ⟨x,a1.subset hx,y,a1.subset hy,r⟩
        {obtain ⟨e,he,ax⟩:=s0 hh;rw[CB,BM,BU] at s;have b1:f.w.tt≠e.w.tt:=fun eq=>s.1 (eq▸mM (mR _ he));exact ⟨f,by simp,e,mC _ (mR _ he),b1,a0,z,(hm e he).1,(hm e he).2,ax⟩}
      {simp only[q,v,b0] at h;exact j h}
    {simp only[q,v] at h;exact j h}
  {simp only[q] at h;exact j h}
lemma s5 {tm fm u:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:u5 tm fm S {u} false 1 f a0 c Pi) {q:J XS} (m:∀ e∈q,e.w.tt∈S/\S3 tm fm S e)
  {a b:XS} (z:a∈q) (hb:b∈q) (v:a.w.tt≠b.w.tt) (t:a.w.tt≠u) (r:b.w.tt≠u) (hh:x4 a b=true):False:=by
 have x:c a.w.tt=0:=(j.2.2 _ (m a z).1 (by simp[t])).resolve_right (fun h=>bN h.1);have s:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[r])).resolve_right (fun h=>bN h.1);exact j8 j.1 (b9.of_XOk j.1 (m a z).1 (m a z).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 v hh (x.trans s.symm)
lemma R4 {tm fm s r:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {ax:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:u5 tm fm S ({s,r}:I ℕ) false 2 f ax c Pi) {q:J XS} (m:∀ e∈q,e.w.tt∈S/\S3 tm fm S e) {a b:XS} (ha:a∈q) (hb:b∈q) (z:a.w.tt≠b.w.tt) (a1:a.w.tt≠s) (a0:a.w.tt≠r)
  (v:b.w.tt≠s) (t:b.w.tt≠r) (hh:x4 a b=true):False:=by
 have a2:c a.w.tt=0:=(j.2.2 _ (m a ha).1 (by simp[a1,a0])).resolve_right (fun h=>bN h.1);have x:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[v,t])).resolve_right (fun h=>bN h.1);exact j8 j.1 (b9.of_XOk j.1 (m a ha).1 (m a ha).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 z hh (a2.trans x.symm)
lemma x8 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀ c w,go c w=true->∃ c' w',ret c' w'=true)
   (h:x9 e j prom m cur ws ret go=true):∃ c' w',ret c' w'=true:=by
 obtain ⟨kill,t,s,h1⟩:=r9 h;cases kill;{dsimp only at h1;exact r t s h1}
 · dsimp only at h1;rw[b8] at h1;cases q:A9 e (r5 prom) j m<;>simp only[q] at h1
   {exact bN h1};{exact ⟨t,s,h1⟩}
lemma x6 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀ c w,go c w=true->∃ c' w',ret c' w'=true)
   (h:x7 e j prom m cur ws ret go=true):∃ c' w',ret c' w'=true:=by
 obtain ⟨kill,t,s,h1⟩:=r9 h;cases kill;{dsimp only at h1;exact r t s h1}
 · dsimp only at h1;cases q:B1 e j prom m<;>simp only[q] at h1
   {exact bN h1};{exact ⟨t,s,h1⟩}
lemma C6 {tm fm hi r:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {ax:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:u5 tm fm S P false hi f ax c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {prom j:J XS} (s:∀ e∈prom,p7 tm fm e.w) (t:∀ x∈P,∃ e∈prom,e.w.tt=x) (a2:(j.map (fun e=>e.w.tt)).Nodup) (m:∀ e∈j,e.w.tt∈S/\e.w.tt∉P/\S3 tm fm S e) (a0:∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (h:x9 (fM tm fm) r prom j cur ws ret go=true) :
   ∃ c1 w1,go c1 w1=true:=by
 obtain ⟨kill,c1,w1,h1⟩:=r9 h;cases kill;{exact ⟨c1,w1,h1⟩}
 · exfalso;rw[b8] at h1;cases z:A9 (fM tm fm) (r5 prom) r j<;>simp only[z] at h1
   {exact bN h1};{exact K3 q.1 q fx fy (fun x a1 rr hr ci hc v=>by obtain ⟨w,hw,rfl⟩:=t x a1;exact (p6 prom _).2 ⟨w,hw,b6 fy (s w hw) hr hc v⟩) r j a2 (fun e he=>⟨b9.of_XOk q.1 (m e he).1 (m e he).2.2, (q.2.2 _ (m e he).1 (m e he).2.1).resolve_right (fun h0=>bN h0.1)⟩) a0 z}
lemma C5 {tm fm hi t:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {a1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:u5 tm fm S P true hi f a1 c Pi) (fx:(a5 tm).length≤13) (fy:(a5 fm).length≤GC) {prom j:J XS} (r:∀ e∈prom,p7 tm fm e.w) (s:∀ x∈P,∃ e∈prom,e.w.tt=x) (a0:(j.map (fun e=>e.w.tt)).Nodup) (m:∀ e∈j,e.w.tt∈S/\e.w.tt∉P/\S3 tm fm S e) (z:∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (h:x7 (fM tm fm) t prom j cur ws ret go=true) :
   ∃ c1 w1,go c1 w1=true:=by
 obtain ⟨kill,c1,w1,h1⟩:=r9 h;cases kill;{exact ⟨c1,w1,h1⟩}
 · exfalso;cases v:B1 (fM tm fm) t prom j<;>simp only[v] at h1
   {exact bN h1};{exact K4 q.1 q fx fy r s a0 (fun e he=>⟨b9.of_XOk q.1 (m e he).1 (m e he).2.2, (q.2.2 _ (m e he).1 (m e he).2.1).imp id And.right⟩) z v}
lemma X2 (tt j uf:ℕ) (a c:WS) (e:O) (gc:ℕ) (v:J WS) (onDup:O) (h:J WS->O) :
  L1 tt j uf a c e gc v onDup h=true->onDup=true\/∃ r,h r=true:=by
 unfold L1;simp only[b8];exact ed _ v onDup h
lemma ab {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,g4 (f z v)) (s t g e n z x y a c':ℕ) (xs:J XS) (mk:O->(J WS->O)->O) (a0:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   g4 (fun cur ws k=>R3 f s t g e n z x y a c' xs mk k cur ws):=fun cur ws k h=>by
 unfold R3 at h;have j:∀ q m,mk (k q m) (fun v'=>f (Nat.sub (Nat.sub z x) y) v' q m k)=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases a0 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;exact hf _ r q m k hr);cases h1:ble (Nat.succ n) e<;>simp only[h1,b8] at h
 {exact ⟨cur,ws,h⟩}
 · cases h2:beq (land (Nat.sub (Nat.sub z x) y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq (Nat.succ n) e<;>simp only[h3] at h
     · cases h4:beq (add n 2) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[x0] at h;exact x6 j h}
     · cases h5:n5 a c' xs []<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[x0] at h;exact x8 j h}
lemma M0 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,g4 (f z v)) (s t g e n v1 v2 z y a c':ℕ) (oa:O) (xs:J XS) (mk:O->(J WS->O)->O) (x:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   g4 (fun cur ws k=>M8 f s t g e n v1 v2 z y a c' oa xs mk k cur ws):=fun cur ws k h=>by
 unfold M8 at h;have j:∀ q m,mk (k q m) (fun r=>S7 a r (fun v'=>f (Nat.sub z y) v' q m k))=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases x _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[W2] at hr;exact hf _ _ q m k hr);cases oa;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[k7] at h;exact x6 j h}
     · cases h5:g8 v1 v2 c'<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[k7] at h;exact x8 j h}
lemma E2 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,g4 (f z v)) (s t g e n v1 v2 z x a c':ℕ) (oc:O) (xs:J XS) (mk:O->(J WS->O)->O) (a0:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   g4 (fun cur ws k=>M9 f s t g e n v1 v2 z x a c' oc xs mk k cur ws):=fun cur ws k h=>by
 unfold M9 at h;have j:∀ q m,mk (k q m) (fun r=>S7 c' r (fun v'=>f (Nat.sub z x) v' q m k))=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases a0 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[W2] at hr;exact hf _ _ q m k hr);cases oc;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z x) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[k7] at h;exact x6 j h}
     · cases h5:g8 v1 v2 a<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[k7] at h;exact x8 j h}
lemma bw {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,g4 (f z v)) (m q g e n v1 v2 z x y a c':ℕ) (oa oc:O) (xs:J XS) (mk:O->(J WS->O)->O) (s:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
  g4 (S9 f m q g e n v1 v2 z x y a c' oa oc xs mk):=fun cur ws k h=>by
 have j:g4 (fun w t k'=>m8 f m q g e n v1 v2 z x y a c' oa oc xs mk k' w t):=fun w t k' hh=>by
  unfold m8 at hh;cases a0:ble n e<;>simp only[a0] at hh
  {exact ⟨w,t,hh⟩};{obtain ⟨c2,w2,h2⟩:=E2 hf m q g e n v1 v2 z x a c' oc xs mk s w t _ hh;obtain ⟨c3,w3,h3⟩:=M0 hf m q g e n v1 v2 z y a c' oa xs mk s c2 w2 _ h2;exact ab hf m q g e n z x y a c' xs mk s c3 w3 k' h3}
 unfold S9 M7 at h;cases oa;{exact j cur ws k h};{cases oc;{exact j cur ws k h};{rcases s _ _ h with hk|⟨r,hr⟩;{exact j cur ws k hk};{rw[am] at hr;obtain ⟨w,t,h1⟩:=hf z _ cur ws _ hr;exact j w t k h1}}}
lemma H9 {r s:ℕ} {P:J K2} {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,g4 (f z v)) (g e n v1 v2 z:ℕ) (v:J WS) (xs:J XS) (a c:WS) (oa oc j:O) (tt:ℕ) :
   g4 (N8 r s P f g e n v1 v2 z v xs a c oa oc j tt):=fun cur ws k h=>by
 unfold N8 at h;simp only[b8] at h;set uf:=@rec (fun _=>ℕ) (lor a.f c.f) (land a.f c.f) j;set m:=@rec (fun _=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) j
 set w:=@rec (fun _=>ℕ×ℕ)
   (dk (land a.f c.f) fun t=>d6 false m uf (xor c.f t) (xor a.f t) (lor a.c c.c) P 0 0)
   (dk (land a.tc c.tc) fun q=>d6 true m uf (xor c.tc q) (xor a.tc q) (lor a.c c.c) P 0 0)
   j
 have x:∀ (cont:ℕ->ℕ->O), @rec (fun _=>O) (B9 m uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P cont 0 0) (E4 m uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P cont 0 0) j =
     cont w.1 w.2:=fun cont=>by
   cases j<;>simp only[w,z7,M3,N9]
 cases h1:beq tt a.tt<;>simp only[h1] at h
 · cases h2:beq tt c.tt<;>simp only[h2] at h
   · cases h3:beq uf 0<;>simp only[h3] at h
     · cases h4:beq m 0<;>simp only[h4] at h
       · cases h5:t4 m uf v<;>simp only[h5] at h
         · rw[x] at h;set z1:=Nat.sub (Nat.sub (add z (add a.c c.c)) w.2) w.1;cases h6:beq (land z1 g) g<;>simp only[h6] at h
           {exact ⟨cur,ws,h⟩};{exact bw hf r s g e n v1 v2 z1 a.c c.c a.tt c.tt oa oc xs _ (X2 _ _ _ a c j _ v) cur ws k h}
         {exact ⟨cur,ws,h⟩}
       {exact ⟨cur,ws,h⟩}
     {exact ⟨cur,ws,h⟩}
   {exact ⟨cur,ws,h⟩}
 {exact ⟨cur,ws,h⟩}
lemma U8 {m q:ℕ} {P:J K2} {ls:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,g4 (f s z v)) (g e n w t z:ℕ) (v:J WS) (r:J XS) (a c:WS) (oa x j:O) (tt:ℕ) :
  g4 (Y4 m q P ls f g e n w t z v r a c oa x j tt):=fun cur ws k h=>by
 unfold Y4 at h;simp only[b8] at h;cases hp:dn ls a.tt c.tt tt<;>simp only[hp] at h
 {exact ⟨cur,ws,h⟩};{exact H9 (hf tt) g e n w t z v r a c oa x j tt cur ws k h}
lemma U7 {m q:ℕ} {P:J K2} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,g4 (f s z v)) (g e n w t z:ℕ) (v:J WS) (r:J XS) (a c:WS) (oa x j:O) (tt:ℕ) :
  g4 (Y3 m q P f g e n w t z v r a c oa x j tt):=fun cur ws k h=>by
 unfold Y3 at h;simp only[b8] at h;exact H9 (hf tt) g e n w t z v r a c oa x j tt cur ws k h
lemma U5 {h:C1} (v:∀ a c x w d tt,g4 (h a c x w d tt)) (ax cx:XS):g4 (P9 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have j:g4 (fun m e r=>B5 h a c ya yc r m e):=fun m e r h1=>by
   unfold B5 at h1;cases t:beq (land ya c.f) ya<;>simp only[t] at h1
   {exact ⟨m,e,h1⟩}
   · cases s:beq (land yc a.f) yc<;>simp only[s] at h1
     {exact ⟨m,e,h1⟩};{exact v a c true true true _ m e r h1}
 unfold P9 w6 at q;cases t:beq (land xa c.tc) xa<;>simp only[t] at q
 {exact j cur ws k q}
 · cases s:beq (land xc a.tc) xc<;>simp only[s] at q
   {exact j cur ws k q};{obtain ⟨m,e,h1⟩:=v a c true true false _ cur ws _ q;exact j m e k h1}
lemma U4 {h:C1} (s:∀ a c x w d tt,g4 (h a c x w d tt)) (ax cx:XS):g4 (P8 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have m:g4 (fun j e r=>B4 h a c ya yc r j e):=fun j e r h1=>by
   unfold B4 at h1;cases v:beq (land ya c.f) ya<;>simp only[v] at h1
   · cases t:beq (land yc a.f) yc<;>simp only[t] at h1
     {exact ⟨j,e,h1⟩};{exact s a c false true true _ j e r h1}
   {exact s a c true _ true _ j e r h1}
 unfold P8 w5 at q;cases v:beq (land xa c.tc) xa<;>simp only[v] at q
 · cases t:beq (land xc a.tc) xc<;>simp only[t] at q
   {exact m cur ws k q};{obtain ⟨j,e,h1⟩:=s a c false true false _ cur ws _ q;exact m j e k h1}
 {obtain ⟨j,e,h1⟩:=s a c true _ false _ cur ws _ q;exact m j e k h1}
lemma U3 {h:C1} (j:∀ a c r q d tt,g4 (h a c r q d tt)) (ax cx:XS):g4 (P7 h ax cx):=by rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e;unfold P7 at e;obtain ⟨s,m,h1⟩:=j a c _ _ false _ cur ws _ e;exact j a c _ _ true _ s m k h1
lemma N7 {lb H:ℕ} {h:y9} (w:∀ nl a c z x d tt,g4 (h nl a c z x d tt)) (ax cx:XS):g4 (E0 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have j:g4 (fun q m s=>D9 lb H h a c ya yc s q m):=fun q m s h1=>by
   unfold D9 at h1;simp only[b8] at h1;cases b0:ble lb (s8 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,m,h1⟩}
   · cases bh:hb H (s8 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,m,h1⟩}
     · unfold B5 at h1;cases v:beq (land ya c.f) ya<;>simp only[v] at h1
       {exact ⟨q,m,h1⟩}
       · cases t:beq (land yc a.f) yc<;>simp only[t] at h1
         {exact ⟨q,m,h1⟩};{exact w _ a c true true true _ q m s h1}
 unfold E0 L6 at e;simp only[b8] at e;cases b0:ble lb (s8 a.r c.r false)<;>simp only[b0] at e
 {exact j cur ws k e}
 · cases bh:hb H (s8 a.r c.r false)<;>simp only[bh] at e
   {exact j cur ws k e}
   · unfold w6 at e;cases v:beq (land xa c.tc) xa<;>simp only[v] at e
     {exact j cur ws k e}
     · cases t:beq (land xc a.tc) xc<;>simp only[t] at e
       {exact j cur ws k e};{obtain ⟨q,m,h1⟩:=w _ a c true true false _ cur ws _ e;exact j q m k h1}
lemma N6 {lb H:ℕ} {h:y9} (t:∀ nl a c z x d tt,g4 (h nl a c z x d tt)) (ax cx:XS):g4 (D8 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have m:g4 (fun q j s=>D7 lb H h a c ya yc s q j):=fun q j s h1=>by
   unfold D7 at h1;simp only[b8] at h1;cases b0:ble lb (s8 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,j,h1⟩}
   · cases bh:hb H (s8 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,j,h1⟩}
     · unfold B4 at h1;cases w:beq (land ya c.f) ya<;>simp only[w] at h1
       · cases v:beq (land yc a.f) yc<;>simp only[v] at h1
         {exact ⟨q,j,h1⟩};{exact t _ a c false true true _ q j s h1}
       {exact t _ a c true _ true _ q j s h1}
 unfold D8 L5 at e;simp only[b8] at e;cases b0:ble lb (s8 a.r c.r false)<;>simp only[b0] at e
 {exact m cur ws k e}
 · cases bh:hb H (s8 a.r c.r false)<;>simp only[bh] at e
   {exact m cur ws k e}
   · unfold w5 at e;cases w:beq (land xa c.tc) xa<;>simp only[w] at e
     · cases v:beq (land xc a.tc) xc<;>simp only[v] at e
       {exact m cur ws k e};{obtain ⟨q,j,h1⟩:=t _ a c false true false _ cur ws _ e;exact m q j k h1}
     {obtain ⟨q,j,h1⟩:=t _ a c true _ false _ cur ws _ e;exact m q j k h1}
lemma N5 {lb H:ℕ} {h:y9} (t:∀ nl a c w v d tt,g4 (h nl a c w v d tt)) (ax cx:XS):g4 (D6 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k j
 have m:g4 (fun q e s=>D5 lb H h a c ya yc s q e):=fun q e s h1=>by
   unfold D5 at h1;simp only[b8] at h1;cases b0:ble lb (s8 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,e,h1⟩}
   · cases bh:hb H (s8 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,e,h1⟩};{exact t _ a c _ _ true _ q e s h1}
 unfold D6 L4 at j;simp only[b8] at j;cases b0:ble lb (s8 a.r c.r false)<;>simp only[b0] at j
 {exact m cur ws k j}
 · cases bh:hb H (s8 a.r c.r false)<;>simp only[bh] at j
   {exact m cur ws k j};{obtain ⟨q,e,h1⟩:=t _ a c _ _ false _ cur ws _ j;exact m q e k h1}
def jg (e:J XS):J XS:=List.rec (motive:=fun _=>J XS) [] (fun a _ c=>@rec (fun _=>J XS) c (a :: c) (beq a.w.r 0)) e
lemma N2 (c:J XS):∀ (k:J XS->J XS->O),
  H3 c k=k (jg c) (ja c):=by
 induction c with
 | nil => intro k;rfl
 | cons a t e => intro k;change @rec (fun _=>O) (H3 t fun r s=>k r (a :: s)) (H3 t fun r s=>k (a :: r) s) (beq a.w.r 0)=_;have h1:jg (a :: t)=@rec (fun _=>J XS) (jg t) (a :: jg t) (beq a.w.r 0):=rfl;have h2:ja (a :: t)=@rec (fun _=>J XS) (a :: ja t) (ja t) (beq a.w.r 0):=rfl;rw[h1,h2];cases beq a.w.r 0<;>exact e _
lemma H8 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (j:∀ a c,g4 (h a c)) (m:J XS) :
  g4 (fun cur ws k=>F0 h m k cur ws):=fun cur ws k e=>by
 unfold F0 at e;dsimp only at e;rw[N2] at e;obtain ⟨s,q,h1⟩:=F1 (fun a _ c _=>j a c) cur ws _ e;exact z8 (fun a _=>fun c w r h2=>z8 (fun b _=>j a b) c w r h2) s q k h1
lemma H7 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (m:∀ a c,g4 (h a c)) (e:J XS) : g4 (fun cur ws k=>Q7 h e k cur ws):=fun cur ws k j =>
 F1 (fun a _ c _=>m a c) cur ws k j
lemma L8 {h:C1} (q:∀ a c s r d tt,g4 (h a c s r d tt)) (e n:ℕ) (m:J XS) :
   g4 (fun cur ws k=>D3 h e n m k cur ws):=fun cur ws k j=>by
 unfold D3 at j;cases h1:ble n e<;>simp only[h1] at j
 {exact H8 (U5 q) m cur ws k j}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at j
   {exact H8 (U4 q) m cur ws k j};{exact H8 (U3 q) m cur ws k j}
lemma L7 {j m:ℕ} {P:J K2} {ls0:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,g4 (f s z v)) (g e n t r z:ℕ) (v:J WS) (h:J XS) :
  g4 (fun cur ws k=>A2 j m P ls0 f g e n t r z v h k cur ws):=fun cur ws k q=>by
 unfold A2 at q;cases a0:beq ls0 0<;>simp only[a0] at q
 {exact L8 (fun a c x w d tt=>U8 hf g e n t r z v h a c x w d tt) e n h cur ws k q};{exact L8 (fun a c x w d tt=>U7 hf g e n t r z v h a c x w d tt) e n h cur ws k q}
lemma x2 {h j:ℕ} {P:J K2} {lb H:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ nl z v,g4 (f nl z v)) (g e n s r z:ℕ) (v:J WS) (m:J XS) :
   g4 (fun cur ws k=>x3 h j P lb H f g e n s r z v m k cur ws):=fun cur ws k q=>by
 have x:∀ nl a c w t d tt,g4 (N8 h j P (f nl) g e n s r z v m a c w t d tt):=fun nl a c w t d tt=>H9 (hf nl) g e n s r z v m a c w t d tt;unfold x3 at q;cases h1:ble n e<;>simp only[h1] at q
 {exact H7 (N7 x) m cur ws k q}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at q
   {exact H7 (N6 x) m cur ws k q};{exact H7 (N5 x) m cur ws k q}
lemma J0 (q j m:ℕ) (P:J K2) (g:ℕ) (c:ℕ) :
  ∀ k ls0 z v,g4 (J5 q j m P g c k ls0 z v):=by
 induction c with
 | zero => intro _ _ _ _;exact g4.false
 | succ c ih =>
  intro k ls0 z v cur ws ret h;have r:J5 q j m P g (c+1) k ls0 z v cur ws ret = st (G2 v) fun n=>@rec (fun _=>O) (p4 q v cur ws ret fun s => C2 j m (Nat.succ k) n s cur ws ret fun y x w c1 t => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => A2 j m P ls0 (J5 q j m P g c k1) g e n x w z v s ret c1 t) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (G2 v) 1<;>simp only[hb] at h
  {exact D0 (fun s a0=>E7 (fun y x w c1 t hF => L7 (ih _) g _ _ x w z v s c1 t ret hF) a0) h};{exact bN h}
lemma B6 (m c j:ℕ) (P:J K2) (g K:ℕ) (q:ℕ) :
  ∀ k lb z v,g4 (L9 m c j P g K q k lb z v):=by
 induction q with
 | zero => intro _ _ _ _;exact g4.false
 | succ q ih =>
  intro k lb z v cur ws ret h;have r:L9 m c j P g K (q+1) k lb z v cur ws ret = st (G2 v) fun n=>@rec (fun _=>O) (p4 m v cur ws ret fun s => C2 c j (Nat.succ k) n s cur ws ret fun y w t c1 x => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => x3 c j P lb FF (L9 m c j P g K q k1) g e n w t z v s (A2 c j P 0 (J5 m c j P g K k1) g e n w t z v s ret) c1 x) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (G2 v) 1<;>simp only[hb] at h
  · exact D0 (fun s a0=>E7 (fun y w t c1 x hF=>by
    obtain ⟨c2,w2,h2⟩:=x2 (ih _) g _ _ w t z v s c1 x _ hF
    exact L7 (J0 m c j P g K _) g _ _ w t z v s c2 w2 ret h2) a0) h
  {exact bN h}
lemma U0 (c e j:ℕ) (P:J K2) (g K H2 ph2 k lb z:ℕ) (v:J WS) :
   g4 (P4 c e j P g K H2 ph2 k lb z v):=fun cur ws ret h=>by
 unfold P4 at h;simp only[b8] at h;cases hb:ble (G2 v) 1<;>simp only[hb] at h
 · exact D0 (fun r m=>E7 (fun y w t c1 w1 hF=>by
    obtain ⟨x,s,h2⟩:=x2 (B6 c e j P g K K _) g _ _ w t z v r c1 w1 _ hF;cases q:beq ph2 1<;>simp only[q] at h2
    {exact ⟨x,s,h2⟩}
    · exact L7 (J0 c e j P g K _) g _ _ w t z v r x s ret h2) m) h
 {exact bN h}
lemma cv (c e j:ℕ) (P:J K2) (g K H1 H2 ph2 z:ℕ) (v:J WS) :
  g4 (T9 c e j P g K H1 H2 ph2 z v):=fun cur ws ret h=>by
 unfold T9 at h;simp only[b8] at h;cases hb:ble (G2 v) 1<;>simp only[hb] at h
 {exact D0 (fun q m=>E7 (fun y t s x r w => x2 (U0 c e j P g K H2 ph2 _) g _ _ t s z v q x r ret w) m) h};{exact bN h}
lemma W5 {c:J XS} {a:XS} (ha:a∈c) (h:a.w.r=0):a∈jg c:=by
 induction c with
 | nil => simp at ha
 | cons x c e => change a∈@rec (fun _=>J XS) (jg c) (x :: jg c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[h];simp};{cases beq x.w.r 0;exact e ha;exact mC _ (e ha)}
lemma W4 {c:J XS} {a:XS} (ha:a∈c) (h:a.w.r≠0):a∈ja c:=by
 induction c with
 | nil => simp at ha
 | cons x c e => change a∈@rec (fun _=>J XS) (x :: ja c) (ja c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[z5 h];simp};{cases beq x.w.r 0;exact mC _ (e ha);exact e ha}
lemma bt {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (q:∀ a c,g4 (h a c)) {z:J XS} {k:ℕ->J ℕ->O} {cur:ℕ} {ws:J ℕ} (t:F0 h z k cur ws=true) {a c:XS} (ha:a∈z) (hc:c∈z) (a0:a≠c) (hr:a.w.r=0\/c.w.r=0) :
  (∃ v s k1,h a c v s k1=true)\/(∃ v s k1,h c a v s k1=true):=by
 unfold F0 at t;rw[N2] at t;by_cases j:a.w.r=0;{by_cases e:c.w.r=0;{exact X6 (fun x _ y _=>q x y) t a (W5 ha j) c (W5 hc e) a0};{obtain ⟨v,s,h1⟩:=F1 (fun x _ y _=>q x y) cur ws _ t;obtain ⟨c2,w2,k2,h2⟩:=D2 (fun x _=>fun c' w' k' m=>z8 (fun y _=>q x y) c' w' k' m) h1 a (W5 ha j);exact lI (D2 (fun y _=>q a y) h2 c (W4 hc e))}};{have e:=hr.resolve_left j;obtain ⟨v,s,h1⟩:=F1 (fun x _ y _=>q x y) cur ws _ t;obtain ⟨c2,w2,k2,h2⟩:=D2 (fun x _=>fun c' w' k' m=>z8 (fun y _=>q x y) c' w' k' m) h1 c (W5 hc e);exact lR (D2 (fun y _=>q c y) h2 a (W4 ha j))}
lemma L3 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hh:∀ a c,g4 (h a c)) {e:J XS} {k:ℕ->J ℕ->O} {cur:ℕ} {ws:J ℕ} (z:Q7 h e k cur ws=true) {a c:XS} (ha:a∈e) (hc:c∈e) (t:a≠c) (s:a.w.r≠0) (q:c.w.r≠0) : (∃ v j m,h a c v j m=true)\/(∃ v j m,h c a v j m=true):=X6 (fun x _ y _=>hh x y) z a (W4 ha s) c (W4 hc q) t
def jx (R:ℕ->ℕ) (v:J WS):Prop:=∀ w∈v,w.r=0\/w.r=R w.tt
lemma m3.rel {R':ℕ->ℕ} {m tg k:ℕ} {S:I ℕ} (h:m3 R m tg k S) (e:∀ d a b,Al R d a b->Al R' d a b):m3 R' m tg k S:=by
 induction h with|stop=>exact .stop|bi hab c _ ih=>exact .bi hab (e _ _ _ c) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j) (m:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S j:=by obtain ⟨e,U,r,q,c⟩:=h;exact ⟨e,U,r,q,m _ _ _ c⟩
lemma A5 {ra rb:ℕ} {d:O} (m:1≤ra) (j:ra≤MAXR)
  (h:1≤rb) (e:rb≤MAXR) (c:ra≠rb):k5 ra rb d∈n7:=by
 have aux:∀ {a b:ℕ} {d':O},1≤a->a<b->b≤MAXR->k5 a b d'∈n7:=(by intro a b d' r q hb;unfold n7;rw[CF];refine ⟨a-1,List.mem_range.2 (by omega),?_⟩;rw[CF];refine ⟨b-1,List.mem_range.2 (by omega),?_⟩;rw[iL (by omega:a-1<b-1),show a-1+1=a by omega,show b-1+1=b by omega];cases d'<;>simp)
 rcases Nat.lt_or_gt_of_ne c with hlt|hgt;{exact aux m hlt e};{rw[G3];exact aux h hgt j}
set_option maxRecDepth 32000 in
lemma gz:∀ k∈n7,hb FF k=true:=by decide +kernel
lemma Y6 {R:ℕ->ℕ} {m tg j:ℕ} {d:O} {a b:ℕ} {S r:I ℕ} (c:Bi Z0 d a b S r) (h:∀ q<j+1,¬ w7 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) :
  ∀ q<j,¬ w7 Z0 m tg q (C m ({x|R x≠0} ∪ (r:Set ℕ))):=by
 intro q s e;refine h (q+1) (by omega) (.bi (d:=d) (a:=a) (b:=b) (lI (lR c.sub.1)) (lI (lR c.sub.2.1)) (V3 _ _ _) (e.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{have hx':=c.sub.2.2 hx;simp only[CL] at hx';rcases hx' with rfl|hx';exacts [lI rfl,lR (lI (lR hx'))]};{exact lR (lR hx)}
section SoundSearch
variable {mz tm fm g:ℕ} {P:J ℕ} (Xctx:jd mz tm fm g P)
include Xctx
lemma V2 {k k' z:ℕ} {v r:J WS} {S S':I ℕ} {d':O} {a c:WS} {ka kc:O} (hs:G7 mz tm fm P (k+1) z v S) (hm:J9 R mz tm (k'+1) S) (hk:k'≤k) (hb:Bi R d' a.tt c.tt S S') (hl:m3 R mz tm k' S') (ha:a∈v) (hc:c∈v) (ew:ka=decide (a.tt∈S')) (es:kc=decide (c.tt∈S')) :
    let s:=rec (land a.tc c.tc) (lor a.tc c.tc) d';let uf:=rec (lor a.f c.f) (land a.f c.f) d';let ut:=rec (land a.t c.t) (lor a.t c.t) d'
    let pr:=@rec (fun _=>ℕ×ℕ)
      (dk (land a.f c.f) fun e3=>d6 false s uf (xor c.f e3) (xor a.f e3) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
      (dk (land a.tc c.tc) fun e0=>d6 true s uf (xor c.tc e0) (xor a.tc e0) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
    let o:WS:=⟨op d' a.tt c.tt,s,uf,ut,mul ut uf,pr.1,0⟩
    C0 o a c v ka kc r ->
    G7 mz tm fm P k (z+(a.c+c.c)-pr.2-pr.1-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' /\
    beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  intro s uf ut pr o d1;obtain ⟨b,f0,cs,hz⟩:=hs.bud;have fc:=de Xctx hs.rep hs.wok cs hm (by omega);have f3:a.tt≠c.tt:=hb.1;have ff:=hb.fresh hl hm.2;have fn:o.tt∉S:=fun h=>ff (v7 _ _ (by simpa[o] using h));have wa:=hs.wok a ha;have wc:=hs.wok c hc;have ca:p7 tm fm o:=X9 d' wa.ws wc.ws pr.1;have c3:pr.1=pk P.length (fun j=>y4 (beq (land s (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)):=(by cases d';{simpa only[pr,z7] using (t8 (a3 tm) (a3 fm) false s uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).1};{simpa only[pr,z7] using (t8 (a3 tm) (a3 fm) true s uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).1});set fgc:ℕ->ℕ:=fun j=>y4 (beq (land s (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0);set d1v:=@rec (fun _=>ℕ) (xor c.f (land a.f c.f)) (xor c.tc (land a.tc c.tc)) d';set d2v:=@rec (fun _=>ℕ) (xor a.f (land a.f c.f)) (xor a.tc (land a.tc c.tc)) d'
  set ffm:ℕ->ℕ:=fun j =>
    let p:=P.getD j 0;let ptm:=a4 (a3 tm) p;let pfm:=a4 (a3 fm) p;let dm:=@rec (fun _=>ℕ) pfm ptm d'
    y4 (beq (land s ptm) 0||beq (land uf pfm) 0||(lor a.c c.c).testBit (4*j)||beq (land d1v dm) 0||beq (land d2v dm) 0)
  have ef:pr.2=pk P.length ffm:=(by cases d';{simpa only[pr,z7,ffm,d1v,d2v] using (t8 (a3 tm) (a3 fm) false s uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).2};{simpa only[pr,z7,ffm,d1v,d2v] using (t8 (a3 tm) (a3 fm) true s uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).2})
  have c0:∀ j,fgc j≤1:=fun j=>by dsimp only[fgc];cases beq _ 0<;>cases beq _ 0<;>simp[y4]
  have ax:∀ j,ffm j≤1:=fun j=>by dsimp only[ffm];cases (_||_||_||_||_)<;>simp[y4]
  have a0:∀ j<P.length,(beq (land s (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)=true ->
      n9 tm fm (P.getD j 0) o.tt:=by
    intro j _ h;rw[AF] at h;rcases h with h1|h2;{rw[show s=a4 (a3 tm) o.tt from ca.htc,r3 Xctx.htm_lt] at h1;exact lI h1};{rw[show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from ca.hf,u9 Xctx.hfm_lt] at h2;exact lR h2}
  have wo:gw tm fm P o:=(by refine ⟨ca,by rw[show o.c=pr.1 from rfl,c3];exact dq (fun j _=>c0 j),fun j m h=>?_⟩;rw[show o.c=pr.1 from rfl,c3,A0 m] at h;exact a0 j m h);have e5:∀ j<P.length,fl o j=fgc j:=fun j m=>(by unfold fl;rw[show o.c=pr.1 from rfl,c3,A0 m];unfold fgc;cases (_||_)<;>rfl)
  have cb:ek r S':=by
    refine d1.rep hs.rep ha hc f3 fn fun x=>?_;obtain ⟨_,U,e1,e2,_⟩:=hb;rw[e2,CL];constructor;{rintro (h|h);{exact lI h};{refine lR ⟨by rw[e1];simp[h],fun e=>by subst e;rw[ew,e2];simp[h],fun e=>by subst e;rw[es,e2];simp[h]⟩}}
    · rintro (h|⟨h,f1,f2⟩);{exact lI h}
      · rw[e1] at h;rcases fI1 h with rfl|h
        · have:=f1 rfl;rw[ew,CP,e2,CL] at this;exact this
        · rcases fI1 h with rfl|h
          · have:=f2 rfl;rw[es,CP,e2,CL] at this;exact this
          {exact lR h}
  have eb:∀ w∈r,w.tt&&&mz=w.tt:=fun w hw=>(by rcases d1.mem hw with rfl|h;{change op d' a.tt c.tt&&&mz=op d' a.tt c.tt;rw[F7,hs.sub a ha,hs.sub c hc]};{exact hs.sub w h});have d2:∀ w∈r,gw tm fm P w:=fun w hw=>(d1.mem hw).elim (fun e=>e▸wo) (hs.wok w)
  have b0:∀ j<P.length,ffm j=1->∃ u∈C (P.getD j 0) (Im (P.getD j 0) S),W6 (tm&&&P.getD j 0) (fm&&&P.getD j 0) u (op d' a.tt c.tt&&&P.getD j 0):=by
    intro j m h1;set n:=P.getD j 0;have hn:=(Xctx.hP j m).1;have e9:a.tt∈S:=hs.rep.mem.2 ⟨a,ha,rfl⟩;have e8:c.tt∈S:=hs.rep.mem.2 ⟨c,hc,rfl⟩;dsimp only[ffm] at h1
    have cm:(beq (land s (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 ||
        beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=true:=by
      change y4 (beq (land s (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=1 at h1;cases h:(beq (land s (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0);{rw[h] at h1;exact Nat.noConfusion h1};{rfl}
    simp only[AF] at cm;rcases cm with (((h01|h02)|hacc)|hd1)|hd2;{exact A7 Xctx.htm Xctx.hfm hn (a0 j m (by rw[h01];rfl))};{exact A7 Xctx.htm Xctx.hfm hn (a0 j m (by rw[h02,AL]))};{rw[no,AB,AF] at hacc;rcases hacc with gc|hcc;{exact m6 d' Xctx.htm Xctx.hfm hn (wa.cd j m gc) e8};{rw[t6];exact m6 d' Xctx.htm Xctx.hfm hn (wc.cd j m hcc) e9}}
    · cases d'
      · refine ⟨a.tt&&&n,z3 e9,F3 fun f bh ft=>?_⟩;rw[AA,AE] at bh;obtain ⟨ci,c2,b1⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g9 Xctx.hfm_lt bh.1,bh.1⟩);have a1:=congrArg (fun x=>x.testBit ci) (qE hd1);simp only[d1v,nl,nx,AA,AC,AD,b4,d3,dif_pos c2,b1,bh.2,CS] at a1;have cx:c.f.testBit ci=true:=(by rw[wc.ws.fu,dif_pos c2,b1,ft];rfl);rw[cx,CS] at a1;have d0:a.f.testBit ci=true:=(by cases gk:a.f.testBit ci<;>simp_all)
        rw[wa.ws.fu,dif_pos c2,b1] at d0;cases h:a.tt.testBit f<;>simp_all
      · refine ⟨a.tt&&&n,z3 e9,G5 fun t b2 fr=>?_⟩;rw[AA,AE] at b2;obtain ⟨ri,c1,a2⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g9 Xctx.htm_lt b2.1,b2.1⟩);have a1:=congrArg (fun x=>x.testBit ri) (qE hd1);simp only[d1v,nl,nx,AA,AC,AD,b4,d3,dif_pos c1,a2,b2.2,CS] at a1;have c4:c.tc.testBit ri=true:=(by rw[wc.ws.fs,dif_pos c1,a2,fr]);rw[c4,CS] at a1;have c5:a.tc.testBit ri=true:=(by cases gk:a.tc.testBit ri<;>simp_all)
        rw[wa.ws.fs,dif_pos c1,a2] at c5;exact c5
    · cases d'
      · rw[t6];refine ⟨c.tt&&&n,z3 e8,F3 fun f bh g2=>?_⟩;rw[AA,AE] at bh;obtain ⟨ci,c2,b1⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g9 Xctx.hfm_lt bh.1,bh.1⟩);have a1:=congrArg (fun x=>x.testBit ci) (qE hd2);simp only[d2v,nl,nx,AA,AC,AD,b4,d3,dif_pos c2,b1,bh.2,CS] at a1;have d0:a.f.testBit ci=true:=(by rw[wa.ws.fu,dif_pos c2,b1,g2];rfl);rw[d0,AN] at a1;have cx:c.f.testBit ci=true:=(by cases g0:c.f.testBit ci<;>simp_all)
        rw[wc.ws.fu,dif_pos c2,b1] at cx;cases h:c.tt.testBit f<;>simp_all
      · rw[t6];refine ⟨c.tt&&&n,z3 e8,G5 fun t b2 g1=>?_⟩;rw[AA,AE] at b2;obtain ⟨ri,c1,a2⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g9 Xctx.htm_lt b2.1,b2.1⟩);have a1:=congrArg (fun x=>x.testBit ri) (qE hd2);simp only[d2v,nl,nx,AA,AC,AD,b4,d3,dif_pos c1,a2,b2.2,CS] at a1;have c5:a.tc.testBit ri=true:=(by rw[wa.ws.fs,dif_pos c1,a2,g1]);rw[c5,AN] at a1;have c4:c.tc.testBit ri=true:=(by cases g0:c.tc.testBit ri<;>simp_all)
        rw[wc.ws.fs,dif_pos c1,a2] at c4;exact c4
  let b':ℕ->ℕ:=fun j=>b j-ffm j
  have ey:Cl P tm k b' S':=by
    intro j m q hq bs;simp only[b'] at hq;by_cases e6:ffm j=1;{obtain ⟨u,e4,ch⟩:=b0 j m e6;exact cs j m q (by omega) (hb.kill_dom Xctx.htm Xctx.hfm (Xctx.hP j m).1 e4 ch bs)}
    · have ex:ffm j=0:=by have:=ax j;omega
      rw[ex,AU] at hq;exact cs j m (q+1) (by omega) (hb.im bs)
  have eq:=hb.min hl hm.2
  have cc:∀ j<P.length,cnt r j+ffm j≤b j:=by
    intro j m;obtain ⟨p1,p2,p3⟩:=Xctx.hP j m
    have e7:cnt r j≤(S'.filter (n9 tm fm (P.getD j 0))).card:=by
      have e:cnt r j=(r.filter (fun w=>w.c.testBit (4*j))).length:=by
        have aux:∀ r0:J WS,cnt r0 j=(r0.filter (fun w=>w.c.testBit (4*j))).length:=fun r0=>by
          induction r0 with
          | nil => rfl
          | cons w t ih => rw[s9,ih,CG,fl];cases h:w.c.testBit (4*j)<;>simp[h]<;>omega
        exact aux r
      rw[e,← List.length_map WS.tt,← List.toFinset_card_of_nodup (cb.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[CZ,BL,CD] at hx;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx;exact Finset.mem_filter.2 ⟨cb.mem.2 ⟨w,h1,rfl⟩,(d2 w h1).cd j m h2⟩
    obtain ⟨q,hq,bs⟩:=eq.const_dom Xctx.htm Xctx.hfm p1 p2 p3;by_cases e6:ffm j=1;{obtain ⟨u,e4,ch⟩:=b0 j m e6;have fa:¬ q+b j<k+1:=fun h=>cs j m q h (hb.kill_dom Xctx.htm Xctx.hfm p1 e4 ch bs);omega}
    · have ex:ffm j=0:=by have:=ax j;omega
      have fa:¬ q+1+b j<k+1:=fun h=>cs j m (q+1) h (hb.im bs);omega
  have num:∀ j<P.length, ffm j≤8+b j-cnt v j+(fl a j+fl c j) /\ fgc j≤8+b j-cnt v j+(fl a j+fl c j)-ffm j /\ 8≤8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j /\ 8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j<16 /\
      8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=8+b' j-cnt r j:=by
    intro j m;have q1:=fc j m;have q2:=cc j m;have q3:=gv ha hc f3 j;have q4:=f0 j m;have q5:=d1.cnt j;rw[e5 j m] at q5;have q6:=cn a j;have q7:=cn c j;have q8:=c0 j;have q9:=ax j;simp only[b'];cases ka<;>cases kc<;>simp at q5 ⊢<;>omega
  have e1:z+(a.c+c.c)-pr.2-pr.1=pk P.length (fun j=>8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j):=(by rw[hz,ck wa,ck wc,ef,c3,cz,cz,X4 (fun j m=>(num j m).1),X4 (fun j m=>(num j m).2.1)]);refine ⟨⟨cb,eb,d2,b',fun j m=>by have:=f0 j m;simp only[b'];omega,ey,?_⟩,?_⟩
  · rw[e1];have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=(by cases ka;exact (dp _).symm;exact ck wa);have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=(by cases kc;exact (dp _).symm;exact ck wc);rw[ea,ec,X4,X4];{exact B2 fun j m=>(num j m).2.2.2.2};{intro j m;have:=(num j m).2.2.1;have:=cn a j;have:=cn c j;cases ka<;>cases kc<;>simp<;>omega}
    {intro j m;have:=(num j m).2.2.1;have:=cn a j;cases ka<;>simp<;>omega}
  {rw[nl,AT,e1,Xctx.hg,L2 (fun j m=>(num j m).2.2.2.1)];intro j m;exact (num j m).2.2.1}
lemma v4 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (ex:∀ z v,g4 (f z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {ax cx:XS} {d':O} (hs:G7 mz tm fm P (k+1) z v S) (hm:J9 R mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (b2:xs.map XS.w=v) (cs:∀ a∈xs,S3 tm fm S a) (jz:S'.card≤e) (gs:n=e->n=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) (es:n<e->e=k+1) (hb:Bi R d' ax.w.tt cx.w.tt S S') (hl:m3 R mz tm k' S') (ha:ax.w∈v) (hc:cx.w∈v) (jy:S3 tm fm S ax) (js:S3 tm fm S cx) {oa oc:O} (gk:ax.w.tt∉S'->oa=true) (gc:cx.w.tt∉S'->oc=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (s:N8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e n v1 v2 z v xs ax.w cx.w oa oc d' (op d' ax.w.tt cx.w.tt) cur ws ret=true) : ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S' /\
    ∀ w∈r,(w.tt=op d' ax.w.tt cx.w.tt/\w.r=0)\/w∈v:=by
 subst hn;set a:=ax.w;set c:=cx.w;have e1:=hb.min hl hm.2;have hq:=hb.fresh hl hm.2;have e7:∀ w∈v,w.tt≠op d' a.tt c.tt:=fun w hw e'=>hq (e'▸v7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have e6:∀ x∈S,x&&&mz=x:=fun x hx=>by obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 hx;exact hs.sub w bs
 have j2:¬ W6 tm fm 0 (op d' a.tt c.tt):=fun hd=>hb.no_dom Xctx.htm Xctx.hfm e6 hl hm.2 (by simp[C]) hd;have j1:¬ W6 tm fm mz (op d' a.tt c.tt):=fun hd=>hb.no_dom Xctx.htm Xctx.hfm e6 hl hm.2 (by simp[C]) hd;have hv:∀ w∈v,¬ W6 tm fm w.tt (op d' a.tt c.tt):=fun w hw hd=>hb.no_dom Xctx.htm Xctx.hfm e6 hl hm.2 (v7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩)) hd;set bh:=@rec (fun _=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) d';set uf:=@rec (fun _=>ℕ) (lor a.f c.f) (land a.f c.f) d';set ut:=@rec (fun _=>ℕ) (land a.t c.t) (lor a.t c.t) d'
 set pr:=@rec (fun _=>ℕ×ℕ)
  (dk (land a.f c.f) fun f3=>d6 false bh uf (xor c.f f3) (xor a.f f3) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
  (dk (land a.tc c.tc) fun f2=>d6 true bh uf (xor c.tc f2) (xor a.tc f2) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
 set o:WS:=⟨op d' a.tt c.tt,bh,uf,ut,mul ut uf,pr.1,0⟩;have e8:p7 tm fm o:=X9 d' (hs.wok a ha).ws (hs.wok c hc).ws pr.1;have ec:beq bh 0=false:=(by refine z5 fun hz=>j2 ⟨fun t ht h7=>?_,fun _ _ _=>Nat.zero_testBit _⟩;obtain ⟨r,hr,g1⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g9 Xctx.htm_lt ht,ht⟩);have h1:=congrArg (fun x=>x.testBit r) hz;rw[show bh=o.tc from rfl,e8.fs,dif_pos hr,g1,h7,AD] at h1;exact bN h1);have eq:beq uf 0=false:=(by refine z5 fun hz=>j1 ⟨fun t ht _=>by rw[Xctx.htm,AA,AE] at ht;exact ht.2,fun f hf h8=>?_⟩;obtain ⟨ci,j3,h6⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g9 Xctx.hfm_lt hf,hf⟩);have h1:=congrArg (fun x=>x.testBit ci) hz;rw[show uf=o.f from rfl,e8.fu,dif_pos j3,h6,h8,AD] at h1;exact bN h1);have g0:t4 bh uf v=false:=(by rw[show bh=a4 (a3 tm) o.tt from e8.htc,show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from e8.hf];exact R9 Xctx.hmz Xctx.htm Xctx.hfm (fun w hw=>(hs.wok w hw).ws) hv);obtain ⟨r0,hg,h5⟩:=dz o v e7;obtain ⟨s1,s2,s3,s4⟩:=ak e7 hg hs.rep.1 ha hc hb.1;have cd:∀ onDup h',L1 o.tt bh uf a c d' pr.1 v onDup h'=h' r0:=fun onDup h'=>(by unfold L1;simp only[b8];exact h5 onDup h')
 have ew:beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
  {exact (V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2};{exact (V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2};{exact (V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2};{exact (V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2}
 unfold N8 at s;simp only[b8] at s;rw[z5 (e7 a ha).symm,z5 (e7 c hc).symm] at s;change rec _ _ (beq uf 0)=true at s;rw[eq] at s;simp only[b8] at s;change rec _ _ (beq bh 0)=true at s;rw[ec] at s;change rec _ _ (t4 bh uf v)=true at s;rw[g0] at s;simp only[b8] at s
 have j4:∀ (cont:ℕ->ℕ->O), @rec (fun _=>O) (B9 bh uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) (E4 bh uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) d' =
    cont pr.1 pr.2:=fun cont=>by
  cases d'<;>simp only[pr,z7,M3,N9]
 change @rec (fun _=>O) _ _ d'=true at s;rw[j4] at s
 change @rec (fun _=>O) (ret cur ws)
  (S9 f (fM tm fm) 2 g e v.length v1 v2 (z+(a.c+c.c)-pr.2-pr.1) a.c c.c a.tt c.tt oa oc xs (L1 o.tt bh uf a c d' pr.1 v) cur ws ret)
  (beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g)=true at s
 rw[ew] at s;set z1:=z+(a.c+c.c)-pr.2-pr.1
 have d2:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map WS.tt:=(by rw[← b2,BZ];rfl)
  rw[this];exact hs.rep.1
 have a2:∀ u∈xs,u.w.tt∈S/\S3 tm fm S u:=fun u hu=>⟨hs.rep.mem.2 ⟨u.w,b2▸mM hu,rfl⟩,cs u hu⟩;have cm:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);have e9:∀ onDup h',L1 o.tt bh uf a c d' pr.1 v onDup h'=true->onDup=true\/∃ r,h' r=true:=X2 _ _ _ a c d' pr.1 v;have cb:∃ c1 w1,m8 f (fM tm fm) 2 g e v.length v1 v2 z1 a.c c.c a.tt c.tt oa oc xs (L1 o.tt bh uf a c d' pr.1 v) ret c1 w1=true:=(by unfold S9 M7 at s;cases oa;{exact ⟨cur,ws,s⟩};{cases oc;{exact ⟨cur,ws,s⟩};{rcases e9 _ _ s with hj|⟨r',g2⟩;{exact ⟨cur,ws,hj⟩};{rw[am] at g2;exact ex _ _ cur ws _ g2}}});by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
 ·
  have c5:=(V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).1;simp only[AH] at c5;have e2:=s4.len;simp at e2;have ef:=c5.rep.card;obtain ⟨c1,w1,h1⟩:=cb;unfold m8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=E2 ex _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ e9 c1 w1 _ h1;obtain ⟨c3,w3,h3⟩:=M0 ex _ _ g e v.length v1 v2 z1 c.c a.tt c.tt oa xs _ e9 c2 w2 _ h2;unfold R3 at h3;rw[bT (by omega)] at h3;simp only[b8] at h3;have e3:=Y7 Xctx c5 e1 hk;change beq (land (Nat.sub (Nat.sub z1 a.c) c.c) g) g=true at e3;rw[e3] at h3
  have q:∀ c4 w4,L1 o.tt bh uf a c d' pr.1 v (ret c4 w4) (fun v'=>f (z1-a.c-c.c) v' c4 w4 ret)=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun c4 w4 h4=>by
    rw[cd] at h4;exact ⟨z1-a.c-c.c,r0,c4,w4,ret,h4,c5,fun w hw=>(s4.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases e0:beq (Nat.succ v.length) e
  · simp only[e0] at h3;cases fr:beq (add v.length 2) e;{simp only[fr] at h3;exact q c3 w3 h3}
    · simp only[fr] at h3;have jh:v.length+2=e:=qE fr;have dm:=es (by omega);have a0:k'≤S.card+1:=(by have:=hs.rep.card;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=Z2 (fun _ h=>h) cm hm hb hl a0 q1 q2;rw[x0] at h3;obtain ⟨j,ca,a1⟩:=J3 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c4,w4,h4⟩:=C5 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        have cc:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,rfl⟩}
        · exfalso;have:=a1 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,
        fun hp=>by have:=a1 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exfalso;rcases ca u b1 with h0|h0<;>exact d0 (by simp[h0])}
        · exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
  · simp only[e0] at h3;have f1:v.length+1=e:=qE e0;have dm:=es (by omega);have a0:S.card=k':=(by have:=hs.rep.card;have:=e1.size;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=Z3 (fun _ h=>h) cm hm hb hl a0 q1 q2;cases ey:n5 a.tt c.tt xs [];{exfalso;obtain ⟨x,hx,y,hy,ea,fn,ff,fc,fa,hh⟩:=R1 a.tt c.tt xs [] (by simpa using d2) (by simp) ey;simp only[BR] at hx hy;exact R4 ch a2 hx hy ea fn ff fc fa hh}
    · simp only[ey] at h3;rw[x0] at h3;obtain ⟨j,ca,a1⟩:=J3 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c4,w4,h4⟩:=C6 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        have cc:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,rfl⟩}
        · exfalso;have:=a1 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,
        fun hp=>by have:=a1 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exfalso;rcases ca u b1 with h0|h0<;>exact d0 (by simp[h0])}
        · exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
 ·
  have c5:=(V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).1;simp only[AH,AG,AU] at c5;have e2:=s2.len;simp only[AH,AG] at e2;have ef:=c5.rep.card;obtain ⟨c1,w1,h1⟩:=cb;unfold m8 at h1;rw[bT (by omega)] at h1;unfold M9 at h1;rw[gc q2] at h1;simp only[b8] at h1;have e3:=Y7 Xctx c5 e1 hk;change beq (land (Nat.sub z1 a.c) g) g=true at e3;rw[e3] at h1
  have q:∀ (onDup:O) (k':ℕ->J ℕ->O) c2 w2,L1 o.tt bh uf a c d' pr.1 v onDup (fun r=>S7 c.tt r (fun v'=>f (z1-a.c) v' c2 w2 k'))=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun onDup k' c2 w2 h2=>by
    rw[cd,W2] at h2;exact ⟨z1-a.c,r0.filter (fun w=>!beq w.tt c.tt),c2,w2,k',h2,c5,fun w hw=>(s2.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases e5:beq v.length e
  · simp only[e5] at h1;cases e0:beq (Nat.succ v.length) e;{simp only[e0] at h1;exact q _ _ c1 w1 h1}
    · simp only[e0] at h1;have f1:v.length+1=e:=qE e0;have dm:=es (by omega);have a0:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=M5 (fun _ h=>h) cm hm hb hl a0 q1 q2;rw[k7] at h1;obtain ⟨j,ca,a1⟩:=v0 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c2,w2,h2⟩:=C5 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b0,d1⟩:=mP1 (b2.symm▸ha);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,congrArg WS.tt d1⟩}
        · exact absurd (congrArg WS.tt d1) (a1 u h2'))
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a1 e he hp,(a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact absurd (by simp[ca u b1]) d0}
        · exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
  · simp only[e5] at h1;obtain ⟨dm,ft⟩:=gs (qE e5);have a0:S.card=k'+1:=(by have:=hs.rep.card;have:=e1.size;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=y6 (fun _ h=>h) cm hm hb hl a0 q1 q2;cases eb:g8 v1 v2 a.tt;{exfalso;obtain ⟨x,hx,y,hy,ea,fn,fc,hh⟩:=ft a.tt eb;exact s5 ch a2 hx hy ea fn fc hh}
    · simp only[eb] at h1;rw[k7] at h1;obtain ⟨j,ca,a1⟩:=v0 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c2,w2,h2⟩:=C6 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b0,d1⟩:=mP1 (b2.symm▸ha);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,congrArg WS.tt d1⟩}
        · exact absurd (congrArg WS.tt d1) (a1 u h2'))
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a1 e he hp,(a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact absurd (by simp[ca u b1]) d0}
        · exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
 ·
  have c5:=(V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).1;simp only[AH,AG,AU] at c5;have e2:=s3.len;simp only[AH,AG] at e2;have ef:=c5.rep.card;obtain ⟨c1,w1,h1⟩:=cb;unfold m8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=E2 ex _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ e9 c1 w1 _ h1;unfold M8 at h2;rw[gk q1] at h2;simp only[b8] at h2;have e3:=Y7 Xctx c5 e1 hk;change beq (land (Nat.sub z1 c.c) g) g=true at e3;rw[e3] at h2
  have q:∀ (onDup:O) (k':ℕ->J ℕ->O) c3 w3,L1 o.tt bh uf a c d' pr.1 v onDup (fun r=>S7 a.tt r (fun v'=>f (z1-c.c) v' c3 w3 k'))=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun onDup k' c3 w3 h3=>by
    rw[cd,W2] at h3;exact ⟨z1-c.c,r0.filter (fun w=>!beq w.tt a.tt),c3,w3,k',h3,c5,fun w hw=>(s3.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases e5:beq v.length e
  · simp only[e5] at h2;cases e0:beq (Nat.succ v.length) e;{simp only[e0] at h2;exact q _ _ c2 w2 h2}
    · simp only[e0] at h2;have f1:v.length+1=e:=qE e0;have dm:=es (by omega);have a0:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=M5 (fun _ h=>h) cm hm hb.symm hl a0 q2 q1;rw[k7] at h2;obtain ⟨j,ca,a1⟩:=v0 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c3,w3,h3⟩:=C5 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b0,d1⟩:=mP1 (b2.symm▸hc);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,congrArg WS.tt d1⟩}
        · exact absurd (congrArg WS.tt d1) (a1 u h2'))
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a1 e he hp,(a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact absurd (by simp[ca u b1]) d0}
        · exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
  · simp only[e5] at h2;obtain ⟨dm,ft⟩:=gs (qE e5);have a0:S.card=k'+1:=(by have:=hs.rep.card;have:=e1.size;omega);obtain ⟨f0,e4,c0,Pi0,ch⟩:=y6 (fun _ h=>h) cm hm hb.symm hl a0 q2 q1;cases eb:g8 v1 v2 c.tt;{exfalso;obtain ⟨x,hx,y,hy,ea,ff,fa,hh⟩:=ft c.tt eb;exact s5 ch a2 hx hy ea ff fa hh}
    · simp only[eb] at h2;rw[k7] at h2;obtain ⟨j,ca,a1⟩:=v0 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 d2;rw[CH,BT] at m
      obtain ⟨c3,w3,h3⟩:=C6 ch Xctx.fx Xctx.fy
       (fun e he=>(cs e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b0,d1⟩:=mP1 (b2.symm▸hc);rcases mA1 (j.symm.subset b0) with b1|h2';{exact ⟨u,b1,congrArg WS.tt d1⟩}
        · exact absurd (congrArg WS.tt d1) (a1 u h2'))
       m.2.1
       (fun e he=>⟨(a2 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a1 e he hp,(a2 e (j.subset (mR _ he))).2⟩)
       (fun x cc d0=>by
        obtain ⟨w,bs,rfl⟩:=hs.rep.mem.1 cc;obtain ⟨u,b0,rfl⟩:=mP1 (b2.symm▸bs);rcases mA1 (j.symm.subset b0) with b1|h2';{exact absurd (by simp[ca u b1]) d0}
        · exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
 ·
  have c5:=(V2 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).1;simp only[AG,AU] at c5;unfold S9 M7 at s;rw[gk q1,gc q2,cd,am] at s;exact ⟨z1,r0.filter (fun w=>!(beq w.tt a.tt||beq w.tt c.tt)),cur,ws,_,s,c5,fun w hw=>(s1.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
lemma N4 {e n:ℕ} {h:C1} (v:∀ a c r oc d tt,g4 (h a c r oc d tt)) {ax cx:XS} {d':O} {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (h0:¬ (n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (h1:¬ (n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (j:(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P9 h) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P8 h) (P7 h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃ q m k1,h ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) q m k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at h0 h1 j ⊢;cases b1:ble n e
 · simp only[b1] at j;obtain ⟨r,oc⟩:=h0 (fun t=>by rw[bT t] at b1;exact bN b1);unfold P9 w6 at j;dsimp only at j;cases d';{simp only[AG] at r oc ⊢;rw[r,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at r oc ⊢
     have h2:∃ q m,B5 h a c ya yc k q m=true:=by
       cases p1:beq (land xa c.tc) xa<;>simp only[p1] at j
       {exact ⟨cur,ws,j⟩}
       · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at j
         {exact ⟨cur,ws,j⟩};{exact v a c true true false _ cur ws _ j}
     obtain ⟨q,m,h2⟩:=h2;unfold B5 at h2;rw[r,oc] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩
 · simp only[b1] at j;cases z:ble (Nat.succ n) e
   · simp only[z] at j;have s:=h1 (fun t=>by rw[bT t] at z;exact bN z);unfold P8 w5 at j;dsimp only at j;cases d'
     · simp only[AG] at s ⊢;rcases s with r|oc;{rw[r] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
       · cases oa':beq (land xa c.tc) xa<;>rw[oa'] at j<;>dsimp only at j
         {rw[oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩};{exact ⟨cur,ws,_,j⟩}
     · simp only[AH] at s ⊢
       have h2:∃ q m,B4 h a c ya yc k q m=true:=by
         cases p1:beq (land xa c.tc) xa<;>simp only[p1] at j
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at j
           {exact ⟨cur,ws,j⟩};{exact v a c false true false _ cur ws _ j}
         {exact v a c true _ false _ cur ws _ j}
       obtain ⟨q,m,h2⟩:=h2;unfold B4 at h2;rcases s with r|oc;{rw[r] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩};{exact ⟨q,m,k,h2⟩}
   {simp only[z] at j;unfold P7 at j;dsimp only at j;cases d';{exact ⟨cur,ws,_,j⟩};{obtain ⟨q,m,h2⟩:=v a c _ _ false _ cur ws _ j;exact ⟨q,m,k,h2⟩}}
lemma J4 {lb H e n:ℕ} {h:y9} (hh:∀ nl a c oa oc d tt,g4 (h nl a c oa oc d tt)) {ax cx:XS} {d':O} {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (c2:lb≤k5 ax.w.r cx.w.r d') (a0:hb H (k5 ax.w.r cx.w.r d')=true) (h0:¬ (n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (h1:¬ (n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (j:(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (E0 lb H h) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D8 lb H h) (D6 lb H h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃ v q k1,h (k5 ax.w.r cx.w.r d'+1) ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) v q k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at c2 a0 h0 h1 j ⊢;have a1:=bT c2
 have a2:∀ (fn:ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀ gk,g4 (fn gk)) -> ∀ cur ws t,(st (s8 a.r c.r false) fun gk=>rec (t cur ws) (rec (t cur ws) (fn gk cur ws t) (hb H gk)) (ble lb gk))=true->∃ v q,t v q=true:=
   fun fn c3 z s t m=>by
     simp only[b8] at m;cases b:ble lb (s8 a.r c.r false)<;>simp only[b] at m
     {exact ⟨z,s,m⟩};{cases bh:hb H (s8 a.r c.r false)<;>simp only[bh] at m;exact ⟨z,s,m⟩;exact c3 _ z s t m}
 cases b1:ble n e
 · simp only[b1] at j;obtain ⟨oa,oc⟩:=h0 (fun bs=>by rw[bT bs] at b1;exact bN b1);unfold E0 L6 at j;dsimp only at j;cases d';{simp only[AG,b8,G4,a1,a0] at oa oc j ⊢;unfold w6 at j;rw[oa,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at oa oc ⊢
     have h2:∃ v q,D9 lb H h a c ya yc k v q=true:=
       a2 (fun gk z s t=>w6 (h (Nat.succ gk)) a c xa xc t z s) (fun gk z s t m=>by
         unfold w6 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
         {exact ⟨z,s,m⟩}
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
           {exact ⟨z,s,m⟩}
           · exact hh _ a c true true false _ z s t m) cur ws _ j
     obtain ⟨v,q,h2⟩:=h2;unfold D9 B5 at h2;simp only[b8,G4,a1,a0] at h2;rw[oa,oc] at h2 ⊢;dsimp only at h2;exact ⟨v,q,k,h2⟩
 · simp only[b1] at j;cases b2:ble (Nat.succ n) e
   · simp only[b2] at j;have b0:=h1 (fun bs=>by rw[bT bs] at b2;exact bN b2);unfold D8 L5 at j;dsimp only at j;cases d'
     · simp only[AG,b8,G4,a1,a0] at b0 j ⊢;unfold w5 at j;rcases b0 with oa|oc;{rw[oa] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
       · cases oa':beq (land xa c.tc) xa<;>rw[oa'] at j<;>dsimp only at j
         {rw[oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩};{exact ⟨cur,ws,_,j⟩}
     · simp only[AH] at b0 ⊢
       have h2:∃ v q,D7 lb H h a c ya yc k v q=true:=
         a2 (fun gk z s t=>w5 (h (Nat.succ gk)) a c xa xc t z s) (fun gk z s t m=>by
           unfold w5 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
           · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
             {exact ⟨z,s,m⟩};{exact hh _ a c false true false _ z s t m}
           · exact hh _ a c true _ false _ z s t m) cur ws _ j
       obtain ⟨v,q,h2⟩:=h2;unfold D7 B4 at h2;simp only[b8,G4,a1,a0] at h2;rcases b0 with oa|oc;{rw[oa] at h2 ⊢;dsimp only at h2;exact ⟨v,q,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨v,q,k,h2⟩};{exact ⟨v,q,k,h2⟩}
   · simp only[b2] at j;unfold D6 L4 at j;dsimp only at j;cases d';{simp only[AG,b8,G4,a1,a0] at j ⊢;exact ⟨cur,ws,_,j⟩}
     · have h2:∃ v q,D5 lb H h a c ya yc k v q=true:=
         a2 (fun gk z s t=>h (Nat.succ gk) a c _ _ false _ z s t) (fun gk=>hh _ a c _ _ false _) cur ws _ j
       obtain ⟨v,q,h2⟩:=h2;unfold D5 X7 at h2;simp only[b8,G4,a1,a0] at h2;exact ⟨v,q,k,h2⟩
lemma v3 {S q:I ℕ} {ax cx:XS} {d':O} {k k' z e:ℕ} {v:J WS} (hs:G7 mz tm fm P (k+1) z v S) (hm:J9 Z0 mz tm (k'+1) S) (a2:q.card≤e) (hb:Bi Z0 d' ax.w.tt cx.w.tt S q) (hl:m3 Z0 mz tm k' q) (ha:ax.w∈v) (hc:cx.w∈v) (bs:S3 tm fm S ax) (b2:S3 tm fm S cx) : (ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true) /\ (cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) /\ (¬ (v.length≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) /\ (¬ (v.length+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/
  (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true):=by
 have fa:ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true:=fun h=>(by cases d';exact R7 Xctx.htm Xctx.hfm (hs.wok _ hc).ws bs hb hl h;exact V1 Xctx.htm Xctx.hfm (hs.wok _ hc).ws bs hb hl h);have fc:cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true:=fun h=>(by cases d';exact R7 Xctx.htm Xctx.hfm (hs.wok _ ha).ws b2 hb.symm hl h;exact V1 Xctx.htm Xctx.hfm (hs.wok _ ha).ws b2 hb.symm hl h);have t:op d' ax.w.tt cx.w.tt∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));obtain ⟨c2,U,e1,e2,_⟩:=hb;have s:op d' ax.w.tt cx.w.tt∉U:=fun h=>t (by rw[e1];simp[h]);have b1:ax.w.tt≠op d' ax.w.tt cx.w.tt:=fun e=>t (by rw[← e,e1];simp);have b0:cx.w.tt≠op d' ax.w.tt cx.w.tt:=fun e=>t (by rw[← e,e1];simp);have j:=hs.rep.card;have c1:ax.w.tt∈q->v.length≤q.card:=fun c=>(by have a1:ax.w.tt∈U:=(by rw[e2,CL] at c;exact c.resolve_left b1);have eS:S=insert cx.w.tt U:=(by rw[e1,insert_comm,insert_eq_of_mem a1]);have h1:=card_insert_le cx.w.tt U;rw[e2,card_insert_of_notMem s];rw[eS] at j;omega);have c0:cx.w.tt∈q->v.length≤q.card:=fun m=>(by have a0:cx.w.tt∈U:=(by rw[e2,CL] at m;exact m.resolve_left b0);have eS:S=insert ax.w.tt U:=(by rw[e1,insert_eq_of_mem a0]);have h1:=card_insert_le ax.w.tt U;rw[e2,card_insert_of_notMem s];rw[eS] at j;omega);have bh:ax.w.tt∈q->cx.w.tt∈q->v.length+1≤q.card:=fun c m=>(by have a1:ax.w.tt∈U:=(by rw[e2,CL] at c;exact c.resolve_left b1);have a0:cx.w.tt∈U:=(by rw[e2,CL] at m;exact m.resolve_left b0);have eS:S=U:=(by rw[e1,insert_eq_of_mem a0,insert_eq_of_mem a1]);rw[e2,card_insert_of_notMem s,← eS,j]);refine ⟨fa,fc,fun r=>⟨fa (fun c=>r (lTr (c1 c) a2)),fc (fun m=>r (lTr (c0 m) a2))⟩,fun r=>?_⟩;by_cases c:ax.w.tt∈q;{exact lR (fc (fun m=>r (lTr (bh c m) a2)))};{exact lI (fa c)}
lemma D4 {k k' n y:ℕ} {S S1:I ℕ} {d:O} {a b:ℕ} {xs:J XS} (hn:S.card=n) (hm:J9 Z0 mz tm (k'+1) S) (hk:k'+1≤k) (hb:Bi Z0 d a b S S1) (hl:m3 Z0 mz tm k' S1) (q:∀ e∈xs,e.w.tt∈S/\S3 tm fm S e) (hy:y=0\/(y=1/\n=k/\∀ u,∃ x∈xs,∃ z∈xs,x.w.tt≠z.w.tt/\x.w.tt≠u/\z.w.tt≠u/\x4 x z=true)) :
   S1.card≤k-y:=by
 have hs:=(hb.min hl hm.2).size;rcases hy with rfl|⟨rfl,rfl,r⟩;{omega}
 · by_cases cb:k'+1<S.card;{omega}
   · have b2:S.card=k'+1:=by omega
     have j:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);have v:op d a b∉S:=fun h=>hb.fresh hl hm.2 (v7 _ _ (by simpa using h));obtain ⟨a1,U,e1,s,_⟩:=hb;have b1:op d a b∉U:=fun h=>v (by rw[e1];simp[h]);have ca:a≠op d a b:=fun e=>v (by rw[← e,e1];simp);have c5:b≠op d a b:=fun e=>v (by rw[← e,e1];simp)
     have c:a∉S1:=fun ax=>by
      by_cases m:b∈S1
      · have a2:a∈U:=by rw[s,CL] at ax;exact ax.resolve_left ca
        have a0:b∈U:=(by rw[s,CL] at m;exact m.resolve_left c5);have eS:S=U:=(by rw[e1,insert_eq_of_mem a0,insert_eq_of_mem a2]);rw[s,card_insert_of_notMem b1,← eS] at hs;omega
      {obtain ⟨f0,bh,c0,Pi0,b0⟩:=y6 (fun _ h=>h) j hm ⟨a1,U,e1,s,V3 _ _ _⟩ hl b2 ax m;obtain ⟨x,hx,z,hz,t,c4,c2,hh⟩:=r a;exact s5 b0 q hx hz t c4 c2 hh}
     have hb_out:b∉S1:=fun m=>by
      obtain ⟨f0,bh,c0,Pi0,b0⟩:=y6 (fun _ h=>h) j hm
        ⟨a1.symm,U,by rw[insert_comm];exact e1,by rw[t6];exact s,V3 _ _ _⟩ hl b2 m c
      obtain ⟨x,hx,z,hz,t,c3,c1,hh⟩:=r b;exact s5 b0 q hx hz t c3 c1 hh
     have a2:a∉U:=fun h=>c (by rw[s];simp[h]);have a0:b∉U:=fun h=>hb_out (by rw[s];simp[h]);have bs:S.card=U.card+2:=(by rw[e1,card_insert_of_notMem (by simp[a1,a2]),card_insert_of_notMem a0]);rw[s,card_insert_of_notMem b1];omega
lemma af {R:ℕ->ℕ} {ls0:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (cc:∀ s z v,g4 (f s z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {x y:ℕ} {d':O} (hs:G7 mz tm fm P (k+1) z v S) (hm:J9 Z0 mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (bs:xs.map XS.w=v) (m:∀ a∈xs,S3 tm fm S a) (cd:S'.card≤e) (dm:n=e->n=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) (d2:n<e->e=k+1) (cb:Bi R d' x y S S') (hl:m3 Z0 mz tm k' S') (cm:jx R v) (ch:ls0=0\/x=ls0\/y=ls0\/ls0<op d' x y) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (hp:A2 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e n v1 v2 z v xs ret cur ws=true) : ∃ z' r c1 w1 k1,f (op d' x y) z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S' /\
     ∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 cb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 cb.sub.2.1;obtain ⟨ax,a2,rfl⟩:=mP1 (bs.symm▸ha);obtain ⟨cx,a1,rfl⟩:=mP1 (bs.symm▸hc);have c0:Bi Z0 d' ax.w.tt cx.w.tt S S':=cb.rel fun _ _ _ _=>V3 _ _ _;have e1:ax.w.r=0\/cx.w.r=0:=(by obtain ⟨_,_,_,_,e3⟩:=cb;rcases e3 with h1|h1;{rcases cm ax.w ha with h2|h2;exact lI h2;exact lI (h2.trans h1)};{rcases cm cx.w hc with h2|h2;exact lR h2;exact lR (h2.trans h1)});have e2:ax≠cx:=fun e'=>cb.1 (congrArg (fun u:XS=>u.w.tt) e')
 set j:C1:=@rec (fun _=>C1)
   (Y4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e v.length v1 v2 z v xs)
   (Y3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e v.length v1 v2 z v xs)
   (beq ls0 0)
 have ca:∀ a' c' oa oc d tt,g4 (j a' c' oa oc d tt):=by
   cases c5:beq ls0 0<;>simp only[j,c5]
   {exact fun a' c' oa oc d tt=>U8 cc g e v.length v1 v2 z v xs a' c' oa oc d tt};{exact fun a' c' oa oc d tt=>U7 cc g e v.length v1 v2 z v xs a' c' oa oc d tt}
 have t:∀ {u1 u2:WS} {oa oc:O} {c1:ℕ} {w1:J ℕ} {k1:ℕ->J ℕ->O}, (ls0=0\/u1.tt=ls0\/u2.tt=ls0\/ls0<op d' u1.tt u2.tt) -> j u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true -> N8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1)
      (f (op d' u1.tt u2.tt)) g e v.length v1 v2 z v xs u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true:=by
   intro u1 u2 oa oc c1 w1 k1 q a0;simp only[j] at a0;cases c5:beq ls0 0<;>simp only[c5] at a0
   {unfold Y4 at a0;simp only[b8,cw q] at a0;exact a0};{unfold Y3 at a0;simp only[b8] at a0;exact a0}
 have b0:∀ {fP:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O},(∀ u1 u2,g4 (fP u1 u2)) -> F0 fP xs ret cur ws=true->(∃ c1 w1 k1,fP ax cx c1 w1 k1=true)\/(∃ c1 w1 k1,fP cx ax c1 w1 k1=true):=fun hC q=>bt hC q a2 a1 e2 e1
 have bh:(∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P9 j) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P8 j) (P7 j) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P9 j) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (P8 j) (P7 j) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   have q:D3 j e v.length xs ret cur ws=true:=(by unfold A2 at hp;cases c5:beq ls0 0<;>simp only[j,c5] at hp ⊢<;>exact hp)
   unfold D3 at q;cases b1:ble v.length e<;>simp only[b1] at q ⊢
   {exact b0 (U5 ca) q}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at q ⊢
     {exact b0 (U4 ca) q};{exact b0 (U3 ca) q}
 rcases bh with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,d0⟩:=v3 Xctx hs hm cd c0 hl ha hc (m ax a2) (m cx a1);obtain ⟨c2,w2,k2,h2⟩:=N4 Xctx ca h0 d0 h1;exact v4 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0 hl ha hc (m ax a2) (m cx a1) fa fc (t ch h2)}
 · have cs:ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0<op d' cx.w.tt ax.w.tt:=by
     rw[t6];rcases ch with h'|h'|h'|h';exacts [lI h',lR (lR (lI h')),lR (lI h'),lR (lR (lR h'))]
   obtain ⟨fc,fa,h0,d0⟩:=v3 Xctx hs hm cd c0.symm hl hc ha (m cx a1) (m ax a2);obtain ⟨c2,w2,k2,h2⟩:=N4 Xctx ca h0 d0 h1;obtain ⟨z',r,c3,w3,k3,e0,d1,c4⟩:=v4 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0.symm hl hc ha (m cx a1) (m ax a2) fc fa (t cs h2);rw[t6] at e0 c4;exact ⟨z',r,c3,w3,k3,e0,d1,c4⟩
lemma Q0 {R:ℕ->ℕ} {lb H:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (cb:∀ nl z v,g4 (f nl z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {x y:ℕ} {d':O} (hs:G7 mz tm fm P (k+1) z v S) (hm:J9 Z0 mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (a2:xs.map XS.w=v) (h:∀ a∈xs,S3 tm fm S a) (c0:S'.card≤e) (d0:n=e->n=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) (cs:n<e->e=k+1) (a1:Bi Z0 d' x y S S') (hl:m3 Z0 mz tm k' S') (j:∀ w∈v,w.r=R w.tt) (dm:R x≠0) (d2:R y≠0) (e0:lb≤k5 (R x) (R y) d') (e1:hb H (k5 (R x) (R y) d')=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (hp:x3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H f g e n v1 v2 z v xs ret cur ws=true) : ∃ z' r c1 w1 k1,f (k5 (R x) (R y) d'+1) z' r c1 w1 k1=true/\G7 mz tm fm P k z' r S' /\
     ∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 a1.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 a1.sub.2.1;obtain ⟨ax,s,rfl⟩:=mP1 (a2.symm▸ha);obtain ⟨cx,q,rfl⟩:=mP1 (a2.symm▸hc);have cd:ax.w.r≠0:=(by rw[j ax.w ha];exact dm);have cc:cx.w.r≠0:=(by rw[j cx.w hc];exact d2);have ca:ax≠cx:=fun e'=>a1.1 (congrArg (fun u:XS=>u.w.tt) e');have c4:lb≤k5 ax.w.r cx.w.r d':=(by rw[j ax.w ha,j cx.w hc];exact e0);have c5:hb H (k5 ax.w.r cx.w.r d')=true:=(by rw[j ax.w ha,j cx.w hc];exact e1);set m:y9:=fun nl=>N8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) (f nl) g e v.length v1 v2 z v xs;have bh:∀ nl a' c' oa oc d tt,g4 (m nl a' c' oa oc d tt):=fun nl a' c' oa oc d tt=>H9 (cb nl) g e v.length v1 v2 z v xs a' c' oa oc d tt
 have a0:(∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (E0 lb H m) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D8 lb H m) (D6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (E0 lb H m) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D8 lb H m) (D6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   unfold x3 at hp;cases b1:ble v.length e<;>simp only[b1] at hp ⊢
   {exact L3 (N7 bh) hp s q ca cd cc}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at hp ⊢
     {exact L3 (N6 bh) hp s q ca cd cc};{exact L3 (N5 bh) hp s q ca cd cc}
 rcases a0 with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,ch⟩:=v3 Xctx hs hm c0 a1 hl ha hc (h ax s) (h cx q);obtain ⟨c2,w2,k2,h2⟩:=J4 Xctx bh c4 c5 h0 ch h1;obtain ⟨z',r,c3,w3,k3,bs,b0,t⟩:=v4 Xctx (cb _) hs hm hk rfl a2 h c0 d0 cs a1 hl ha hc (h ax s) (h cx q) fa fc h2;rw[j ax.w ha,j cx.w hc] at bs;exact ⟨z',r,c3,w3,k3,bs,b0,t⟩}
 · have cm:lb≤k5 cx.w.r ax.w.r d':=by rw[G3];exact c4
   have d1:hb H (k5 cx.w.r ax.w.r d')=true:=(by rw[G3];exact c5);obtain ⟨fc,fa,h0,ch⟩:=v3 Xctx hs hm c0 a1.symm hl hc ha (h cx q) (h ax s);obtain ⟨c2,w2,k2,h2⟩:=J4 Xctx bh cm d1 h0 ch h1;obtain ⟨z',r,c3,w3,k3,bs,b0,t⟩:=v4 Xctx (cb _) hs hm hk rfl a2 h c0 d0 cs a1.symm hl hc ha (h cx q) (h ax s) fc fa h2;rw[G3,j ax.w ha,j cx.w hc] at bs;rw[t6] at t;exact ⟨z',r,c3,w3,k3,bs,b0,t⟩
theorem bv:∀ (s:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  J5 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g s k ls0 z v cur ws ret=true ->
  G7 mz tm fm P k z v S->jx R v ->
  ∀ k'≤k,Z5 mz tm R ls0 k' S->(∀ q<k',¬ w7 Z0 mz tm q (C mz S))->False:=by
 intro s;induction s with
 | zero => intro _ _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ s ih =>
  intro R k ls0 z v S cur ws ret c h hs bh k' hk hc a1;have bs:J5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (s+1) k ls0 z v cur ws ret = st (G2 v) (fun n=>@rec (fun _=>O) (p4 c v cur ws ret fun xs=>C2 c 2 (Nat.succ k) n xs cur ws ret fun y v1 v2 c1 w1 => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => A2 c 2 (a7 (a3 tm) (a3 fm) P 1) ls0 (J5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g s k1) g e n v1 v2 z v xs ret c1 w1) false (ble n 1)):=rfl;rw[bs,b8,R2] at h;cases h0:ble v.length 1
  · rw[h0] at h;have e5:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have ch:∀ t f,TF tm fm t f->∃ w∈S,y8 w t f:=fun t f c5=>hc.live.cov c5.1 (c8 Xctx.htm (Xctx.hfm▸c5.2));obtain ⟨xs,d0,a2,b2⟩:=w9 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) ch (cur:=cur) (ws:=ws) (ret:=ret);rw[d0] at h;have c4:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,cx,c0,Pi0,a0,hj⟩:=J9.ks (fun _ h=>h) c4 hc.live a1
    have cc:(xs.map (fun e=>e.w.tt)).Nodup:=by
     have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← a2,BZ];rfl)
     rw[this];exact hs.rep.1
    have b0:∀ e∈xs,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a2▸mM he,rfl⟩,b2 e he⟩;have b1:KS tm fm S (j+(k-k')) f0 cx c0 Pi0:=⟨a0.own,a0.fk,a0.fp,a0.s1,a0.s2,a0.fq,a0.s3,fun x hx=>lTr (a0.lab x hx) (Nat.le_add_right _ _)⟩;refine D1 b1 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) cc (fun e he=>b9.of_XOk b1 (b0 e he).1 (b0 e he).2) (fun x hx=>by obtain ⟨w,d1,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,e2,rfl⟩:=mP1 (a2.symm▸d1);exact ⟨e,e2,rfl⟩) (fun y v1 v2 c1 w1 hy d2 hF=>?_) h;simp only[b8] at hF
    cases hc with
    | stop hcard1 _ => have:=hs.rep.card;omega
    | @bi ls0' k0 d a b S S1 cm cb hc1 =>
     obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have ax:Bi Z0 d a b S S1:=cm.rel fun _ _ _ _=>V3 _ _ _;have e4:=D4 (y:=y) Xctx hs.rep.card ⟨ax.live hc1.live,a1⟩ hk ax hc1.live b0 (by rcases hy with rfl|⟨rfl,cd,cs⟩;exact lI rfl;exact lR ⟨rfl,by omega,cs⟩);have e0:v.length=k+1-y->v.length=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=fun e3=>(by rcases hy with rfl|⟨rfl,cd,_⟩;exact ⟨by omega,d2⟩;omega)
     have dm:v.length<k+1-y->k+1-y=k+1:=fun e3=>by rcases hy with rfl|⟨rfl,cd,_⟩<;>omega
     obtain ⟨z',r,c2,w2,k2,e1,ca,c3⟩:=af Xctx (J0 c c 2 (a7 (a3 tm) (a3 fm) P 1) g s k) hs ⟨ax.live hc1.live,a1⟩ (by omega) rfl a2 b2 e4 e0 dm cm hc1.live bh cb hF;exact ih R k (op d a b) z' r S1 c2 w2 k2 e1 ca (fun w hw=>(c3 w hw).elim (fun e=>lI e.2) (bh w)) k0 (by omega) hc1 (ax.min hc1.live a1).2
  {rw[h0] at h;exact bN h}
lemma F9 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:J WS} {s:J XS} {S:I ℕ} (hs:G7 mz tm fm P k z v S) (a2:∀ w∈v,w.r=R w.tt) (cx:2≤v.length) (a1:s.map XS.w=v) (a0:∀ a∈s,S3 tm fm S a) {k':ℕ} (hk:k'≤k) (d0:k'≤K) (cb:m3 R mz tm k' S) (ca:∀ q<k',¬ w7 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+1=k+1/\∀ u,∃ a∈s,∃ b∈s,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true)) (c3:∀ u,g8 v1 v2 u=false->∃ a∈s,∃ b∈s,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
  (c5:let c1:=fM tm fm
   A2 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0
    (J5 c1 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v s ret cur ws=true):False:=by
 have c:∀ q<k',¬ w7 Z0 mz tm q (C mz S):=fun q hq c4=>ca q hq (c4.mono le_rfl (Q5 Set.subset_union_right));have t:=aq k' R 0 S ⟨cb,c⟩ (jf R mz tm k' S);have b0:∀ e∈s,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a1▸mM he,rfl⟩,a0 e he⟩
 cases t with
 | stop hcard1 _ => have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 bs b2 hc1 =>
  obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have j:Bi Z0 d a b S S1:=bs.rel fun _ _ _ _=>V3 _ _ _;have cs:=D4 (y:=y) Xctx hs.rep.card ⟨j.live hc1.live,c⟩ hk j hc1.live b0 (by rcases hy with rfl|⟨rfl,bh,c0⟩;exact lI rfl;exact lR ⟨rfl,by omega,c0⟩);have cd:v.length=k+1-y->v.length=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈s,∃ b∈s,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=fun cm=>(by rcases hy with rfl|⟨rfl,bh,_⟩;exact ⟨by omega,c3⟩;omega)
  have cc:v.length<k+1-y->k+1-y=k+1:=fun cm=>by rcases hy with rfl|⟨rfl,bh,_⟩<;>omega
  obtain ⟨z',r,c2,w2,k2,ch,b1,ax⟩:=af Xctx (J0 (fM tm fm) (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K k) hs ⟨j.live hc1.live,c⟩ (by omega) rfl a1 a0 cs cd cc bs hc1.live (fun w hw=>lR (a2 w hw)) b2 c5;exact bv Xctx K R k (op d a b) z' r S1 c2 w2 k2 ch b1 (fun w hw=>(ax w hw).elim (fun e=>lI e.2) (fun h=>lR (a2 w h))) k0 (by omega) hc1 (j.min hc1.live c).2
theorem ar {R:ℕ->ℕ} (fx:∀ x,R x≤MAXR) (e3:MAXR≤15) (bs:∀ x y,R x≠0->R x=R y->x=y) {K:ℕ} : ∀ (s k lb z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  L9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K s k lb z v cur ws ret=true ->
  G7 mz tm fm P k z v S->(∀ w∈v,w.r=R w.tt) ->
  ∀ k'≤k,k'≤K->C8 R lb mz tm k' S ->
  (∀ q<k',¬ w7 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 have cb:∀ x,R x≤15:=fun x=>lTr (fx x) e3
 intro s;induction s with
 | zero => intro _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ s ih =>
  intro k lb z v S cur ws ret c h hs b2 k' hk eb hl b1;have cc:L9 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K (s+1) k lb z v cur ws ret = st (G2 v) (fun n=>@rec (fun _=>O) (p4 c v cur ws ret fun xs=>C2 c 2 (Nat.succ k) n xs cur ws ret fun y v1 v2 c1 w1 => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => x3 c 2 (a7 (a3 tm) (a3 fm) P 1) lb FF (L9 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K s k1) g e n v1 v2 z v xs (A2 c 2 (a7 (a3 tm) (a3 fm) P 1) 0 (J5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K k1) g e n v1 v2 z v xs ret) c1 w1) false (ble n 1)):=rfl;rw[cc,b8,R2] at h;cases h0:ble v.length 1
  · rw[h0] at h;have d2:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have b0:J9 Z0 mz tm k' S:=⟨hl.toZ0,fun q hq e7=>b1 q hq (e7.mono le_rfl (Q5 Set.subset_union_right))⟩;have dm:∀ t f,TF tm fm t f->∃ w∈S,y8 w t f:=fun t f cs=>hl.toZ0.cov cs.1 (c8 Xctx.htm (Xctx.hfm▸cs.2));obtain ⟨xs,e5,a0,ax⟩:=w9 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) dm (cur:=cur) (ws:=ws) (ret:=ret);rw[e5] at h;have ch:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,e4,c0,Pi0,a1,hj⟩:=J9.ks (fun _ h=>h) ch hl.toZ0 b0.2
    have d0:(xs.map (fun e=>e.w.tt)).Nodup:=by
      have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← a0,BZ];rfl)
      rw[this];exact hs.rep.1
    have a2:∀ e∈xs,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a0▸mM he,rfl⟩,ax e he⟩;have c3:KS tm fm S (j+(k-k')) f0 e4 c0 Pi0:=⟨a1.own,a1.fk,a1.fp,a1.s1,a1.s2,a1.fq,a1.s3,fun x hx=>lTr (a1.lab x hx) (Nat.le_add_right _ _)⟩;refine D1 c3 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) d0 (fun e he=>b9.of_XOk c3 (a2 e he).1 (a2 e he).2) (fun x hx=>by obtain ⟨w,e6,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,ew,rfl⟩:=mP1 (a0.symm▸e6);exact ⟨e,ew,rfl⟩) (fun y v1 v2 c1 w1 hy cm hF=>?_) h;simp only[b8] at hF;rcases ee cb bs hl b1 with hlR|⟨k0,d,a,b,S1,rfl,ha,ey,ea,bh,c5⟩;{obtain ⟨c2,w2,e8⟩:=x2 (B6 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K s (k-1)) g (k-y) v.length v1 v2 z v xs c1 w1 _ hF;exact F9 Xctx hs b2 d2 a0 ax hk eb hlR b1 hy cm e8}
    · obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have f1:=D4 (y:=y) Xctx hs.rep.card b0 hk bh c5.toZ0 a2 (by rcases hy with rfl|⟨rfl,d1,e0⟩;exact lI rfl;exact lR ⟨rfl,by omega,e0⟩);have ef:v.length=k+1-y->v.length=k+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=fun ex=>(by rcases hy with rfl|⟨rfl,d1,_⟩;exact ⟨by omega,cm⟩;omega)
      have ec:v.length<k+1-y->k+1-y=k+1:=fun ex=>by rcases hy with rfl|⟨rfl,d1,_⟩<;>omega
      have c4:R a≠R b:=fun e=>bh.1 (bs a b ha e);have ca:hb FF (k5 (R a) (R b) d)=true:=gz _ (A5 (by omega) (fx a) (by omega) (fx b) c4);obtain ⟨z',r,c2,w2,k2,es,cx,cd⟩:=Q0 Xctx (B6 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K s k) hs b0 (by omega) rfl a0 ax f1 ef ec bh c5.toZ0 b2 ha ey ea ca hF;have eq:R (op d a b)=0:=(by by_contra e9;refine b1 k0 (by omega) (c5.toZ0.sol.mono le_rfl fun x hx=>?_);have hx':=bh.sub.2.2 hx;rcases fI1 hx' with rfl|hx';exact lI (lI e9);exact lI (lR hx'));exact ih k (k5 (R a) (R b) d+1) z' r S1 c2 w2 k2 es cx (fun w hw=>(cd w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,eq]) (b2 w)) k0 (by omega) (by omega) c5 (Y6 bh b1)
  {rw[h0] at h;exact bN h}
lemma N1 {K H2 ph2 k lb z:ℕ} {v:J WS} {S:I ℕ} {k' cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
   (c:let q:=fM tm fm
    P4 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K H2 ph2 k lb z v cur ws ret=true)
   (hs:G7 mz tm fm P k z v S) (hk:k'≤k) (a0:J9 Z0 mz tm k' S) :
   let q:=fM tm fm
   ∃ s y v1 v2 c1 w1,2≤v.length/\s.map XS.w=v/\(∀ a∈s,S3 tm fm S a) /\
    (y=0\/(y=1/\v.length+1=k+1/\∀ u,∃ a∈s,∃ b∈s,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true)) /\
    (∀ u,g8 v1 v2 u=false->∃ a∈s,∃ b∈s,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) /\
    x3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H2
     (L9 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K K (k-1)) g (k-y) v.length v1 v2 z v s
     (@rec (fun _=>ℕ->J ℕ->O) ret (A2 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 (J5 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v s ret) (beq ph2 1))
     c1 w1=true:=by
 intro q;unfold P4 at c;dsimp only at c;rw[b8,R2] at c;cases h0:ble v.length 1
 · rw[h0] at c;have bh:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have bs:∀ t f,TF tm fm t f->∃ w∈S,y8 w t f:=fun t f b1=>a0.1.cov b1.1 (c8 Xctx.htm (Xctx.hfm▸b1.2));obtain ⟨s,c3,r,ax⟩:=w9 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) bs (cur:=cur) (ws:=ws) (ret:=ret);rw[c3] at c;have b0:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,c2,c0,Pi0,m,hj⟩:=J9.ks (fun _ h=>h) b0 a0.1 a0.2
   have b2:(s.map (fun e=>e.w.tt)).Nodup:=by
    have:s.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← r,BZ];rfl)
    rw[this];exact hs.rep.1
   have a2:∀ e∈s,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,r▸mM he,rfl⟩,ax e he⟩;have a1:KS tm fm S (j+(k-k')) f0 c2 c0 Pi0:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact D1 a1 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) b2 (fun e he=>b9.of_XOk a1 (a2 e he).1 (a2 e he).2) (fun x hx=>by obtain ⟨w,c4,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,ca,rfl⟩:=mP1 (r.symm▸c4);exact ⟨e,ca,rfl⟩) (fun y v1 v2 c1 w1 hy c5 hF=>by simp only[b8] at hF;exact hno ⟨s,y,v1,v2,c1,w1,bh,r,ax,hy,c5,hF⟩) c
 {rw[h0] at c;exact bN c}
lemma Z7 {R:ℕ->ℕ} (fx:∀ x,R x≤MAXR) (ff:MAXR≤15) (ax:∀ x y,R x≠0->R x=R y->x=y) {K z:ℕ} {v:J WS} {S G:I ℕ} {M:J Shard} (ha:M≠[]) (ey:∀ k1∈n7,(∃ hG:G.Nonempty,k1=G.min' hG)->∃ p∈M,hb p.h1 k1=true/\beq p.ph2 1=true) (hd:∀ k1∈n7,∀ k2∈n7,k1<k2 -> (∃ hG:G.Nonempty,k1=G.min' hG/\∃ hh:(G.erase k1).Nonempty,k2=(G.erase k1).min' hh) -> ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true) (h:∀ p∈M,∃ cur ws ret,
     let c:=fM tm fm
     T9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h1 p.h2 p.ph2 z v cur ws ret=true)
   (hs:G7 mz tm fm P K z v S) (fc:∀ w∈v,w.r=R w.tt) (ef:∀ x∈S,R x≠0)
   {k':ℕ} (hk:k'≤K) (h6:r8 R mz tm k' S G)
   (ew:∀ q<k',¬ w7 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 set c:=fM tm fm;have e6:∀ x,R x≤15:=fun x=>lTr (fx x) ff;have hl:m3 Z0 mz tm k' S:=h6.toZ0;have ea:J9 Z0 mz tm k' S:=⟨hl,fun q hq g1=>ew q hq (g1.mono le_rfl (Q5 Set.subset_union_right))⟩
 have un:∀ p∈M,∃ xs y v1 v2 c1 w1 ret,2≤v.length/\xs.map XS.w=v/\(∀ a∈xs,S3 tm fm S a) /\ (y=0\/(y=1/\v.length+1=K+1/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true)) /\ (∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true) /\ x3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 p.h1
      (P4 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h2 p.ph2 (K-1)) g (K-y) v.length v1 v2 z v xs ret c1 w1=true:=by
   intro p hp;obtain ⟨cur,ws,ret,ch⟩:=h p hp;unfold T9 at ch;dsimp only at ch;rw[b8,R2] at ch;cases h0:ble v.length 1
   · rw[h0] at ch;have fa:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have jh:∀ t f,TF tm fm t f->∃ w∈S,y8 w t f:=fun t f hm=>hl.cov hm.1 (c8 Xctx.htm (Xctx.hfm▸hm.2));obtain ⟨xs,kc,a0,cc⟩:=w9 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) jh (cur:=cur) (ws:=ws) (ret:=ret);rw[kc] at ch;have h7:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,kb,c0,Pi0,e0,hj⟩:=J9.ks (fun _ h=>h) h7 hl ea.2
     have hu:(xs.map (fun e=>e.w.tt)).Nodup:=by
      have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← a0,BZ];rfl)
      rw[this];exact hs.rep.1
     have e4:∀ e∈xs,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a0▸mM he,rfl⟩,cc e he⟩;have es:KS tm fm S (j+(K-k')) f0 kb c0 Pi0:=⟨e0.own,e0.fk,e0.fp,e0.s1,e0.s2,e0.fq,e0.s3,fun x hx=>lTr (e0.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact D1 es Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) hu (fun e he=>b9.of_XOk es (e4 e he).1 (e4 e he).2) (fun x hx=>by obtain ⟨w,kd,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,km,rfl⟩:=mP1 (a0.symm▸kd);exact ⟨e,km,rfl⟩) (fun y v1 v2 c1 w1 hy g0 hF=>by simp only[b8] at hF;exact hno ⟨xs,y,v1,v2,c1,w1,ret,fa,a0,cc,hy,g0,hF⟩) ch
   {rw[h0] at ch;exact bN ch}
 by_cases ka:G=∅
 · cases h6.toR ka with
   | stop =>
     have ⟨p0,ke⟩:∃ p,p∈M:=(by cases M with|nil=>exact absurd rfl ha|cons p _=>exact ⟨p,by simp⟩);obtain ⟨_,_,_,_,_,_,_,fa,_,_,_,_,_⟩:=un p0 ke;have h1:({tm}:I ℕ).card=1:=(by simp)
     have:=hs.rep.card;omega
   | @bi k0 d a b U _ kq _ => rcases kq with ha0|hb0;exact ef a (by simp) ha0;exact ef b (by simp) hb0
 · have hG:G.Nonempty:=Finset.nonempty_iff_ne_empty.2 ka;obtain ⟨k0,d1,a1,b1,S1,rfl,jy,kp,ex,dm,b0⟩:=V0 e6 ax h6 ew hG;obtain ⟨K,rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have ht:R a1≠R b1:=fun e=>dm.1 (ax a1 b1 jy e);have cs:k5 (R a1) (R b1) d1∈n7:=A5 (by omega) (fx a1) (by omega) (fx b1) ht;have j4:R (op d1 a1 b1)=0:=(by by_contra gk;refine ew k0 (by omega) (b0.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (dm.sub.2.2 hx) with rfl|hx';exact lI (lI gk);exact lI (lR hx'));have cm:=Y6 dm ew;have c4:J9 Z0 mz tm k0 S1:=⟨b0.toZ0,fun q hq g1=>cm q hq (g1.mono le_rfl (Q5 Set.subset_union_right))⟩
   have step1:∀ p∈M,hb p.h1 (k5 (R a1) (R b1) d1)=true -> ∃ z1 r1 c1 w1 ret1,P4 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K (k5 (R a1) (R b1) d1+1) z1 r1 c1 w1 ret1=true /\
       G7 mz tm fm P K z1 r1 S1/\∀ w∈r1,w.r=R w.tt:=by
     intro p hp cx;obtain ⟨xs,y,v1,v2,c1,w1,ret,_,a0,cc,fr,g0,gc⟩:=un p hp;have e4:∀ e∈xs,e.w.tt∈S/\S3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a0▸mM he,rfl⟩,cc e he⟩;have kr:=D4 (y:=y) Xctx hs.rep.card ea hk dm b0.toZ0 e4 (by rcases fr with rfl|⟨rfl,e9,eq⟩;exact lI rfl;exact lR ⟨rfl,by omega,eq⟩);have kg:v.length=K+1-y->v.length=K+1/\∀ u,g8 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=fun h8=>(by rcases fr with rfl|⟨rfl,e9,_⟩;exact ⟨by omega,g0⟩;omega)
     have kf:v.length<K+1-y->K+1-y=K+1:=fun h8=>by rcases fr with rfl|⟨rfl,e9,_⟩<;>omega
     obtain ⟨z1,r1,c2,w2,k2,kk,s,h4⟩:=Q0 Xctx (U0 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K) hs ea (by omega) rfl a0 cc kr kg kf dm b0.toZ0 fc jy kp (Nat.zero_le _) cx gc;exact ⟨z1,r1,c2,w2,k2,kk,s,fun w hw=>(h4 w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,j4]) (fc w)⟩
   by_cases fn:G.erase (G.min' hG)=∅;{obtain ⟨p,g2,cx,ec⟩:=ey _ cs ⟨hG,ex⟩;obtain ⟨z1,r1,c1,w1,ret1,e8,s,ca⟩:=step1 p g2 cx;obtain ⟨xs1,y1,v1',v2',c2,w2,h5,c5,bh,cb,e7,bs⟩:=N1 Xctx e8 s (by omega) c4;obtain ⟨c3,w3,f2⟩:=x2 (B6 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) (K+1) (K-1)) g (K-y1) r1.length v1' v2' z1 r1 xs1 c2 w2 _ bs;rw[ec] at f2;exact F9 Xctx s ca h5 c5 bh (by omega) (by omega) (b0.toR fn) cm cb e7 f2}
   · have f1:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 fn;obtain ⟨k1,d2,a2,b2,S2,rfl,js,kn,kh,d0,e5⟩:=V0 e6 ax b0 cm f1;have e3:k5 (R a1) (R b1) d1<k5 (R a2) (R b2) d2:=(by have f3:=Finset.min'_mem _ f1;rw[CM] at f3;have:=min'_le G _ f3.2;omega);have hr:R a2≠R b2:=fun e=>d0.1 (ax a2 b2 js e);have eb:k5 (R a2) (R b2) d2∈n7:=A5 (by omega) (fx a2) (by omega) (fx b2) hr;obtain ⟨K',rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have j3:R (op d2 a2 b2)=0:=(by by_contra gk;refine cm k1 (by omega) (e5.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (d0.sub.2.2 hx) with rfl|hx';exact lI (lI gk);exact lI (lR hx'));have hv:=Y6 d0 cm;have hz:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' f1),k5 (R a2) (R b2) d2+1≤g:=fun g hg=>(by rw[CM] at hg;have:=min'_le _ g hg.2;omega);have cd:∃ hG:G.Nonempty,k5 (R a1) (R b1) d1=G.min' hG /\ ∃ hh:(G.erase (k5 (R a1) (R b1) d1)).Nonempty,k5 (R a2) (R b2) d2=(G.erase (k5 (R a1) (R b1) d1)).min' hh:=⟨hG,ex,ex▸f1,by rw[kh];congr 1;exact congrArg G.erase ex.symm⟩;obtain ⟨p,g2,cx,ec⟩:=hd _ cs _ eb e3 cd;obtain ⟨z1,r1,c1,w1,ret1,e8,s,ca⟩:=step1 p g2 cx;obtain ⟨xs1,y1,v1',v2',c2,w2,_,c5,bh,cb,e7,bs⟩:=N1 Xctx e8 s (by omega) c4;have ft:∀ e∈xs1,e.w.tt∈S1/\S3 tm fm S1 e:=fun e he=>⟨s.rep.mem.2 ⟨e.w,c5▸mM he,rfl⟩,bh e he⟩;have jz:=D4 (k:=K'+1) (y:=y1) Xctx s.rep.card c4 (by omega) d0 e5.toZ0 ft (by rcases cb with rfl|⟨rfl,e9,eq⟩;exact lI rfl;exact lR ⟨rfl,by omega,eq⟩);have j2:r1.length=K'+1-y1->r1.length=K'+1/\∀ u,g8 v1' v2' u=false->∃ a∈xs1,∃ b∈xs1,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\x4 a b=true:=fun h8=>(by rcases cb with rfl|⟨rfl,e9,_⟩;exact ⟨by omega,e7⟩;omega)
     have j1:r1.length<K'+1-y1->K'+1-y1=K'+1:=fun h8=>by rcases cb with rfl|⟨rfl,e9,_⟩<;>omega
     obtain ⟨z2,r2,c3,w3,k3,kj,hn,gs⟩:=Q0 Xctx (B6 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K'+2) (K'+2) K') s c4 (by omega) rfl c5 bh jz j2 j1 d0 e5.toZ0 ca js kn (by omega) ec bs;exact ar Xctx fx ff ax (K'+2) K' (k5 (R a2) (R b2) d2+1) z2 r2 S2 c3 w3 k3 kj hn (fun w hw=>(gs w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,j3]) (ca w)) k1 (by omega) (by omega) (e5.toLiveL hz) hv
end SoundSearch
lemma F5 (L:J ℕ) (m s k:ℕ):n4 L m s k=0\/(k≤n4 L m s k/\n4 L m s k<k+L.length):=by
 induction L generalizing k with
 | nil => simp[n4]
 | cons w ws ih => unfold n4;cases beq (land w m) s;{simp only[AG,CC];rcases ih (k+1) with h|⟨h1,h2⟩;{exact lI h};{exact lR ⟨by omega,by omega⟩}};{simp only[AH,CC];exact lR ⟨le_rfl,by omega⟩}
lemma bq (L:J ℕ) (m:ℕ):∀ {s s' k:ℕ},1≤k->n4 L m s k≠0->n4 L m s k=n4 L m s' k->s=s':=by
 induction L with
 | nil => intro s s' k _ h1;simp[n4] at h1
 | cons w ws ih =>
  intro s s' k q h1 c;unfold n4 at h1 c;cases j:beq (land w m) s<;>cases h:beq (land w m) s'<;>simp only[j,h,AH,AG] at h1 c
  {exact ih (by omega) h1 c};{rcases F5 ws m s (k+1) with e|⟨hb,_⟩;exact absurd e h1;omega};{rcases F5 ws m s' (k+1) with e|⟨hb,_⟩;rw[c] at h1;exact absurd e h1;omega};{exact (qE j).symm.trans (qE h)}
lemma bn (L:J ℕ) (m s:ℕ):∀ {k:ℕ},1≤k->(∃ w∈L,w&&&m=s)->n4 L m s k≠0:=by
 induction L with
 | nil => rintro k _ ⟨w,h,_⟩;simp at h
 | cons w ws ih => intro k hk ⟨w',hw',c⟩;unfold n4;cases e:beq (land w m) s;{simp only[AG];refine ih (by omega) ⟨w',?_,c⟩;rcases mC1 hw' with rfl|hw';{rw[nl,c,AS] at e;simp at e};{exact hw'}};{simp only[AH];omega}
lemma bp (L:J ℕ) (m s:ℕ):∀ {k:ℕ},n4 L m s k≠0->∃ w∈L,w&&&m=s:=by
 induction L with
 | nil => intro k h;simp[n4] at h
 | cons w ws ih =>
  intro k h;unfold n4 at h;cases e:beq (land w m) s<;>simp only[e,AH,AG] at h
  {obtain ⟨w',c,j⟩:=ih h;exact ⟨w',by simp[c],j⟩};{exact ⟨w,by simp,qE e⟩}
lemma dw:rankP.length=MAXR:=by decide
lemma S8:∀ x,x∈rankP ↔ x∈rawP:=by have h1:∀ x∈rankP,x∈rawP:=(by decide);have h2:∀ x∈rawP,x∈rankP:=(by decide);exact fun x=>⟨h1 x,h2 x⟩
lemma W3 (m s:ℕ):v6 m s≤MAXR:=by rcases F5 rankP m s 1 with h|⟨_,h⟩;{change v6 m s=0 at h;omega};{have c:rankP.length=MAXR:=dw;change v6 m s<1+rankP.length at h;omega}
lemma en (m x y:ℕ) (c:v6 m x≠0) (e:v6 m x=v6 m y):x=y:=bq rankP m (by omega) c e
lemma L0 (m s:ℕ):v6 m s≠0 ↔ ∃ w∈rawP,w&&&m=s:=by constructor;{intro h;obtain ⟨w,c,e⟩:=bp rankP m s h;exact ⟨w,(S8 w).1 c,e⟩};{rintro ⟨w,c,e⟩;exact bn rankP m s (by omega) ⟨w,(S8 w).2 c,e⟩}
lemma gm {tm fm:ℕ} (c:tm<2^NCELLS) (e:fm<2^NCELLS) (P:J ℕ) (mz s:ℕ) :
   gw tm fm P (dx (a3 tm) (a3 fm) (a7 (a3 tm) (a3 fm) P 1) mz fm s):=by
 refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
 · change gq P.length (p9 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1));rw[J6]
   exact dq fun j _=>by cases (_||_)<;>simp[y4]
 {intro j m h;change (p9 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1)).testBit (4*j)=true at h;rw[J6,A0 m,AF] at h;rcases h with h1|h2;{rw[r3 c] at h1;exact lI h1};{change beq (land (a4 (a3 fm) (fm^^^(s&&&fm))) (a4 (a3 fm) (P.getD j 0))) 0=true at h2;rw[u9 e] at h2;exact lR h2}}
lemma dg (o w:WS) (t:J WS) :
  J8 o (w :: t)=bif ble w.tt o.tt then (bif beq o.tt w.tt then w :: t else o :: w :: t) else w :: J8 o t:=by
 change @rec (fun _=>J WS) (w :: J8 o t) (@rec (fun _=>J WS) (o :: w :: t) (w :: t) (beq o.tt w.tt)) (ble w.tt o.tt)=_;cases ble w.tt o.tt<;>cases beq o.tt w.tt<;>rfl
def jq (v:J WS):Prop:=v.Pairwise (fun a b=>b.tt<a.tt)
lemma df {o:WS} {v:J WS} (c:jq v):jq (J8 o v)/\(∀ w∈J8 o v,w=o\/w∈v) /\
  (∃ w∈J8 o v,w.tt=o.tt)/\∀ w∈v,w∈J8 o v:=by
 induction v with
 | nil => exact ⟨List.pairwise_singleton _ _,by simp[J8],⟨o,by simp[J8],rfl⟩,by simp⟩
 | cons x t ih =>
  have j:=List.pairwise_cons.1 c;obtain ⟨i1,i2,i3,i4⟩:=ih j.2;rw[dg]
  cases h1:ble x.tt o.tt with
  | true =>
   have r:=bL h1
   cases h2:beq o.tt x.tt with
   | true => exact ⟨c,fun w hw => lR hw,⟨x,by simp,(qE h2).symm⟩,fun w hw => hw⟩
   | false =>
    have q:o.tt≠x.tt:=fun e=>by rw[e,AS] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,c⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩;rcases mC1 hw with rfl|hw;omega;have:=j.1 w hw;omega
  | false =>
   have m:o.tt<x.tt:=(by by_contra hc;rw[bT (by omega)] at h1;simp at h1)
   refine ⟨List.pairwise_cons.2 ⟨fun w hw=>(i2 w hw).elim (fun e=>e▸m) (j.1 w),i1⟩,
    fun w hw=>by simp only[AG,BK] at hw ⊢;rcases hw with rfl|hw;simp;rcases i2 w hw with h|h<;>simp[h],
    by obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp[hw],e⟩,
    fun w hw=>by simp only[AG,BK] at hw ⊢;rcases hw with rfl|hw;simp;exact lR (i4 w hw)⟩
lemma ej (c j:J ℕ) (Pc:J K2) (mz tm fm:ℕ) (L:J ℕ) : jq (Z4 c j Pc mz tm fm L) /\ (∀ w∈Z4 c j Pc mz tm fm L,∃ x∈L,w=dx c j Pc mz fm (x&&&mz)) /\
  ∀ x∈L,(x&&&mz)&&&tm≠0->(x&&&mz)&&&fm≠fm->∃ w∈Z4 c j Pc mz tm fm L,w.tt=x&&&mz:=by
 induction L with
 | nil => exact ⟨List.Pairwise.nil,by simp[Z4],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:Z4 c j Pc mz tm fm (y :: L) = bif beq (land (land y mz) tm) 0 then Z4 c j Pc mz tm fm L else bif beq (land (land y mz) fm) fm then Z4 c j Pc mz tm fm L
    else J8 (dx c j Pc mz fm (land y mz)) (Z4 c j Pc mz tm fm L):=by
   change @rec (fun _=>J WS)
    (@rec (fun _=>J WS) (J8 _ _) _ (beq (land (land y mz) fm) fm))
    _ (beq (land (land y mz) tm) 0)=_
   cases beq (land (land y mz) tm) 0<;>cases beq (land (land y mz) fm) fm<;>rfl
  have old:∀ w∈Z4 c j Pc mz tm fm L,∃ x∈y :: L,w=dx c j Pc mz fm (x&&&mz):=fun w m=>(by obtain ⟨x,hx,e'⟩:=i2 w m;exact ⟨x,by simp[hx],e'⟩);rw[e]
  cases h1:beq (land (land y mz) tm) 0 with
  | true => refine ⟨i1,old,fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE h1) h2};{exact i3 x hx h2 h3}
  | false =>
   cases q:beq (land (land y mz) fm) fm with
   | true => refine ⟨i1,old,fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE q) h3};{exact i3 x hx h2 h3}
   | false => obtain ⟨s,r,j3,j4⟩:=df (o:=dx c j Pc mz fm (land y mz)) i1;refine ⟨s,fun w m=>(r w m).elim (fun h=>⟨y,by simp,h⟩) (old w),fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact j3};{obtain ⟨w,m,e'⟩:=i3 x hx h2 h3;exact ⟨w,j4 w m,e'⟩}
lemma J9.no_domCst_self {mz tm fm:ℕ} (m:tm=T&&&mz) (q:fm=mz^^^tm) (fz:tm≠0) (ax:tm≠mz) : ∀ {k:ℕ} {S:I ℕ},(∀ y∈S,y&&&mz=y)->J9 Z0 mz tm k S ->
   ∀ x∈S,x&&&tm≠0/\x&&&fm≠fm:=by
 have e:tm&&&mz=tm:=(by rw[m,AQ,AR]);have j:fm&&&mz=fm:=(by apply tE;intro i;rw[q,m,AA,AC,AA];cases mz.testBit i<;>cases T.testBit i<;>rfl)
 intro k S c ⟨hl,hm⟩
 induction hl with
 | stop =>
  intro x hx;rw[Finset.mem_singleton] at hx;rw[hx];refine ⟨by rwa[AR],fun h1=>ax ?_⟩;have a0:tm&&&fm=0:=(by apply tE;intro i;rw[q,m,AA,AA,AC,AA,AD];cases mz.testBit i<;>cases T.testBit i<;>rfl)
  rw[a0] at h1;apply tE;intro i;have h0:=congrArg (fun v=>v.testBit i) h1.symm;rw[q,m,AC,AA,AD] at h0;rw[m,AA];revert h0;cases mz.testBit i<;>cases T.testBit i<;>decide
 | @bi k d a b U a2 a1 hl ih => have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨a2,U,rfl,rfl,a1⟩;have w:∀ y∈insert (op d a b) U,y&&&mz=y:=fun y hy=>(by rcases fI1 hy with rfl|hy;{rw[F7,c a (by simp),c b (by simp)]};{exact c y (by simp[hy])});have h:∀ z,(z=a\/z=b)->¬ n9 tm fm mz z:=(by intro z hz s;have r:∃ u∈C mz ((insert a (insert b U):I ℕ):Set ℕ),W6 tm fm u (op d a b):=(by have t:C mz (Im mz (insert a (insert b U))) ⊆ C mz ((insert a (insert b U):I ℕ):Set ℕ):=(by rintro u (⟨y,hy,rfl⟩|hu);{refine lI ?_;rw[mem_coe] at hy ⊢;change y&&&mz∈insert a (insert b U);rw[c y hy];exact hy};{exact lR hu});rcases hz with hza|hzb;{rw[hza] at s;obtain ⟨u,hu,hd⟩:=m6 (S:=insert a (insert b U)) (b:=b) d m q (Nat.and_self mz) s (by simp);rw[e,j,F7,c a (by simp),c b (by simp)] at hd;exact ⟨u,t hu,hd⟩};{rw[hzb] at s;obtain ⟨u,hu,hd⟩:=m6 (S:=insert a (insert b U)) (b:=a) d m q (Nat.and_self mz) s (by simp);rw[t6,e,j,F7,c a (by simp),c b (by simp)] at hd;exact ⟨u,t hu,hd⟩});obtain ⟨u,hu,hd⟩:=r;exact hb.no_dom m q c hl hm hu hd);intro x hx;rcases fI1 hx with hxa|hx;{rw[hxa];exact ⟨fun h0=>h a (lI rfl) (lI (e.symm▸h0)),fun h1=>h a (lI rfl) (lR (j.symm▸h1))⟩};{rcases fI1 hx with hxb|hx;{rw[hxb];exact ⟨fun h0=>h b (lR rfl) (lI (e.symm▸h0)),fun h1=>h b (lR rfl) (lR (j.symm▸h1))⟩};{exact ih w (hb.min hl hm).2 x (by simp[hx])}}
lemma az {L:J ℕ} {mz tm:ℕ} (h:F6 L mz tm=false):∀ w∈L,w&&&mz≠tm:=by
 induction L with
 | nil => simp
 | cons a t ih => change (@rec (fun _=>O) (F6 t mz tm) true (beq (land a mz) tm))=false at h;rw[bR] at h;intro w hw;rcases mC1 hw with rfl|hw;{intro c;rw[nl,c,AS] at h;simp at h};{refine ih ?_ w hw;revert h;cases beq (land a mz) tm<;>simp}
lemma cq {L:J ℕ} {mz tm:ℕ} (h:F6 L mz tm=true):∃ w∈L,w&&&mz=tm:=by
 induction L with
 | nil => simp[F6] at h
 | cons a t ih => change (@rec (fun _=>O) (F6 t mz tm) true (beq (land a mz) tm))=true at h;rw[bR] at h;cases c:beq (land a mz) tm;{rw[c,AG] at h;obtain ⟨w,e,j⟩:=ih h;exact ⟨w,by simp[e],j⟩};{exact ⟨a,by simp,qE c⟩}
def WZ (m:ℕ):Set ℕ:=(fun w=>w&&&m) '' {w|w∈rawP}
def Imp (m L:ℕ):Prop:=T&&&m≠0/\T&&&m≠m/\∀ q<L,¬ w7 Z0 m (T&&&m) q (C m (WZ m))
lemma w7.project {m n tg q:ℕ} {S:Set ℕ} (c:n&&&m=n) (h:w7 Z0 m tg q (C m S)) :
  w7 Z0 n (tg&&&n) q (C n ((fun x=>x&&&n) '' S)):=by
 have sub_C_img:∀ {A:Set ℕ} {x:ℕ},x∈C m A->x&&&n∈C n ((fun y=>y&&&n) '' A):=(by intro A x hx;rcases hx with hx|(rfl|rfl);{exact lI ⟨x,hx,rfl⟩};{simp[C]};{rw[Nat.and_comm,c];simp[C]})
 have aux:∀ {q:ℕ} {U:Set ℕ},w7 Z0 m tg q U->w7 Z0 n (tg&&&n) q ((fun x=>x&&&n) '' U):=by
  intro q U e;induction e with
  | done h => exact .done ⟨tg,h,rfl⟩
  | @bi q U d a b j hb _ _ ih => refine .bi (d:=d) ⟨a,j,rfl⟩ ⟨b,hb,rfl⟩ (V3 _ _ _) (ih.mono le_rfl ?_);rintro y ⟨x,hx,rfl⟩;rcases Set.mem_insert_iff.1 hx with rfl|hx;{dsimp only;rw[F7];exact lI rfl};{exact lR ⟨x,hx,rfl⟩}
 exact (aux h).mono le_rfl (by rintro y ⟨x,hx,rfl⟩;exact sub_C_img hx)
lemma imp_inherit {m m' L:ℕ} (c:m'&&&m=m') (z:T&&&m≠0) (h1:T&&&m≠m) (s:Imp m' L):Imp m L:=by refine ⟨z,h1,fun q r j=>?_⟩;have h:=j.project c;have v:(T&&&m)&&&m'=T&&&m':=(by rw[AQ,Nat.and_comm m m',c]);have t:(fun x=>x&&&m') '' WZ m=WZ m':=(by ext y;simp only[Set.mem_image,WZ,Set.mem_ofPred_eq];constructor;{rintro ⟨_,⟨w,e,rfl⟩,rfl⟩;exact ⟨w,e,by rw[AQ,Nat.and_comm m m',c]⟩};{rintro ⟨w,e,rfl⟩;exact ⟨w&&&m,⟨w,e,rfl⟩,by rw[AQ,Nat.and_comm m m',c]⟩});rw[v,t] at h;exact s.2.2 q r h
def permNat (σ:ℕ->ℕ) (x:ℕ):ℕ:=(range NCELLS).foldl (fun c i=>if x.testBit i then c|||(1<<<σ i) else c) 0
lemma A1 (σ:ℕ->ℕ) (x:ℕ) : ∀ (L:J ℕ) (j k:ℕ), (L.foldl (fun j i=>if x.testBit i then j|||(1<<<σ i) else j) j).testBit k=true ↔
  j.testBit k=true\/∃ i∈L,x.testBit i=true/\σ i=k:=by
 intro L;induction L with
 | nil => intro j k;simp
 | cons a rest ih => intro j k;simp only[List.foldl_cons,ih];by_cases m:x.testBit a=true;{rw[iL m,AB,AF,n0];constructor;{rintro ((h|h)|⟨i,hi,c,e⟩);{exact lI h};{exact lR ⟨a,by simp,m,(of_decide_eq_true h).symm⟩};{exact lR ⟨i,by simp[hi],c,e⟩}};{rintro (h|⟨i,hi,c,e⟩);{exact lI (lI h)};{rcases mC1 hi with rfl|hi;exact lI (lR (by simp[e]));exact lR ⟨i,hi,c,e⟩}}};{rw[iR m];constructor;{rintro (h|⟨i,hi,c,e⟩);exact lI h;exact lR ⟨i,by simp[hi],c,e⟩};{rintro (h|⟨i,hi,c,e⟩);exact lI h;rcases mC1 hi with rfl|hi;exact absurd c m;exact lR ⟨i,hi,c,e⟩}}
lemma m5 {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i) (x k:ℕ) :
   (permNat σ x).testBit k=if k<NCELLS then x.testBit (σ k) else false:=by
 by_cases h:k<NCELLS
 · rw[iL h]
   cases r:x.testBit (σ k) with
   | true => exact (A1 σ x (range NCELLS) 0 k).2 (lR ⟨σ k,List.mem_range.2 (hσ_lt k h),r,hσ_inv k h⟩)
   | false =>
    cases j:(permNat σ x).testBit k with
    | false => rfl
    | true =>
      rcases (A1 σ x (range NCELLS) 0 k).1 j with h0|⟨i,m,c,e⟩;{simp at h0}
      · have q:i=σ k:=by rw[← e,hσ_inv i (List.mem_range.1 m)]
        rw[q,r] at c;simp at c
 · rw[iR h]
   cases j:(permNat σ x).testBit k with
   | false => rfl
   | true =>
    rcases (A1 σ x (range NCELLS) 0 k).1 j with h0|⟨i,m,_,e⟩;{simp at h0}
    · have:=hσ_lt i (List.mem_range.1 m);omega
lemma B3 {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i)
  {x:ℕ} (e:x<2^NCELLS):permNat σ (permNat σ x)=x:=by
 apply tE;intro k;rw[m5 hσ_lt hσ_inv];by_cases c:k<NCELLS;{rw[iL c,m5 hσ_lt hσ_inv,iL (hσ_lt k c),hσ_inv k c]};{rw[iR c];exact (nLT (lTL e (nPL (by omega) (by omega)))).symm}
lemma br {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i)
  {x y:ℕ} (h:x<2^NCELLS) (e:y<2^NCELLS) (c:permNat σ x=permNat σ y):x=y:=by
 have:=congrArg (permNat σ) c;rwa[B3 hσ_lt hσ_inv h,B3 hσ_lt hσ_inv e] at this
lemma Q6 {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i):permNat σ 0=0:=by apply tE;intro k;rw[m5 hσ_lt hσ_inv];split_ifs<;>simp
lemma E9 {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i) (x y:ℕ) :
  permNat σ (x&&&y)=permNat σ x&&&permNat σ y:=by
 apply tE;intro k;rw[AA,m5 hσ_lt hσ_inv,m5 hσ_lt hσ_inv,m5 hσ_lt hσ_inv];by_cases c:k<NCELLS<;>simp[c,AA]
lemma da {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i) (x y:ℕ) :
  permNat σ (x|||y)=permNat σ x|||permNat σ y:=by
 apply tE;intro k;rw[AB,m5 hσ_lt hσ_inv,m5 hσ_lt hσ_inv,m5 hσ_lt hσ_inv];by_cases c:k<NCELLS<;>simp[c,AB]
lemma X5 {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i) (d:O) (x y:ℕ) :
  permNat σ (op d x y)=op d (permNat σ x) (permNat σ y):=by
 cases d;exact E9 hσ_lt hσ_inv x y;exact da hσ_lt hσ_inv x y
lemma w7.perm {σ:ℕ->ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i)
  {m m' tg q:ℕ} {U:Set ℕ} (h:w7 Z0 m tg q U):w7 Z0 m' (permNat σ tg) q ((permNat σ) '' U):=by
 induction h with
 | done c => exact .done ⟨tg,c,rfl⟩
 | @bi q U d a b e hb _ _ ih => refine .bi (d:=d) ⟨a,e,rfl⟩ ⟨b,hb,rfl⟩ (V3 _ _ _) (ih.mono le_rfl ?_);rintro y ⟨x,hx,rfl⟩;rcases Set.mem_insert_iff.1 hx with rfl|hx;{rw[X5 hσ_lt hσ_inv];exact lI rfl};{exact lR ⟨x,hx,rfl⟩}
theorem imp_sym {σ:ℕ->ℕ} {mz mz' L:ℕ} (hσ_lt:∀ i:Fin NCELLS,σ i.val<NCELLS) (hσ_inv:∀ i:Fin NCELLS,σ (σ i.val)=i.val) (z:mz<2^NCELLS) (a2:mz'<2^NCELLS) (a0:permNat σ mz=mz') (a1:permNat σ (T&&&mz)=T&&&mz')
  (v:∀ w∈rawP,permNat σ w∈rawP) (hi:Imp mz L):Imp mz' L:=by
 have r:∀ i<NCELLS,σ i<NCELLS:=fun i h=>hσ_lt ⟨i,h⟩;have c:∀ i<NCELLS,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩;have e:permNat σ mz'=mz:=(by rw[← a0,B3 r c z]);have j:permNat σ (T&&&mz')=T&&&mz:=(by rw[← a1,B3 r c (lLT Nat.and_le_right z)]);refine ⟨fun h0=>hi.1 (by rw[← j,h0,Q6 r c]),fun h1=>hi.2.1 (by rw[← j,h1,e]),fun q hq t=>?_⟩;have s:=t.perm (m':=mz) r c;rw[j] at s;refine hi.2.2 q hq (s.mono le_rfl ?_);rintro y ⟨x,hx,rfl⟩;rcases hx with ⟨w,hw,rfl⟩|(rfl|rfl);{rw[E9 r c,e];exact lI ⟨permNat σ w,v w hw,rfl⟩};{rw[Q6 r c];exact lR (lI rfl)};{rw[e];exact lR (lR rfl)}
lemma K7 {π:ℕ->ℕ} {ra rb:ℕ} {d:O} (h:ra≤12) (hb:rb≤12) :
  symKey π (k5 ra rb d)=k5 (π ra) (π rb) d:=by
 have aux:∀ {x y:ℕ},x≤y->y≤12->symKey π (x*32+y*2+(bif d then 1 else 0))=k5 (π x) (π y) d:=by
  intro x y _ hy;unfold symKey;cases d<;>simp only[AG,AH]
  {rw[show (x*32+y*2+0)/32=x by omega,show ((x*32+y*2+0) %32)/2=y by omega,show (x*32+y*2+0) %2=0 by omega];rfl};{rw[show (x*32+y*2+1)/32=x by omega,show ((x*32+y*2+1) %32)/2=y by omega,show (x*32+y*2+1) %2=1 by omega];rfl}
 unfold k5;cases c:ble ra rb with
 | true => simp only[AH];exact aux (bL c) hb
 | false => have e:rb<ra:=(by by_contra hc;rw[bT (by omega)] at c;simp at c);simp only[AG];exact (aux (by omega) h).trans (G3 (π rb) (π ra) d)
lemma r8.perm {σ π:ℕ->ℕ} {mz tm:ℕ} (hσ_lt:∀ i<NCELLS,σ i<NCELLS) (hσ_inv:∀ i<NCELLS,σ (σ i)=i) (a0:mz<2^NCELLS) (s:permNat σ tm=tm) (fx:∀ x,v6 mz x≤12) (hπ0:π 0=0) (hπ_inv:∀ i≤12,π (π i)=i) (hσR:∀ x,x&&&mz=x->v6 mz (permNat σ x)=π (v6 mz x)) : ∀ {k:ℕ} {S G:I ℕ},(∀ x∈S,x&&&mz=x) ->
  r8 (v6 mz) mz tm k S G->r8 (v6 mz) mz tm k (S.image (permNat σ)) (G.image (symKey π)):=by
 classical
 have j:∀ {x:ℕ},x&&&mz=x->x<2^NCELLS:=fun hx=>lLT (by rw[← hx];exact Nat.and_le_right) a0;have hπ_ne0:∀ {i:ℕ},i≤12->(π i≠0 ↔ i≠0):=fun {i} hi=>⟨fun h e=>h (e▸hπ0),fun h e=>h (by rw[← hπ_inv i hi,e,hπ0])⟩
 intro k S G hS hl;induction hl with
 | stop => simp only[Finset.image_singleton,Finset.image_empty,s];exact .stop
 | @bi k d a b U G' hab hl ih => have r:=hS a (by simp);have q:=hS b (by simp);have a1:∀ x∈insert (op d a b) U,x&&&mz=x:=fun x hx=>(by rcases fI1 hx with rfl|hx;rw[F7,r,q];exact hS x (by simp[hx]));have ih':=ih a1;have t:permNat σ a≠permNat σ b:=fun e=>hab (br hσ_lt hσ_inv (j r) (j q) e);have c:=r8.bi (d:=d) (a:=permNat σ a) (b:=permNat σ b) (U:=U.image (permNat σ)) t (by rwa[← X5 hσ_lt hσ_inv,← CN]);rw[CN,CN];have w:=hσR a r;have v:=hσR b q;have m:(v6 mz (permNat σ a)≠0/\v6 mz (permNat σ b)≠0) ↔ (v6 mz a≠0/\v6 mz b≠0):=(by rw[w,v,hπ_ne0 (fx a),hπ_ne0 (fx b)]);by_cases z:v6 mz a≠0/\v6 mz b≠0;{rw[iL (m.2 z)] at c;rw[iL z,CN,K7 (fx a) (fx b),← w,← v];exact c};{rw[iR (fun h=>z (m.1 h))] at c;rw[iR z];exact c}
lemma W0 (g K:ℕ) (xs:J XS) : ∀ n z (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀ s a0,g4 (h s a0)) ->
    g4 (j7 g K xs n z h):=by
 induction xs with
 | nil =>
  intro n z h v cur ws ret j;change @rec (fun _=>O) (ret cur ws) (h z [] cur ws ret) (ble 2 n)=true at j;cases hb:ble 2 n<;>simp only[hb] at j
  {exact ⟨cur,ws,j⟩};{exact v z [] cur ws ret j}
 | cons e t ih =>
  intro n z h v cur ws ret j
  have q:∀ c w,(@rec (fun _=>O) (ret c w) (j7 g K t n z h c w ret) (beq e.x 0))=true->∃ c' w',ret c' w'=true:=fun c w h1=>by
    cases hx:beq e.x 0<;>simp only[hx] at h1
    {exact ⟨c,w,h1⟩};{exact ih n z h v c w ret h1}
  have m:j7 g K (e :: t) n z h cur ws ret = y7 e g K n z (j7 g K t) h (fun c w=>@rec (fun _=>O) (ret c w) (j7 g K t n z h c w ret) (beq e.x 0)) cur ws:=rfl;rw[m] at j;unfold y7 at j;cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at j
  {exact q cur ws j}
  · cases h2:beq (land (Nat.sub z e.w.c) g) g<;>simp only[h2] at j
    {exact q cur ws j};{obtain ⟨c1,w1,h3⟩:=ih (Nat.succ n) _ (fun s r=>h s (e.w :: r)) (fun s r=>v s (e.w :: r)) cur ws _ j;exact q c1 w1 h3}
lemma T5 {tm fm g K:ℕ} {P:J ℕ} (hg:g=pk P.length (fun _=>8)) : ∀ (xs:J XS) (n:ℕ) (b:ℕ->ℕ) (m:J WS) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (_:∀ z0 m,g4 (h z0 m)) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O), (∀ e∈xs,gw tm fm P e.w)->(∀ j<P.length,b j≤7) -> j7 g K xs n (pk P.length (fun j=>8+b j-cnt m j)) h cur ws ret=true -> ∀ r:J WS,r.Sublist (xs.map XS.w)->(∀ e∈xs,e.x≠0->e.w∈r) -> (xs.map (fun e=>e.w.tt)).Nodup->2≤n+r.length->n+r.length≤K+1 -> (∀ j<P.length,cnt m j+cnt r j≤b j) ->
   ∃ c1 v k1,h (pk P.length (fun j=>8+b j-(cnt m j+cnt r j))) r c1 v k1=true:=by
 intro xs;induction xs with
 | nil => intro n b m h _ cur ws ret _ _ s r hr _ _ h2 _ _;rcases List.sublist_nil.1 hr with rfl;change @rec (fun _=>O) (ret cur ws) (h _ [] cur ws ret) (ble 2 n)=true at s;rw[bT (by simpa using h2)] at s;exact ⟨cur,ws,ret,by simpa[cnt] using s⟩
 | cons e t ih =>
  intro n b m h c0 cur ws ret b0 hb s r hr a1 a0 h2 hK q;rw[BM,BU] at a0;have cb:=b0 e (by simp);have c4:∀ u∈t,gw tm fm P u.w:=fun u hu=>b0 u (by simp[hu]);have bh:j7 g K (e :: t) n (pk P.length (fun j=>8+b j-cnt m j)) h cur ws ret = y7 e g K n (pk P.length (fun j=>8+b j-cnt m j)) (j7 g K t) h (fun c w=>@rec (fun _=>O) (ret c w) (j7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c w ret) (beq e.x 0)) cur ws:=rfl;rw[bh] at s;unfold y7 at s
  cases hr with
  | cons _ hr' =>
   have z:e.w∉r:=fun hm=>(by obtain ⟨u,hu,ch⟩:=mP1 (hr'.subset hm);exact a0.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt ch⟩));have c5:e.x=0:=(by by_contra cc;exact z (a1 e (by simp) cc))
   have bs:∃ c1 v,j7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c1 v ret=true:=by
    have c2:∀ c w,(@rec (fun _=>O) (ret c w) (j7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c w ret) (beq e.x 0))=true->∃ c1 v,j7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c1 v ret=true:=fun c w h1=>by rw[c5] at h1;exact ⟨c,w,h1⟩
    cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at s
    {exact c2 cur ws s}
    · cases cs:beq (land (Nat.sub (pk P.length (fun j=>8+b j-cnt m j)) e.w.c) g) g<;>simp only[cs] at s
      {exact c2 cur ws s};{obtain ⟨c1,v,h3⟩:=W0 g K t (Nat.succ n) _ (fun z0 r=>h z0 (e.w :: r)) (fun z0 r=>c0 z0 (e.w :: r)) cur ws _ s;exact c2 c1 v h3}
   obtain ⟨c1,v,ax⟩:=bs;exact ih n b m h c0 c1 v ret c4 hb ax r hr' (fun u hu b2=>a1 u (by simp[hu]) b2) a0.2 h2 hK q
  | cons_cons _ hr' =>
   rename_i r';rw[bT (by simp at hK;omega),b8] at s
   have a2:Nat.sub (pk P.length (fun j=>8+b j-cnt m j)) e.w.c=pk P.length (fun j=>8+b j-cnt (e.w :: m) j):=by
    change pk P.length (fun j=>8+b j-cnt m j)-e.w.c=_;rw[ck cb,X4 (fun j hj=>by have hc:=q j hj;simp only[s9] at hc;omega)]
    exact B2 fun j hj=>by have hc:=q j hj;simp only[s9] at hc ⊢;omega
   have cd:beq (land (pk P.length (fun j=>8+b j-cnt (e.w :: m) j)) g) g=true:=(by rw[nl,AT,hg,L2 (fun j hj=>by have:=hb j hj;omega)];intro j hj;have hc:=q j hj;simp only[s9] at hc ⊢;omega);rw[a2,cd] at s;have c3:∀ u∈t,u.x≠0->u.w∈r':=fun u hu b2=>(by rcases mC1 (a1 u (by simp[hu]) b2) with cm|hm;{exfalso;exact a0.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt cm⟩)};{exact hm})
   obtain ⟨c1,v,k1,b1⟩:=ih (Nat.succ n) b (e.w :: m) (fun z0 r=>h z0 (e.w :: r)) (fun z0 r=>c0 z0 (e.w :: r)) cur ws _ c4 hb s r' hr' c3 a0.2
    (by simp at h2;omega) (by simp at hK;omega) (fun j hj=>by have hc:=q j hj;simp only[s9] at hc ⊢;omega)
   have ca:pk P.length (fun j=>8+b j-(cnt (e.w :: m) j+cnt r' j))=pk P.length (fun j=>8+b j-(cnt m j+cnt (e.w :: r') j)):=B2 fun j _=>by simp only[s9];omega
   rw[ca] at b1;exact ⟨c1,v,k1,b1⟩
lemma J1 (x k:ℕ):hb x k=x.testBit k:=by
 unfold hb;change ((x>>>k)&&&1==1)=x.testBit k;rw[AZ,AX,AY]
 cases h:(x/2^k) %2 with
 | zero => rfl
 | succ m => have e:(x/2^k) %2<2:=mod_lt _ (by decide);have c:m=0:=(by omega);rw[c];rfl
lemma et {c e:ℕ}:∀ {M:J Shard},hb (ag c M) e=true ->
  ∃ p∈M,hb p.h1 c=true/\hb p.h2 e=true:=by
 intro M;induction M with
 | nil => intro h;rw[ag,J1,AD] at h;simp at h
 | cons p ps ih =>
  intro h;change hb (@rec (fun _=>ℕ) (ag c ps) (lor p.h2 (ag c ps)) (hb p.h1 c)) e=true at h
  cases h1:hb p.h1 c with
  | false => rw[h1] at h;obtain ⟨q,m,j⟩:=ih h;exact ⟨q,by simp[m],j⟩
  | true => rw[h1] at h;rw[J1] at h;change (p.h2|||ag c ps).testBit e=true at h;rw[AB,AF,← J1,← J1] at h;rcases h with r|hps;exact ⟨p,by simp,h1,r⟩;obtain ⟨q,m,j⟩:=ih hps;exact ⟨q,by simp[m],j⟩
noncomputable def M1 (G:I ℕ):ℕ:=
 if h1:G.Nonempty then
  let g1:=G.min' h1;let g2:=if h2:(G.erase g1).Nonempty then (G.erase g1).min' h2 else 1023
  g1*1024+g2
 else 1023*1024+1023
theorem imp_of_chk_sym {σ π:ℕ->ℕ} {Q:J (ℕ×ℕ)} {mz K:ℕ} {M:J Shard} (hσ_lt:∀ i:Fin NCELLS,σ i.val<NCELLS) (hσ_inv:∀ i:Fin NCELLS,σ (σ i.val)=i.val) (hmz:mz<2^NCELLS) (nk:K≤31) (fx:(a5 (T&&&mz)).length≤13) (fy:(a5 (mz^^^(T&&&mz))).length≤GC) (ka:permNat σ mz=mz) (mk:permNat σ (T&&&mz)=T&&&mz) (c2:∀ w∈rawP,permNat σ w∈rawP) (hπ0:π 0=0) (hπ_inv:∀ i:Fin (MAXR+1),π (π i.val)=i.val) (hπ_le:∀ i:Fin (MAXR+1),π i.val≤MAXR) (hσR_raw:∀ w∈rankP,v6 mz (permNat σ (w&&&mz))=π (v6 mz (w&&&mz))) (e6:∀ e∈Q,e.1&&&mz=e.1/\K-e.2≤7) (h4:∀ e∈Q,Imp e.1 e.2) (h5:M≠[]) (hM:mFullSym π M=true) (kb:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.orc=true) :
  Imp mz (K+1):=by
 classical
 have j3:∀ i<NCELLS,σ i<NCELLS:=fun i h=>hσ_lt ⟨i,h⟩;have e9:∀ i<NCELLS,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩;have hπ_inv':∀ i≤12,π (π i)=i:=fun i hi=>hπ_inv ⟨i,by unfold MAXR;omega⟩;have hπ_le':∀ i≤12,π i≤12:=fun i hi=>hπ_le ⟨i,by unfold MAXR;omega⟩;have ⟨p0,n2⟩:∃ p,p∈M:=(by cases M with|nil=>exact absurd rfl h5|cons p _=>exact ⟨p,by simp⟩);set tm:=T&&&mz;set fm:=mz^^^tm;have ax:=kb p0 n2;unfold chk chkK at ax;simp only[bR] at ax;have fz:tm≠0:=(by intro e;change T&&&mz=0 at e;rw[nl,e,AS] at ax;simp at ax);have ew:tm≠mz:=(by intro e;change T&&&mz=mz at e;rw[nl,z5 fz,AG,e,AS] at ax;simp at ax);have k3:∀ w∈rawP,w&&&mz≠tm:=(by rw[nl,z5 fz,z5 ew,AG,AG] at ax;refine az ?_;revert ax;cases F6 rawP mz (T&&&mz)<;>simp)
 have hσR:∀ x,x&&&mz=x->v6 mz (permNat σ x)=π (v6 mz x):=(by intro x hx;by_cases h0:v6 mz x=0;{rw[h0,hπ0];by_contra fr;obtain ⟨w,hw,he⟩:=(L0 mz (permNat σ x)).1 fr;have kw:x<2^NCELLS:=lLT (by rw[← hx];exact Nat.and_le_right) hmz;have ms:permNat σ w&&&mz=x:=(by rw[← ka,← E9 j3 e9,he,B3 j3 e9 kw]);exact ((L0 mz x).2 ⟨permNat σ w,c2 w hw,ms⟩) h0};{obtain ⟨w,hw,rfl⟩:=(L0 mz x).1 h0;exact hσR_raw w ((S8 w).2 hw)})
 have ch:∀ k∈n7,symKey π (symKey π k)=k:=by
  intro k hk;unfold n7 at hk;rw[CF] at hk;obtain ⟨i,hi,hk⟩:=hk;rw[CF] at hk;obtain ⟨j,hj,hk⟩:=hk;rw[CE] at hi hj;by_cases md:i<j
  · rw[iL md] at hk;simp only[BK,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl <;>
      rw[K7 (by unfold MAXR at hi;omega) (by unfold MAXR at hj;omega), K7 (hπ_le' (i+1) (by unfold MAXR at hi;omega)) (hπ_le' (j+1) (by unfold MAXR at hj;omega)), hπ_inv' (i+1) (by unfold MAXR at hi;omega),hπ_inv' (j+1) (by unfold MAXR at hj;omega)]
  {rw[iR md] at hk;simp at hk}
 refine ⟨fz,ew,fun q hq m1=>?_⟩;obtain ⟨k',np,mq,b1,d1⟩:=m1.live;have mc:k'≤K:=(by omega);have eb:∃ r,w7 Z0 mz tm r (C mz (WZ mz)):=⟨k',d1.sol.mono le_rfl b1⟩;obtain ⟨k0,e8,ft,a2⟩:∃ k0≤K,w7 Z0 mz tm k0 (C mz (WZ mz))/\∀ r<k0,¬ w7 Z0 mz tm r (C mz (WZ mz)):=⟨Nat.find eb,lTr (Nat.find_min' eb (d1.sol.mono le_rfl b1)) mc,Nat.find_spec eb,fun r hr=>Nat.find_min eb hr⟩
 have h8:∃ sc,∃ (S0 m:I ℕ),(S0:Set ℕ) ⊆ WZ mz/\r8 (v6 mz) mz tm k0 S0 m/\M1 m=sc:=by
  obtain ⟨k1,jh,S1,c0,kh⟩:=ft.live;have j4:k0=k1:=(by by_contra fr;exact a2 k1 (by omega) (kh.sol.mono le_rfl c0));subst j4
  have gs:∀ r<k0,¬ w7 Z0 mz tm r (C mz S1):=fun r hr fc =>
    a2 r hr (fc.mono le_rfl (by rintro x (hx|hx);exact c0 hx;exact lR hx))
  have e0:∀ x∈S1,x&&&mz=x:=fun x hx=>(by rcases c0 hx with ⟨w,_,rfl⟩|(rfl|rfl);rw[AQ,AR];simp;rw[AR]);have kr:tm&&&mz=tm:=(by change (T&&&mz)&&&mz=T&&&mz;rw[AQ,AR]);have ff:=J9.proper kr fz ew e0 ⟨kh,gs⟩;have js:(S1:Set ℕ) ⊆ WZ mz:=fun x hx=>(by rcases c0 hx with hw|(rfl|rfl);exact hw;exact absurd hx ff.1;exact absurd hx ff.2);obtain ⟨G1,nd⟩:=kh.toG (R:=v6 mz);exact ⟨M1 G1,S1,G1,js,nd,rfl⟩
 obtain ⟨S0,m,s,e7,hz⟩:=Nat.find_spec h8;have fa:∀ (S1 G1:I ℕ),(S1:Set ℕ) ⊆ WZ mz->r8 (v6 mz) mz tm k0 S1 G1->M1 m≤M1 G1:=fun S1 G1 h1 h2=>(by rw[hz];exact Nat.find_min' h8 ⟨S1,G1,h1,h2,rfl⟩)
 have b2:∀ x∈S0,x&&&mz=x:=fun x hx=>by obtain ⟨w,_,rfl⟩:=s hx;rw[AQ,AR]
 have e1:((S0.image (permNat σ):I ℕ):Set ℕ) ⊆ WZ mz:=(by intro y hy;rw[mem_coe,Finset.mem_image] at hy;obtain ⟨x,mr,rfl⟩:=hy;obtain ⟨w,hw,rfl⟩:=s mr;rw[E9 j3 e9,ka];exact ⟨permNat σ w,c2 w hw,rfl⟩);have cb:r8 (v6 mz) mz tm k0 (S0.image (permNat σ)) (m.image (symKey π)):=e7.perm j3 e9 hmz mk (W3 mz) hπ0 hπ_inv' hσR b2;have cx:M1 m≤M1 (m.image (symKey π)):=fa _ _ e1 cb;have ec:∀ g∈m,g<512:=e7.mem_lt (fun x=>lTr (W3 mz x) (by decide));have e2:∀ g∈m.image (symKey π),g<512:=cb.mem_lt (fun x=>lTr (W3 mz x) (by decide))
 have c3:∀ (hG:m.Nonempty),m.min' hG≤symKey π (m.min' hG):=by
  intro hG;set g1:=m.min' hG;have h7:(m.image (symKey π)).Nonempty:=hG.image _;set gs1:=(m.image (symKey π)).min' h7;have mb:gs1≤symKey π g1:=min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG));have a1:=cx;unfold M1 at a1;rw[dite_eq_left hG,dite_eq_left h7] at a1;dsimp only at a1
  change g1*1024+(if h2:(m.erase g1).Nonempty then (m.erase g1).min' h2 else 1023) ≤
    gs1*1024+(if h2:((m.image (symKey π)).erase gs1).Nonempty then ((m.image (symKey π)).erase gs1).min' h2 else 1023) at a1
  have nf:(if h2:(m.erase g1).Nonempty then (m.erase g1).min' h2 else 1023)<1024:=(by split_ifs with h2;have:=ec _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega;omega);have jz:(if h2:((m.image (symKey π)).erase gs1).Nonempty then ((m.image (symKey π)).erase gs1).min' h2 else 1023)<1024:=(by split_ifs with h2;have:=e2 _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega;omega)
  have:g1≤gs1:=(by omega)
  omega
 have e4:∀ (hG:m.Nonempty) (bh:(m.erase (m.min' hG)).Nonempty), symKey π (m.min' hG)=m.min' hG->(m.erase (m.min' hG)).min' bh∈n7 ->
    (m.erase (m.min' hG)).min' bh≤symKey π ((m.erase (m.min' hG)).min' bh):=by
  intro hG bh mj gc;set g1:=m.min' hG;set g2:=(m.erase g1).min' bh;have h7:(m.image (symKey π)).Nonempty:=hG.image _;set gs1:=(m.image (symKey π)).min' h7;have mf:gs1≤g1:=(by rw[← mj];exact min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG)));have ne:g2<512:=ec _ (Finset.mem_of_mem_erase (Finset.min'_mem _ bh));have jz:(if h2:((m.image (symKey π)).erase gs1).Nonempty then ((m.image (symKey π)).erase gs1).min' h2 else 1023)<1024:=(by split_ifs with h2;have:=e2 _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega;omega);have a1:=cx;unfold M1 at a1;rw[dite_eq_left hG,dite_eq_left h7] at a1;dsimp only at a1
  change g1*1024+(if h2:(m.erase g1).Nonempty then (m.erase g1).min' h2 else 1023) ≤
    gs1*1024+(if h2:((m.image (symKey π)).erase gs1).Nonempty then ((m.image (symKey π)).erase gs1).min' h2 else 1023) at a1
  rw[dite_eq_left bh] at a1;have g0:gs1=g1:=(by omega);have dm:g2∈m/\g2≠g1:=(by have hm:=Finset.min'_mem _ bh;rw[CM] at hm;exact ⟨hm.2,hm.1⟩);have f2:symKey π g2≠gs1:=(by rw[g0];intro eq;have:=congrArg (symKey π) eq;rw[ch g2 gc,mj] at this;exact dm.2 this);have ca:symKey π g2∈(m.image (symKey π)).erase gs1:=Finset.mem_erase.2 ⟨f2,Finset.mem_image_of_mem _ dm.1⟩;rw[dite_eq_left ⟨symKey π g2,ca⟩] at a1;have ma:=min'_le _ _ ca;omega
 simp only[mFullSym,b8,AE,AF,List.all_eq_true,List.any_eq_true] at hM
 have jy:∀ k1∈n7,(∃ hG:m.Nonempty,k1=m.min' hG)->∃ p∈M,hb p.h1 k1=true/\beq p.ph2 1=true:=by
  rintro k1 jh ⟨hG,rfl⟩;have nn:=c3 hG;rcases hM _ jh with (hblt|⟨p,fn,⟨h1,_⟩,h2⟩)|⟨⟨p,fn,h1,h2⟩,_⟩
  · have:=bL hblt;omega
  {exact ⟨p,fn,h1,h2⟩};{exact ⟨p,fn,h1,h2⟩}
 have kt:∀ k1∈n7,∀ k2∈n7,k1<k2 -> (∃ hG:m.Nonempty,k1=m.min' hG/\∃ bh:(m.erase k1).Nonempty,k2=(m.erase k1).min' bh) ->
    ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true:=by
  rintro k1 jh k2 kj hlt12 ⟨hG,rfl,bh,rfl⟩;have nj:=c3 hG;rcases hM _ jh with (hblt|⟨p,fn,⟨h1,h2⟩,_⟩)|⟨_,h2⟩
  · have:=bL hblt;omega
  {exact ⟨p,fn,h1,by rw[qE h2];exact gz _ kj⟩}
  · rcases h2 _ kj with (hble|⟨mh,kp⟩)|hu2
    · have:=bL hble;omega
    {have nh:=e4 hG bh (qE mh) kj;have:=bL kp;omega};{exact et hu2}
 have d2:m3 Z0 mz tm k0 S0:=e7.toZ0;have c5:∀ r<k0,¬ w7 Z0 mz tm r (C mz S0):=fun r hr fc=>a2 r hr (fc.mono le_rfl (Q5 s));have ex:=J9.no_domCst_self rfl rfl fz ew b2 ⟨d2,c5⟩
 have ks:2≤S0.card:=by
  by_contra hc;have ng:0<S0.card:=(by cases d2<;>simp)
  obtain ⟨x,f0⟩:=Finset.card_eq_one.1 (by omega:S0.card=1)
  have ke:w7 Z0 mz tm 0 (C mz (WZ mz)):=by
    cases d2 with
    | stop => exact .done (v7 _ _ (s (by simp)))
    | @bi k2 d a b U nc _ _ => have ha:a∈({x}:I ℕ):=(by rw[← f0];simp);have hb:b∈({x}:I ℕ):=(by rw[← f0];simp);simp at ha hb;exact absurd (ha.trans hb.symm) nc
  have es:k0=0:=(by by_contra fr;exact a2 0 (by omega) ke);subst es
  cases d2 with
  | stop => obtain ⟨w,hw,he⟩:=s (by simp:tm∈({tm}:I ℕ));exact k3 w hw he
 set P:=Q.map fst;set Pc:=a7 (a3 tm) (a3 fm) P 1;set g:=pL (Q.map fun _=>8);set v:=Z4 (a3 tm) (a3 fm) Pc mz tm fm rawP
 have c:jd mz tm fm g P:=by
  refine ⟨hmz,rfl,rfl,fz,ew,fx,fy,?_,?_⟩;{intro j hj;rw[BY] at hj;have mg:P.getD j 0=(Q[j]).1:=(by rw[CJ,CK,List.getElem?_eq_getElem hj];rfl);rw[mg];have d0:Q[j]∈Q:=gM hj;have cs:=(e6 _ d0).1;have ea:=h4 _ d0;have gk:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,cs]);rw[gk];exact ⟨cs,ea.1,ea.2.1⟩}
  · change pL (Q.map fun _=>8)=_;rw[gy,BY,BY]
    exact B2 fun j hj=>by rw[CJ,CK,List.getElem?_eq_getElem hj];rfl
 obtain ⟨hn,cd,hu⟩:=ej (a3 tm) (a3 fm) Pc mz tm fm rawP
 have cc:(v.map WS.tt).Nodup:=by
  change (v.map WS.tt).Pairwise (·≠·);rw[List.pairwise_map];exact hn.imp fun h=>ne_of_gt h
 let r:=v.filter (fun w=>decide (w.tt∈S0));have a0:r.Sublist v:=filter_sublist;have b0:ek r S0:=(by refine ⟨cc.sublist (a0.map _),Finset.ext fun x=>?_⟩;simp only[r,CZ,BL,CD,CP];constructor;{rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS};{intro hx;obtain ⟨w0,mv,rfl⟩:=s hx;obtain ⟨h1,h2⟩:=ex _ hx;obtain ⟨w,mt,kx⟩:=hu w0 mv h1 h2;exact ⟨w,⟨mt,kx.symm▸hx⟩,kx⟩});let b:ℕ->ℕ:=fun j=>K-(Q.getD j (0,0)).2;have mn:∀ j<P.length,b j≤7:=fun j hj=>(by rw[BY] at hj;have e5:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CJ,List.getElem?_eq_getElem hj];rfl);simp only[b,e5];exact (e6 _ (gM hj)).2);have mm:Cl P tm K b S0:=(by intro j hj q hq hsol';rw[BY] at hj;have kk:P.getD j 0=(Q[j]).1:=(by rw[CJ,CK,List.getElem?_eq_getElem hj];rfl);have e5:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CJ,List.getElem?_eq_getElem hj];rfl);rw[kk] at hsol';simp only[b,e5] at hq;have d0:Q[j]∈Q:=gM hj;have cs:=(e6 _ d0).1;have ea:=h4 _ d0;have gk:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,cs]);have h6:Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1:=(by rintro y ⟨x,hx,rfl⟩;obtain ⟨w,hw,rfl⟩:=s hx;exact ⟨w,hw,by dsimp only;rw[AQ,Nat.and_comm mz,cs]⟩);rw[gk] at hsol';exact ea.2.2 q (by omega) (hsol'.mono le_rfl (Q5 h6)));have bs:∀ w∈v,gw tm fm P w:=fun w hw=>(by obtain ⟨x,_,rfl⟩:=cd w hw;exact gm c.htm_lt c.hfm_lt P mz (x&&&mz));have j2:∀ j<P.length,cnt r j≤b j:=de c b0 (fun w hw=>bs w (a0.subset hw)) mm ⟨d2,c5⟩ e8;have mp:r.length=S0.card:=b0.card.symm;have kf:G7 mz tm fm P K (pk P.length (fun j=>8+b j-cnt r j)) r S0:=(by refine ⟨b0,fun w hw=>?_,fun w hw=>bs w (a0.subset hw),b,mn,mm,rfl⟩;obtain ⟨x,_,rfl⟩:=cd w (a0.subset hw);change (x&&&mz)&&&mz=x&&&mz;rw[AQ,AR])
 have j1:∀ w∈r,w.r=v6 mz w.tt:=fun w hw=>by obtain ⟨x,_,rfl⟩:=cd w (a0.subset hw);rfl
 have kq:∀ x∈S0,v6 mz x≠0:=fun x hx=>(L0 mz x).2 (s hx)
 have na:∀ r'<k0,¬ w7 Z0 mz tm r' (C mz ({x|v6 mz x≠0} ∪ (S0:Set ℕ))):=fun r' n1 fc =>
  a2 r' n1 (fc.mono le_rfl (Q5 (by rintro x (hx|hx);exact (L0 mz x).1 hx;exact s hx)))
 have ku:pL (Q.map fun e=>8+(K-e.2))=pk P.length (fun j=>8+b j-cnt [] j):=(by rw[gy,BY,BY];refine B2 fun j hj=>?_;rw[CJ,CK,List.getElem?_eq_getElem hj];simp only[b,cnt,BN,List.sum_nil,AU];rw[CJ,List.getElem?_eq_getElem hj];rfl);have c4:S0 ⊆ (v.map WS.tt).toFinset:=fun x hx=>(by obtain ⟨w,hh,rfl⟩:=b0.mem.1 hx;exact List.mem_toFinset.2 (mM (a0.subset hh)));have ef:∀ t f,TF tm fm t f->∃ w∈(v.map WS.tt).toFinset,y8 w t f:=fun t f kz=>(by obtain ⟨u,hv,f3⟩:=d2.cov kz.1 (c8 c.htm (c.hfm▸kz.2));exact ⟨u,c4 hv,f3⟩);have f1:ek v (v.map WS.tt).toFinset:=⟨cc,rfl⟩
 have ky:∀ p∈M,∃ cur ws ret,
    let e3:=fM tm fm
    T9 e3 (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 (pk P.length (fun j=>8+b j-cnt r j)) r cur ws ret=true:=by
  intro p hp;have hc:=kb p hp;unfold chk chkK at hc;have me:F6 rawP mz tm=false:=(by cases h':F6 rawP mz tm;rfl;exfalso;obtain ⟨w,hw,he⟩:=cq h';exact k3 w hw he);change @rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (du v fun v=>gt Pc fun Pc=>st _ fun e3=>st g fun g=>st (pL (Q.map fun e=>8+(K-e.2))) fun B => p4 e3 v 1 (unpackOrc p.orc) (fun _ _=>true) fun xs => j7 g K xs 0 B (fun z hd=>T9 e3 e3 2 Pc g K p.h1 p.h2 p.ph2 z hd) 1 (unpackOrc p.orc) (fun _ _=>true)) false (F6 rawP mz tm)) false (beq tm mz)) false (beq tm 0)=true at hc;rw[bR,bR,bR,z5 fz,z5 ew,me,AG,AG,AG, ev,gr,b8,b8,b8,ku] at hc;obtain ⟨xsV,kv,cm,kd⟩:=w9 c.hmz c.htm c.hfm c.fx c.fy f1 (fun w hw=>(bs w hw).ws) ef (cur:=1) (ws:=unpackOrc p.orc) (ret:=fun _ _=>true)
  change p4 (fM tm fm) v 1 (unpackOrc p.orc) (fun _ _=>true)
    (fun xs=>j7 g K xs 0 (pk P.length (fun j=>8+b j-cnt [] j)) (fun z hd=>T9 (fM tm fm) (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 z hd) 1 (unpackOrc p.orc) (fun _ _=>true))=true at hc
  rw[kv] at hc
  have ey:(xsV.map (fun e=>e.w.tt)).Nodup:=by
    have:xsV.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← cm,BZ];rfl)
    rw[this];exact cc
  have km:∀ e∈xsV,e.x≠0->e.w∈r:=fun e he nb=>(by obtain ⟨ri,my⟩:∃ ri,e.x.testBit ri=true:=(by by_contra kc;push Not at kc;exact nb (tE fun ri=>by rw[AD];cases h':e.x.testBit ri;rfl;exact absurd h' (kc ri)));obtain ⟨kg,ci,kn,mw⟩:=((kd e he).2.2.1 ri).1 my;have ht:=((b7 tm _).1 (gM kg)).2;have hf:=((b7 fm _).1 (gM kn)).2;obtain ⟨u,hv,f3⟩:=d2.cov ht (c8 c.htm (by rwa[← c.hfm]));have mx:u=e.w.tt:=(by by_contra fr;exact mw.2 u (c4 hv) fr f3);obtain ⟨w,hh,mu⟩:=b0.mem.1 (mx▸hv);exact (aa cc w (a0.subset hh) e.w (cm▸mM he) mu)▸hh);have nm:=J9.size ⟨d2,c5⟩
  obtain ⟨c1,w1,k1,m2⟩:=T5 c.hg xsV 0 b [] _ (fun z hd=>cv _ _ _ Pc g K p.h1 p.h2 p.ph2 z hd) 1 (unpackOrc p.orc) (fun _ _=>true)
    (fun e he=>bs e.w (cm▸mM he)) mn hc r
    (cm.symm▸a0) km ey (by omega) (by omega) (fun j hj=>by simpa[cnt] using j2 j hj)
  exact ⟨c1,w1,k1,by simpa[cnt] using m2⟩
 exact Z7 c (W3 mz) (by decide) (en mz) h5 jy kt ky kf j1 kq e8 e7 na
lemma gg:∀ w∈rawP,w<2^NCELLS:=by decide
lemma H6 {x:ℕ} (e:x<2^NCELLS):permNat id x=x:=by apply tE;intro k;rw[m5 (σ:=id) (fun _ h=>h) (fun _ _=>rfl)];by_cases c:k<NCELLS;{rw[iL c];rfl};{rw[iR c];exact (nLT (lTL e (nPL (by omega) (by omega)))).symm}
theorem imp_of_chk {Q:J (ℕ×ℕ)} {mz K:ℕ} {M:J Shard} (c:mz<2^NCELLS) (r:K≤31) (fx:(a5 (T&&&mz)).length≤13) (fy:(a5 (mz^^^(T&&&mz))).length≤GC) (h:∀ e∈Q,e.1&&&mz=e.1/\K-e.2≤7) (j:∀ e∈Q,Imp e.1 e.2) (t:mFull M=true) (m:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.orc=true) :
  Imp mz (K+1):=by
 have q:M≠[]:=(by rintro rfl;exact absurd t (by decide))
 exact imp_of_chk_sym (σ:=id) (π:=id) (fun i=>i.isLt) (fun _=>rfl) c r fx fy (H6 c) (H6 (lLT Nat.and_le_right c)) (fun w s=>by rw[H6 (gg w s)];exact s)
  rfl (fun _=>rfl) (fun i=>Nat.le_of_lt_succ i.isLt)
  (fun w _=>by rw[H6 (lLT Nat.and_le_right c)];rfl)
  h j q t m
theorem imp_sub {mz K:ℕ} {o:J ℕ} (h1:mz<2^NCELLS) (h2:K≤31) (h3:(a5 (T&&&mz)).length≤13) (m:(a5 (mz^^^(T&&&mz))).length≤GC) (j:mFull [⟨FF,FF,1,[]⟩]=true) (c:chk [] mz K FF FF 1 o=true):Imp mz (K+1):=
 imp_of_chk (Q:=[]) (M:=[⟨FF,FF,1,o⟩]) h1 h2 h3 m (by simp) (by intro _ h;cases h) j
  (by intro e h;simp at h;subst h;exact c)
lemma w7_restrict_drop {m u p0 b1 b0 tg q:ℕ} {S:Set ℕ}
    (hp0:p0&&&u=0) (h0:0∈(fun x=>x&&&u) '' S)
    (hS:∀ x∈S,x=p0\/(x.testBit b1=true->x.testBit b0=true))
    (htg:tg.testBit b1=true/\tg.testBit b0=false) (htgp:tg≠p0)
    (h:w7 Z0 m tg q S) :
    1≤q/\w7 Z0 u (tg&&&u) (q-1) ((fun x=>x&&&u) '' S):=by
  induction h with
  | @done q S hs =>
    rcases hS tg hs with rfl|hk
    · exact absurd rfl htgp
    · exact absurd (hk htg.1) (by rw[htg.2];decide)
  | @bi q S d a b ha hb _ htail ih =>
    have hmap:∀ {q':ℕ} {U:Set ℕ},w7 Z0 m tg q' U->w7 Z0 u (tg&&&u) q' ((fun x=>x&&&u) '' U):=by
      intro q' U ht;induction ht with
      | done h => exact .done ⟨tg,h,rfl⟩
      | @bi q' U d' a' b' va vb _ _ ih2 =>
        refine .bi (d:=d') ⟨a',va,rfl⟩ ⟨b',vb,rfl⟩ (V3 _ _ _) (ih2.mono le_rfl ?_)
        rintro y ⟨x,ex,rfl⟩;rcases Set.mem_insert_iff.1 ex with rfl|ex
        · dsimp only;rw[F7];exact lI rfl
        · exact lR ⟨x,ex,rfl⟩
    have hkill (hmem:op d a b&&&u∈(fun x=>x&&&u) '' S) :
        1≤q+1/\w7 Z0 u (tg&&&u) (q+1-1) ((fun x=>x&&&u) '' S):=by
      refine ⟨by omega,?_⟩
      simpa only[Nat.add_sub_cancel] using (hmap htail).mono le_rfl (by
        rintro y ⟨x,ex,rfl⟩;rcases Set.mem_insert_iff.1 ex with rfl|ex
        · exact hmem
        · exact ⟨x,ex,rfl⟩)
    by_cases hap:a=p0
    · subst hap;apply hkill;rw[F7,hp0];cases d<;>simp[op,h0];exact ⟨b,hb,rfl⟩
    · by_cases hbp:b=p0
      · subst hbp;apply hkill;rw[F7,hp0];cases d<;>simp[op,h0];exact ⟨a,ha,rfl⟩
      · have hka:(a.testBit b1=true->a.testBit b0=true):=(hS a ha).resolve_left hap
        have hkb:(b.testBit b1=true->b.testBit b0=true):=(hS b hb).resolve_left hbp
        have hkop:(op d a b).testBit b1=true->(op d a b).testBit b0=true:=by
          intro h1;rw[X8] at h1 ⊢;cases d<;>simp at h1 ⊢
          · exact ⟨hka h1.1,hkb h1.2⟩
          · rcases h1 with h1|h1;exact lI (hka h1);exact lR (hkb h1)
        have h0':0∈(fun x=>x&&&u) '' insert (op d a b) S:=Set.image_mono (Set.subset_insert _ _) h0
        have hS':∀ x∈insert (op d a b) S,x=p0\/(x.testBit b1=true->x.testBit b0=true):=by
          intro x hx;rcases Set.mem_insert_iff.1 hx with rfl|hx;exact lR hkop;exact hS x hx
        obtain ⟨hq1,hw⟩:=ih h0' hS'
        refine ⟨by omega,?_⟩
        have heq:(q-1)+1=q+1-1:=by omega
        rw[← heq]
        refine .bi (d:=d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (V3 _ _ _) (hw.mono le_rfl ?_)
        rintro y ⟨x,ex,rfl⟩;rcases Set.mem_insert_iff.1 ex with rfl|ex
        · dsimp only;rw[F7];exact lI rfl
        · exact lR ⟨x,ex,rfl⟩
theorem imp_lift_axis {m u p0 b1 b0 L:ℕ}
    (hu:u&&&m=u) (hp0:p0&&&u=0) (hz:T&&&m≠0) (h1:T&&&m≠m) (htgp:T&&&m≠p0)
    (htg1:(T&&&m).testBit b1=true) (htg0:(T&&&m).testBit b0=false)
    (hm0:m.testBit b0=true)
    (hw:∀ w∈rawP,w&&&m=p0\/((w&&&m).testBit b1=true->(w&&&m).testBit b0=true))
    (hs:Imp u L) : Imp m (L+1):=by
  refine ⟨hz,h1,fun q hq j=>?_⟩
  have h0:0∈(fun x=>x&&&u) '' C m (WZ m):=⟨0,lR (lI rfl),by simp⟩
  have hS:∀ x∈C m (WZ m),x=p0\/(x.testBit b1=true->x.testBit b0=true):=by
    intro x hx;rcases hx with ⟨w,hwm,rfl⟩|(rfl|rfl)
    · exact hw w hwm
    · exact lR (by simp)
    · exact lR (fun _=>hm0)
  obtain ⟨hq1,hw1⟩:=w7_restrict_drop hp0 h0 hS ⟨htg1,htg0⟩ htgp j
  have hv:(T&&&m)&&&u=T&&&u:=by rw[AQ,Nat.and_comm m u,hu]
  have hsub:(fun x=>x&&&u) '' C m (WZ m) ⊆ C u (WZ u):=by
    rintro y ⟨x,hx,rfl⟩;dsimp only;rcases hx with ⟨w,hwm,rfl⟩|(rfl|rfl)
    · exact lI ⟨w,hwm,by dsimp only;rw[AQ,Nat.and_comm m u,hu]⟩
    · simp[C]
    · rw[Nat.and_comm,hu];simp[C]
  rw[hv] at hw1
  exact hs.2.2 (q-1) (by omega) (hw1.mono le_rfl hsub)
end Soundness
section Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def ga (k:ℕ) (z:ℕ):O:=z.testBit k
def step (w:J O) (g:Gate):J O:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
lemma bk (w:J ℕ) (i k:ℕ) :
  (w.map (ga k)).getD i false=ga k (w.getD i 0):=by
 by_cases h:i<w.length;{simp[CJ,CK,List.getElem?_eq_getElem h]};{simp[CJ,CK,List.getElem?_eq_none (nNG h),ga]}
def ds (g:Gate):Prop:=(g.op=.and\/g.op=.or)/\g.inputs.length≤2
def Q4 (w:J ℕ) (g:Gate):ℕ:=match g.op with
 | .and => (g.inputs.map fun i => w.getD i 0).foldr (·&&&·) FULL
 | .or  => (g.inputs.map fun i => w.getD i 0).foldr (·|||·) 0
 | _    => 0
lemma aw (k:ℕ) (c:k<NCELLS):FULL.testBit k=true:=by have h:∀ j:Fin NCELLS,FULL.testBit j.val=true:=(by decide);exact h ⟨k,c⟩
lemma R6 (k:ℕ) (e:NCELLS≤k):FULL.testBit k=false:=by have c:FULL<2^NCELLS:=(by decide);exact nLT (lTL c (nPL (by omega) e))
lemma dh (w:J ℕ) (g:Gate) (x:ds g) (s:∀ u∈w,u&&&FULL=u) :
  Q4 w g&&&FULL=Q4 w g:=by
 have c:∀ i,w.getD i 0&&&FULL=w.getD i 0:=fun i=>(by by_cases h:i<w.length;{exact s _ (by simp[CJ,List.getElem?_eq_getElem h])};{rw[List.getD_eq_default _ _ (nNG h)];simp});obtain ⟨op,e⟩:=g;obtain ⟨m,q⟩:=x;change op=.and\/op=.or at m;change e.length≤2 at q;rcases e with _|⟨i,_|⟨j,_|⟨u,r⟩⟩⟩<;>simp at q
 all_goals rcases m with rfl|rfl<;>simp only[Q4,BN,BM,List.foldr_nil,List.foldr_cons,Nat.or_zero,Nat.zero_and,AR]
 {rw[c i,c i]};{exact c i};{apply tE;intro k;have v:=congrArg (fun n=>n.testBit k) (c i);have t:=congrArg (fun n=>n.testBit k) (c j);simp only[AA] at v t ⊢;cases FULL.testBit k<;>simp_all}
 {exact (F7 true (w.getD i 0) (w.getD j 0) FULL).trans (by rw[c i,c j];rfl)}
lemma ct (w:J ℕ) (g:Gate) (r:ds g) (k:ℕ) (q:k<NCELLS) :
  step (w.map (ga k)) g=(w++[Q4 w g]).map (ga k):=by
 obtain ⟨op,c⟩:=g;obtain ⟨e,h⟩:=r;change op=.and\/op=.or at e;change c.length≤2 at h;rcases c with _|⟨i,_|⟨j,_|⟨u,m⟩⟩⟩<;>simp at h
 all_goals rcases e with rfl|rfl <;>
  simp only[step,BM,BN,bk,CH] <;>
  simp only[Q4,GateOp.eval,List.foldr_cons,List.foldr_nil,List.all_cons,List.all_nil, List.any_cons,List.any_nil,BM,BN,id_eq,CS, Bool.or_false,ga,AA,AB,AD,aw k q]
lemma gu (gs:J Gate) (out:ℕ) (hg:∀ g∈gs,ds g) (a1:T&&&FULL=T) (w:J ℕ) (S:Set ℕ) (h0:0∈S) (hF:FULL∈S) (hw:∀ u∈w,u∈S/\u&&&FULL=u) (he:∀ k<NCELLS,(gs.foldl step (w.map (ga k))).getD out false=T.testBit k) :
  w7 Z0 FULL T gs.length S:=by
 induction gs generalizing w S with
 | nil =>
  have hv:w.getD out 0=T:=by
    have m:w.getD out 0&&&FULL=w.getD out 0:=(by by_cases h:out<w.length;{exact (hw _ (by simp[CJ,List.getElem?_eq_getElem h])).2};{rw[List.getD_eq_default _ _ (nNG h)];simp});apply tE;intro k;by_cases hk:k<NCELLS;{simpa only[List.foldl_nil,bk,ga] using he k hk}
    · have h1:(w.getD out 0).testBit k=false:=by
        rw[← m,AA,R6 k (by omega),AM]
      have h2:T.testBit k=false:=(by rw[← a1,AA,R6 k (by omega),AM]);rw[h1,h2]
  refine .done ?_;rw[← hv];by_cases h:out<w.length;{exact (hw _ (by simp[CJ,List.getElem?_eq_getElem h])).1};{rw[List.getD_eq_default _ _ (nNG h)];exact h0}
 | cons g gs ih =>
  let z:=Q4 w g;have a0:=hg g (by simp);have e:∀ i,w.getD i 0∈S/\w.getD i 0&&&FULL=w.getD i 0:=fun i=>(by by_cases h:i<w.length;{exact hw _ (by simp[CJ,List.getElem?_eq_getElem h])};{rw[List.getD_eq_default _ _ (nNG h)];exact ⟨h0,by simp⟩});have r:z&&&FULL=z:=dh w g a0 (fun u hu=>(hw u hu).2);have x:∀ k<NCELLS,(gs.foldl step ((w++[z]).map (ga k))).getD out false=T.testBit k:=fun k hk=>(by simpa only[List.foldl_cons,ct w g a0 k hk] using he k hk)
  have cont:∀ {S':Set ℕ},S ⊆ S'->z∈S'->w7 Z0 FULL T gs.length S':=fun {S'} q b0 =>
    ih (fun t ht=>hg t (by simp[ht])) (w++[z]) S' (q h0) (q hF) (fun u hu=>by
      rcases mA1 hu with hu|hu;{exact ⟨q (hw u hu).1,(hw u hu).2⟩}
      · rw[List.mem_singleton.1 hu];exact ⟨b0,r⟩) x
  obtain ⟨a2,v⟩:=g;obtain ⟨s,ax⟩:=a0;change a2=.and\/a2=.or at s;change v.length≤2 at ax;rcases v with _|⟨i,_|⟨j,_|⟨u,b1⟩⟩⟩<;>simp at ax
  {rcases s with rfl|rfl;{exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl};{exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl}}
  · rcases s with rfl|rfl
    · have c:z=w.getD i 0:=by change w.getD i 0&&&FULL=w.getD i 0;exact (e i).2
      exact (cont subset_rfl (c▸(e i).1)).mono (Nat.le_succ _) subset_rfl
    · have c:z=w.getD i 0:=by change w.getD i 0|||0=w.getD i 0;simp
      exact (cont subset_rfl (c▸(e i).1)).mono (Nat.le_succ _) subset_rfl
  · rcases s with rfl|rfl
    · have c:z=op false (w.getD i 0) (w.getD j 0):=by
        change w.getD i 0&&&(w.getD j 0&&&FULL)=w.getD i 0&&&w.getD j 0;rw[(e j).2]
      exact .bi (d:=false) (e i).1 (e j).1 (V3 _ _ _) (cont (Set.subset_insert _ _) (by rw[c];simp))
    · have c:z=op true (w.getD i 0) (w.getD j 0):=by simp[z,Q4,op]
      exact .bi (d:=true) (e i).1 (e j).1 (V3 _ _ _) (cont (Set.subset_insert _ _) (by rw[c];simp))
lemma Z9:∀ (u:Fin NR) (v:Fin NC),
 rawP.map (ga (NC*u.val+v.val))=PEqualNP.Represents.oneEach u v:=(by decide)
lemma bm:∀ w∈rawP,w&&&FULL=w:=by decide
lemma jb:T&&&FULL=T:=by decide
theorem no_rep (s:ℕ) (hi:Imp FULL (s+1)) : ¬ (∃ C:Circuit,Monotone2 C/\C.size≤s /\
   PEqualNP.Represents.Represents (fun (u:Fin NR) (v:Fin NC)=>T.testBit (NC*u.val+v.val)) C):=by
 rintro ⟨Cir,j,e,r⟩;have hg:∀ g∈Cir.gates,ds g:=fun g z=>(by obtain ⟨x,t⟩:=j g z;exact ⟨by simpa using x,t⟩);have he:∀ k<NCELLS,(Cir.gates.foldl step (rawP.map (ga k))).getD Cir.output false=T.testBit k:=(by intro k hk;have m:k/NC<NR:=(by unfold NR NC NCELLS at *;omega);have hv:k %NC<NC:=mod_lt k (by decide);have w:NC*(k/NC)+k %NC=k:=(by unfold NC at *;omega);have h:=r ⟨k/NC,m⟩ ⟨k %NC,hv⟩;rw[← Z9 ⟨k/NC,m⟩ ⟨k %NC,hv⟩] at h;dsimp only at h;rw[w] at h;exact h)
 have hw:∀ u∈rawP,u∈C FULL (WZ FULL)/\u&&&FULL=u:=fun u m =>
  ⟨lI ⟨u,m,bm u m⟩,bm u m⟩
 have q:=gu Cir.gates Cir.output hg jb rawP (C FULL (WZ FULL)) (lR (lI rfl)) (lR (lR rfl)) hw he;have c:=hi.2.2 Cir.gates.length (by change Cir.gates.length≤s at e;omega);rw[jb] at c;exact c q
end Bridge
theorem qimp0:Imp 494262109 12:=imp_sub (mz:=494262109) (K:=11) (o:=qo0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk0
theorem qleaf1:Imp 7989150 10:=imp_sub (mz:=7989150) (K:=9) (o:=qo1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk1
theorem qimp1:Imp 511305630 11:=imp_lift_axis (m:=511305630) (u:=7989150) (p0:=503316480) (b1:=28) (b0:=4) (L:=10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) qleaf1
theorem qimp2:Imp 528347167 10:=imp_sub (mz:=528347167) (K:=9) (o:=qo2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk2
theorem qimp3:Imp 528222175 10:=imp_sub (mz:=528222175) (K:=9) (o:=qo3) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk3
theorem qimp4:Imp 494260253 10:=imp_sub (mz:=494260253) (K:=9) (o:=qo4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk4
theorem qimp5:Imp 494143325 10:=imp_sub (mz:=494143325) (K:=9) (o:=qo5) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk5
theorem qimp6:Imp 520222687 10:=imp_sub (mz:=520222687) (K:=9) (o:=qo6) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk6
theorem qimp7:Imp 486659933 10:=imp_sub (mz:=486659933) (K:=9) (o:=qo7) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk7
theorem qimp8:Imp 8255455 10:=imp_sub (mz:=8255455) (K:=9) (o:=qo8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk8
theorem qimp9:Imp 7989150 10:=imp_sub (mz:=7989150) (K:=9) (o:=qo9) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk9
theorem qimp10:Imp 7722845 10:=imp_sub (mz:=7722845) (K:=9) (o:=qo10) (by decide) (by decide) (by decide +kernel) (by decide +kernel) mFullFF qchk10
theorem impLeaf:Imp 528349151 13:=imp_of_chk_sym (σ:=symSig) (π:=symPi) (Q:=qLeaf) (mz:=528349151) (K:=12) (M:=shAll) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp only [qLeaf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; exact ⟨qimp0,qimp1,qimp2,qimp3,qimp4,qimp5,qimp6,qimp7,qimp8,qimp9,qimp10⟩) (by decide) covAll (by simp only [shAll,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; exact ⟨chk0,chk1,chk2,chk3,chk4⟩)
theorem impLift0:Imp 1073741823 14:=imp_lift_axis (m:=1073741823) (u:=528349151) (p0:=545392672) (b1:=17) (b0:=12) (L:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) impLeaf
theorem impLift1:Imp 68719476735 15:=imp_lift_axis (m:=68719476735) (u:=1073741823) (p0:=67645734912) (b1:=33) (b0:=15) (L:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) impLift0
theorem impAll:Imp FULL 15:=impLift1
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8882701836 (6 * i.val + j.val)) C →
  15 ≤ C.size := by
  intro C mono _ rep
  by_contra hlt
  exact no_rep 14 impAll ⟨C, mono, by omega, rep⟩
end PEqualNP.Outside.V_meta_124315__k15_aux

namespace PEqualNP.Outside.V_meta_124315__k15_aux.Witness

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[3,11]⟩,⟨.or,[0,10]⟩,⟨.or,[1,12]⟩,⟨.or,[3,6]⟩,⟨.and,[10,14]⟩,⟨.or,[2,13]⟩,⟨.or,[2,9]⟩,⟨.or,[4,8]⟩,⟨.or,[15,17]⟩,⟨.or,[16,18]⟩,⟨.or,[5,13]⟩,⟨.or,[14,22]⟩,⟨.and,[19,20]⟩,⟨.and,[21,23]⟩,⟨.or,[24,25]⟩],26⟩

private theorem witnessMono : PEqualNP.MetaComplexity.Monotone2 witnessCircuit := by
  intro g hg
  simp only [witnessCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs,
        i < 12 + j.val := by
    decide +kernel
  intro j hj
  exact h ⟨j,hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8882701836 (6 * i.val + j.val)) C := by
  refine ⟨witnessCircuit,witnessMono,witnessReadsBack,by decide,?_⟩
  decide +kernel

end PEqualNP.Outside.V_meta_124315__k15_aux.Witness

theorem PEqualNP.Outside.V_meta_124315__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8882701836 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8882701836 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124315__k15_aux.Witness.upper, PEqualNP.Outside.V_meta_124315__k15_aux.lower⟩
