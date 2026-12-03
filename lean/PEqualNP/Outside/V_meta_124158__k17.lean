import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124158__k17
namespace QChk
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
abbrev AN:=@Bool.true_and
abbrev AP:=@Bool.false_and
abbrev AQ:=@Nat.and_assoc
abbrev AR:=@Nat.and_self
abbrev AS:=@Nat.beq_refl
abbrev AT:=@Nat.beq_eq
abbrev AU:=@Nat.sub_zero
abbrev AV:=@Nat.testBit_shiftRight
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
abbrev BJ:=@List.mem_append
abbrev BK:=@List.mem_cons
abbrev BL:=@List.mem_map
abbrev BM:=@List.map_cons
abbrev BN:=@List.map_nil
abbrev BR:=@List.append_nil
abbrev BS:=@List.append_assoc
abbrev BT:=@List.nodup_append
abbrev BU:=@List.nodup_cons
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
def NCELLS:ℕ:=36
variable {T:ℕ}
def rawInputs:J (ℕ×ℕ):=[(1,0x7f01),(2,0x1f8102),(3,0x3e08204),(4,0x3c210408),(5,0x1c4420810),(6,0x648841020),(7,0xa91082040),(8,0xd22104080)]
def rawP:J ℕ:=rawInputs.map Prod.snd
def rankP:J ℕ:=[0x7f01,0x1f8102,0x3e08204,0x3c210408,0x1c4420810,0x648841020,0xa91082040,0xd22104080]
def MAXR:ℕ:=8
def FF:ℕ:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
section CoreTheory
variable {R:ℕ->ℕ}
def op (d:O) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma r9 (d:O) (a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,Nat.and_comm,Nat.or_comm]
lemma W1 (d:O) (a b i:ℕ):(op d a b).testBit i =
  bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp[op]
lemma ej (d:O) (a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ) (_:O) (a b:ℕ):Prop:=R a=0\/R b=0
lemma Al.symm {d:O} {a b:ℕ} (h:Al R d a b):Al R d b a:=Or.symm h
def Z0:ℕ->ℕ:=fun _=>0
lemma U5 (d:O) (a b:ℕ):Al Z0 d a b:=lI rfl
def j8 (ra rb:ℕ) (d:O):ℕ:=
 bif ble ra rb then ra*32+rb*2+(bif d then 1 else 0)
 else rb*32+ra*2+(bif d then 1 else 0)
lemma L5 (ra rb:ℕ) (d:O):j8 ra rb d=j8 rb ra d:=by
 unfold j8;cases h1:ble ra rb<;>cases h2:ble rb ra
 · have:rb<ra:=by by_contra hc;rw[bT (by omega)] at h1;simp at h1
   have:ra<rb:=(by by_contra hc;rw[bT (by omega)] at h2;simp at h2)
   omega
 {simp};{simp}
 · have:ra=rb:=le_antisymm (bL h1) (bL h2)
   subst this;simp
lemma bj {ra rb ra' rb':ℕ} {d d':O} (q:ra≤15) (hb:rb≤15) (m:ra'≤15) (j:rb'≤15) (h:j8 ra rb d=j8 ra' rb' d') :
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
lemma x9.mono {m tg q:ℕ} {S:Set ℕ} (h:x9 R m tg q S) :
  ∀ {q':ℕ} {e:Set ℕ},q≤q'->S ⊆ e->x9 R m tg q' e:=by
 induction h with
 | done h => intro q' e _ c;exact .done (c h)
 | bi h1 h2 ha _ ih => intro q' e j c;obtain ⟨r,rfl⟩:∃ r,q'=r+1:=⟨q'-1,by omega⟩;exact .bi (c h1) (c h2) ha (ih (by omega) (Set.insert_subset_insert c))
lemma x9.rel {R':ℕ->ℕ} {m tg q:ℕ} {S:Set ℕ} (h:x9 R m tg q S)
  (e:∀ d a b,Al R d a b->Al R' d a b):x9 R' m tg q S:=by
 induction h with
 | done h => exact .done h
 | bi h1 h2 c _ ih => exact .bi h1 h2 (e _ _ _ c) ih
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
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun e => lTr c e)) ih
lemma B7.toZ0 {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:B7 R lb m tg k S):k6 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (U5 _ _ _) ih
lemma B7.ofR {R:ℕ->ℕ} {lb m tg k:ℕ} {S:I ℕ}
  (h:k6 R m tg k S):B7 R lb m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab hal _ ih => exact .bi hab (hal.imp id lI) ih
lemma k6.toZ0 {R:ℕ->ℕ} {m tg k:ℕ} {S:I ℕ}
  (h:k6 R m tg k S):k6 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ _ ih => exact .bi hab (U5 _ _ _) ih
lemma k6.sol {m tg k:ℕ} {S:I ℕ} (h:k6 R m tg k S):x9 Z0 m tg k (S:Set ℕ):=by
 induction h with
 | stop => exact .done (by simp)
 | @bi k d a b U _ _ _ ih => refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (U5 _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx ⊢;tauto
lemma x9.live {m tg q:ℕ} {S:Set ℕ} (h:x9 R m tg q S) :
  ∃ k≤q,∃ S0:I ℕ,(S0:Set ℕ) ⊆ S/\k6 R m tg k S0:=by
 induction h with
 | @done q S h => exact ⟨0,by omega,{tg},by simpa using h,.stop⟩
 | @bi q S d a b z hb hal _ ih => obtain ⟨k,hk,t,r,v⟩:=ih;by_cases w:op d a b∈t;{by_cases j:a=b;{subst j;rw[ej] at r;exact ⟨k,by omega,t,fun x c=>(r c).elim (fun e=>e▸z) id,v⟩};refine ⟨k+1,by omega,insert a (insert b (t.erase (op d a b))),?_,.bi j hal (by rwa[Finset.insert_erase w])⟩;intro x c;simp at c;rcases c with rfl|rfl|⟨h1,h2⟩;{exact z};{exact hb};{exact (r h1).resolve_left h2}};{exact ⟨k,by omega,t,fun x c=>(r c).resolve_left (fun e=>w (e▸c)),v⟩}
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma R7 {m:ℕ} {S c:Set ℕ} (h:S ⊆ c):C m S ⊆ C m c:=Set.union_subset_union_left _ h
lemma u6 (m:ℕ) (S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Bi (R:ℕ->ℕ) (d:O) (a b:ℕ) (S c:I ℕ):Prop:=a≠b/\∃ U,S=insert a (insert b U)/\c=insert (op d a b) U/\Al R d a b
lemma Bi.live {m tg a b k:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j) (q:k6 R m tg k j) :
 k6 R m tg (k+1) S:=(by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact .bi e c q)
lemma Bi.symm {a b:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j):Bi R d b a S j:=by obtain ⟨e,U,rfl,rfl,c⟩:=h;exact ⟨e.symm,U,insert_comm _ _ _,by rw[r9],c.symm⟩
lemma Bi.sub {a b:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) :
  a∈S/\b∈S/\c ⊆ insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h;refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def H7 (R:ℕ->ℕ) (m tg k:ℕ) (S:I ℕ):Prop:=k6 R m tg k S/\∀ q<k,¬ x9 Z0 m tg q (C m S)
lemma Bi.sol {m tg a b q:ℕ} {d:O} {S e:I ℕ} (h:Bi R d a b S e)
   (j:x9 Z0 m tg q (C m e)):x9 Z0 m tg (q+1) (C m S):=by
 obtain ⟨r,hb,c⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (u6 _ _ (by simpa using r)) (u6 _ _ (by simpa using hb)) (U5 _ _ _) (j.mono le_rfl ?_);intro x hx;rcases hx with hx|hx
 · have:=c hx;simp at this
   rcases this with rfl|h';{exact lI rfl};{exact lR (lI h')}
 {exact lR (lR hx)}
lemma Bi.min {m tg a b k:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) (r:k6 R m tg k c) (j:∀ q<k+1,¬ x9 Z0 m tg q (C m S)):H7 R m tg k c:=⟨r,fun q t e=>j (q+1) (by omega) (h.sol e)⟩
lemma Bi.fresh {m tg a b k:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c)
  (r:k6 R m tg k c) (j:∀ q<k+1,¬ x9 Z0 m tg q (C m S)):op d a b∉C m S:=by
 intro t;apply j k (by omega);refine r.sol.mono le_rfl fun x e=>?_
 have:=h.sub.2.2 e;simp at this
 rcases this with rfl|h';{exact t};{exact lI h'}
lemma H7.size {m tg:ℕ}:∀ {k:ℕ} {S:I ℕ},H7 R m tg k S->S.card≤k+1:=by
 intro k S ⟨c,t⟩
 induction c with
 | stop => simp
 | @bi k d a b U q j c e => have r:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨q,U,rfl,rfl,j⟩;have e:=e (r.min c t).2;have v:op d a b∉U:=fun h=>r.fresh c t (u6 _ _ (by simp[h]));have h1:=card_insert_le a (insert b U);have h2:=card_insert_le b U;rw[card_insert_of_notMem v] at e;omega
inductive X7 (m tg : ℕ) (R : ℕ->ℕ) : ℕ->ℕ->I ℕ->Prop
 | stop {ls k:ℕ} {S:I ℕ}:S.card≤1->k6 Z0 m tg k S->X7 m tg R ls k S
 | bi {ls k:ℕ} {d:O} {a b:ℕ} {S S1:I ℕ} :
  Bi R d a b S S1->(ls=0\/a=ls\/b=ls\/ls<op d a b) ->
  X7 m tg R (op d a b) k S1->X7 m tg R ls (k+1) S
lemma X7.live {m tg:ℕ} {R:ℕ->ℕ} {ls k:ℕ} {S:I ℕ}
  (e:X7 m tg R ls k S):k6 Z0 m tg k S:=by
 induction e with
 | stop _ hl => exact hl
 | bi hb _ _ ih => obtain ⟨c,U,rfl,rfl,_⟩:=hb;exact .bi c (U5 _ _ _) ih
lemma dd {R:ℕ->ℕ} {m tg k:ℕ} {j d2:O} {a b c e:ℕ} {S S1 S2:I ℕ} (bs:Bi R j a b S S1) (bh:Bi R d2 c e S1 S2) (hl:k6 R m tg k S2) (hm:∀ q<k+2,¬ x9 Z0 m tg q (C m S)) (hc:c≠op j a b) (he:e≠op j a b) :
  ∃ S1',Bi R d2 c e S S1'/\Bi R j a b S1' S2:=by
 obtain ⟨b0,U1,rfl,rfl,w⟩:=bs;obtain ⟨ax,U2,e1,rfl,v⟩:=bh
 have a2:op j a b∉insert a (insert b U1):=fun h =>
  (Bi.fresh (⟨b0,U1,rfl,rfl,w⟩:Bi R j a b _ _) (Bi.live ⟨ax,U2,e1,rfl,v⟩ hl) hm) (u6 _ _ (by simpa using h))
 have a0:op j a b∉U1:=fun h=>a2 (by simp[h]);have r:op j a b∈insert c (insert e U2):=(by rw[← e1];simp);have z:op j a b∈U2:=(by simp only[CJ] at r;rcases r with h|h|h;{exact absurd h.symm hc};{exact absurd h.symm he};{exact h});set U:=U2.erase (op j a b) with hU;have b1:U2=insert (op j a b) U:=(Finset.insert_erase z).symm;have a1:op j a b∉U:=Finset.notMem_erase _ _
 have t:U1=insert c (insert e U):=by
  have h1:(insert (op j a b) U1).erase (op j a b)=(insert c (insert e U2)).erase (op j a b):=congrArg (·.erase (op j a b)) e1
  rw[Finset.erase_insert a0,b1] at h1;rw[h1];ext x;simp only[CK,CJ];constructor;{rintro ⟨b2,rfl|rfl|rfl|hx⟩;{exact lI rfl};{exact lR (lI rfl)};{exact absurd rfl b2};{exact lR (lR hx)}};{rintro (rfl|rfl|hx);{exact ⟨hc,lI rfl⟩};{exact ⟨he,lR (lI rfl)⟩};{exact ⟨fun h=>a1 (h▸hx),lR (lR (lR hx))⟩}}
 refine ⟨insert (op d2 c e) (insert a (insert b U)),⟨ax,insert a (insert b U),?_,rfl,v⟩, ⟨b0,insert (op d2 c e) U,?_,?_,w⟩⟩;{rw[t];ext x;simp only[CJ];tauto};{ext x;simp only[CJ];tauto};{rw[b1];ext x;simp only[CJ];tauto}
def ed (R:ℕ->ℕ) (m tg ls k:ℕ) (S:I ℕ):Prop:=∀ k0 d a b S1,k=k0+1->Bi R d a b S S1->k6 R m tg k0 S1->(ls=0\/a=ls\/b=ls\/ls<op d a b)
lemma gm (R:ℕ->ℕ) (m tg k:ℕ) (S:I ℕ):ed R m tg 0 k S:=fun _ _ _ _ _ _ _ _=>lI rfl
lemma Z7 {m tg:ℕ} : ∀ (k:ℕ) (R:ℕ->ℕ) (ls:ℕ) (S:I ℕ),
  H7 R m tg k S->ed R m tg ls k S->X7 m tg R ls k S:=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro R ls S hm ax;by_cases r:2≤S.card
  · classical
    have a2:∃ o,∃ q d a b v,k=q+1/\Bi R d a b S v/\k6 R m tg q v/\op d a b=o:=by
     cases c2:hm.1 with
     | stop => simp at r
     | @bi q d a b U bs bh j => exact ⟨op d a b,q,d,a,b,insert (op d a b) U,rfl,⟨bs,U,rfl,rfl,bh⟩,j,rfl⟩
    obtain ⟨q,d,a,b,v,rfl,hb,j,b0⟩:=Nat.find_spec a2;have w:=ax q d a b v rfl hb j;have x:ed R m tg (op d a b) q v:=(by intro k1 d2 c e S2 b1 t h;by_cases hc:c=op d a b;{exact lR (lI hc)};{by_cases he:e=op d a b;{exact lR (lR (lI he))};{subst b1;obtain ⟨S1',a0,a1⟩:=dd hb t h hm.2 hc he;have c1:op d a b≤op d2 c e:=(by rw[b0];exact Nat.find_min' a2 ⟨k1+1,d2,c,e,S1',rfl,a0,a1.live h,rfl⟩);have c0:op d2 c e≠op d a b:=(by intro b2;have z:op d a b∈v:=(by obtain ⟨_,U,_,rfl,_⟩:=hb;simp);exact t.fresh h (hb.min (t.live h) hm.2).2 (b2▸u6 _ _ z));exact lR (lR (lR (by omega)))}});exact .bi hb w (ih q (by omega) R (op d a b) v (hb.min j hm.2) x)
  {exact .stop (by omega) hm.1.toZ0}
lemma dg {R:ℕ->ℕ} (fx:∀ x,R x≤15) (j:∀ x y,R x≠0->R x=R y->x=y) {m tg lb k:ℕ} {S:I ℕ} (hl:B7 R lb m tg k S) (hm:∀ q<k,¬ x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) : k6 R m tg k S \/ ∃ k0 d a b S1,k=k0+1/\R a≠0/\R b≠0/\lb≤j8 (R a) (R b) d/\Bi Z0 d a b S S1 /\
    B7 R (j8 (R a) (R b) d+1) m tg k0 S1:=by
 induction hl with
 | stop => exact lI .stop
 | @bi k d0 a b U a0 a2 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have bh:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl fun x hx=>?_;simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;{exact hg};{exact lI (lR (by simp[hx]))});have c2:op d0 a b∉U:=fun h=>bh (lI (lR (by simp[h])));have bs:R (op d0 a b)=0:=(by by_contra h;exact bh (lI (lI h)));have ax:∀ q<k,¬ x9 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (U5 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;{exact lI rfl};{exact lR (lI (lR (by simp[hx])))}};{exact lR (lR hx)});rcases ih ax with h|⟨k0,d,x,y,S1,rfl,hx,hy,w,⟨b2,V,e1,rfl,_⟩,v⟩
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
      intro c;set o:=op d0 a b with ho;have nx:x≠o:=fun e=>hx (e▸bs);have ny:y≠o:=fun e=>hy (e▸bs)
      have c0:o∈V:=by
        have:o∈insert x (insert y V):=(by rw[← e1];simp)
        simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
      have eU:U=insert x (insert y (V.erase o)):=by
        ext z;by_cases hz:z=o;{subst hz;simp[c2,Ne.symm nx,Ne.symm ny]}
        · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
          simp only[CJ,hz,CM,CK,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
      refine ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,w, ⟨b2,insert a (insert b (V.erase o)),?_,?_,U5 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
      {ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
      · refine .bi a0 c ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,← ho,Finset.insert_erase c0])
        rw[this];exact v
    by_cases r:R a≠0/\R b≠0
    · have t:lb≤j8 (R a) (R b) d0:=by
        rcases a2 with h'|h'|h';{exact absurd h' r.1};{exact absurd h' r.2};{exact h'}
      rcases Nat.lt_trichotomy (j8 (R a) (R b) d0) (j8 (R x) (R y) d) with c1|heq|hgt;{refine lR ⟨k0+1,d0,a,b,_,rfl,r.1,r.2,t,⟨a0,U,rfl,rfl,U5 _ _ _⟩,?_⟩;rw[e1];exact .bi b2 (lR (lR (Nat.succ_le_of_lt c1))) (v.rel (by omega))}
      · exfalso;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=bj (fx a) (fx b) (fx x) (fx y) heq
        · have e1a:a=x:=j a x r.1 e1';have e2b:b=y:=j b y r.2 e2';subst e1a e2b;refine ax k0 (by omega) (v.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
        · have e1a:a=y:=j a y r.1 e1';have e2b:b=x:=j b x r.2 e2';subst e1a e2b;rw[r9 d0 b a] at v;refine ax k0 (by omega) (v.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
      {exact lR (swap_xy (lR (lR (Nat.succ_le_of_lt hgt))))}
    · have b0:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact r hc
      exact lR (swap_xy (b0.imp id lI))
lemma G8 (d:O) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by apply tE;intro i;cases d<;>simp[W1]<;>grind
abbrev Z1 (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:I ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma x8 {n x:ℕ} {S:I ℕ} (h:x∈S):x&&&n∈C n (Im n S):=lI ⟨x,by simpa using h,rfl⟩
lemma cf {n a b:ℕ} (d:O) (c:Z1 n a) :
  op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw[G8];rcases c with h|h<;>rw[h]<;>cases d
 {left;simp[op]};{right;right;simp[op]};{right;right;apply tE;intro i;simp[op]};{right;left;apply tE;intro i;simp[op]}
lemma ek {n a b:ℕ} (d:O) (c:Z1 n a) (hb:Z1 n b):Z1 n (op d a b):=by rcases cf (b:=b) d c with h|h|h;{exact lI h};{exact lR h};{unfold Z1 at hb ⊢;rw[h];exact hb}
lemma ce {n a b:ℕ} {S:I ℕ} (d:O) (h:Z1 n a\/Z1 n b) (c:a∈S) (hb:b∈S) :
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
lemma Bi.im {tg n a b q:ℕ} {d:O} {S e:I ℕ} (h:Bi R d a b S e) (j:x9 Z0 n (tg&&&n) q (C n (Im n e))) :
  x9 Z0 n (tg&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨m,hb,c⟩:=h.sub;refine .bi (d:=d) (x8 m) (x8 hb) (U5 _ _ _) (j.mono le_rfl (bt c ?_ (Set.subset_insert _ _)));rw[G8];exact lI rfl
lemma Bi.kill {tg n a b q:ℕ} {d:O} {S c:I ℕ} (h:Bi R d a b S c) (j:Z1 n a\/Z1 n b) (e:x9 Z0 n (tg&&&n) q (C n (Im n c))) : x9 Z0 n (tg&&&n) q (C n (Im n S)):=e.mono le_rfl (bt h.sub.2.2 (ce d j h.sub.1 h.sub.2.1) subset_rfl)
lemma H7.const {m tg n:ℕ} (fz:tg&&&n≠0) (z:tg&&&n≠n) {k:ℕ} {S:I ℕ} (h:H7 R m tg k S) :
  ∃ q,q+(S.filter (Z1 n)).card≤k/\x9 Z0 n (tg&&&n) q (C n (Im n S)):=by
 obtain ⟨r,hm⟩:=h
 induction r with
 | stop =>
  refine ⟨0,?_,.done (x8 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [fz h,z h]
 | @bi k d a b U w v r ih =>
  have j:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨w,U,rfl,rfl,v⟩;obtain ⟨q,hq,t⟩:=ih (j.min r hm).2;have hf:op d a b∉U:=fun h=>j.fresh r hm (u6 _ _ (by simp[h]));have h1:(U.filter (Z1 n)).card≤((insert (op d a b) U).filter (Z1 n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (Z1 n));have cb:=card_insert_le b (U.filter (Z1 n));by_cases e:Z1 n a
  · refine ⟨q,?_,j.kill (lI e) t⟩;rw[CY,iL e,CY];by_cases c:Z1 n b
    · rw[iL c];rw[CY,iL (ek d e c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (Z1 n)));omega
    {rw[iR c];omega}
  {rw[CY,iR e,CY];by_cases c:Z1 n b;{refine ⟨q,?_,j.kill (lR c) t⟩;rw[iL c];omega};{refine ⟨q+1,?_,j.im t⟩;rw[iR c];omega}}
lemma H7.proper {m tg k:ℕ} (e:tg&&&m=tg) (fz:tg≠0) (z:tg≠m)
  {S:I ℕ} (t:∀ x∈S,x&&&m=x) (h:H7 R m tg k S):0∉S/\m∉S:=by
 obtain ⟨q,hq,r⟩:=h.const (n:=m) (by rwa[e]) (by rwa[e]);have v:Im m S=(S:Set ℕ):=(by ext x;constructor;{rintro ⟨y,j,rfl⟩;simp only;rw[t y j];exact j};{intro c;exact ⟨x,c,t x c⟩});rw[v,e] at r
 have key:∀ x∈S,¬ Z1 m x:=by
  intro x c w
  have:0<(S.filter (Z1 m)).card:=Finset.card_pos.2 ⟨x,by simp[c,w]⟩
  exact h.2 q (by omega) r
 exact ⟨fun h0=>key 0 h0 (lI (by simp)),fun h1=>key m h1 (lR (by simp))⟩
def x6 (w t f:ℕ):Prop:=w.testBit t=true/\w.testBit f=false
lemma gj {d:O} {a b t f:ℕ} (h:x6 (op d a b) t f):x6 a t f\/x6 b t f:=by unfold x6 at h ⊢;rw[W1,W1] at h;cases d<;>cases j:a.testBit t<;>cases hb:b.testBit t<;>cases e:a.testBit f<;>cases c:b.testBit f<;>simp_all
lemma k6.cov {m tg k:ℕ} {S:I ℕ} (j:k6 R m tg k S) {t f:ℕ} (e:tg.testBit t=true) (q:tg.testBit f=false) :
  ∃ w∈S,x6 w t f:=by
 induction j with
 | stop => exact ⟨tg,by simp,e,q⟩
 | @bi k d a b U _ _ _ ih => obtain ⟨w,hw,c⟩:=ih;simp only[CJ] at hw;rcases hw with rfl|hw;{rcases gj c with h|h;{exact ⟨a,by simp,h⟩};{exact ⟨b,by simp,h⟩}};{exact ⟨w,by simp[hw],c⟩}
def Uq (S:I ℕ) (w t f:ℕ):Prop:=x6 w t f/\∀ x∈S,x≠w->¬ x6 x t f
def TF (tm fm t f:ℕ):Prop:=tm.testBit t=true/\fm.testBit f=true
def Ht (tm fm:ℕ) (S:I ℕ) (a b:ℕ):Prop:=
 (∃ t h e,TF tm fm t h/\TF tm fm t e/\Uq S a t h/\Uq S b t e) /\
 (∃ f c t2,TF tm fm c f/\TF tm fm t2 f/\Uq S a c f/\Uq S b t2 f)
lemma Ht.symm {tm fm:ℕ} {S:I ℕ} {a b:ℕ} (h:Ht tm fm S a b):Ht tm fm S b a:=by obtain ⟨⟨t,q,m,tf1,tf2,e,c⟩,⟨f,j,t2,tf3,tf4,u3,u4⟩⟩:=h;exact ⟨⟨t,m,q,tf2,tf1,c,e⟩,⟨f,t2,j,tf4,tf3,u4,u3⟩⟩
def V0 (tm fm u o:ℕ):Prop:=
 (∀ t,tm.testBit t=true->o.testBit t=true->u.testBit t=true) /\
 (∀ f,fm.testBit f=true->o.testBit f=false->u.testBit f=false)
lemma V0.refl (tm fm x:ℕ):V0 tm fm x x:=⟨fun _ _ h=>h,fun _ _ h=>h⟩
lemma V0.op {tm fm a a' b b':ℕ} (d:O) (j:V0 tm fm a' a) (hb:V0 tm fm b' b) :
  V0 tm fm (op d a' b') (op d a b):=by
 constructor;{intro t c h;rw[W1] at h ⊢;cases d;{simp only[AG,AE] at h ⊢;exact ⟨j.1 t c h.1,hb.1 t c h.2⟩};{simp only[AH,AF] at h ⊢;exact h.imp (j.1 t c) (hb.1 t c)}};{intro f e h;rw[W1] at h ⊢;cases d;{simp only[AG,CR] at h ⊢;exact h.imp (j.2 f e) (hb.2 f e)};{simp only[AH,CQ] at h ⊢;exact ⟨j.2 f e h.1,hb.2 f e h.2⟩}}
lemma dh {mz tm fm y:ℕ} (r:tm=T&&&mz) (t:fm=mz^^^tm)
  (w:y&&&mz=y) (v:V0 tm fm y tm):y=tm:=by
 apply tE;intro i;have c:y.testBit i=true->mz.testBit i=true:=fun h=>(by rw[← w,AA,AE] at h;exact h.2);have j:tm.testBit i=true->mz.testBit i=true:=fun h=>(by rw[r,AA,AE] at h;exact h.2)
 cases m:tm.testBit i with
 | true => exact v.1 i m m
 | false =>
  cases e:mz.testBit i with
  | false =>
   cases q:y.testBit i with
   | false => rfl
   | true => exact absurd (c q) (by simp[e])
  | true => have x:fm.testBit i=true:=(by rw[t,AC,e,m];rfl);exact v.2 i x m
lemma x9.dom_replace {mz tm fm q:ℕ} {V:Set ℕ} (w:tm=T&&&mz) (z:fm=mz^^^tm) (h:x9 Z0 mz tm q V) :
  ∀ {W:Set ℕ},(∀ x∈V,∃ y∈W,V0 tm fm y x)->(∀ y∈W,y&&&mz=y)->x9 Z0 mz tm q W:=by
 induction h with
 | done ht => intro W e c;obtain ⟨y,hyW,r⟩:=e tm ht;rw[dh w z (c y hyW) r] at hyW;exact .done hyW
 | @bi q V d a b ha hb _ _ ih => intro W e c;obtain ⟨a',m,v⟩:=e a ha;obtain ⟨b',j,t⟩:=e b hb;refine .bi (d:=d) m j (U5 _ _ _) (ih ?_ ?_);{intro x hx;rcases Set.mem_insert_iff.1 hx with rfl|hxV;{exact ⟨op d a' b',Set.mem_insert _ _,V0.op d v t⟩};{obtain ⟨y,hyW,r⟩:=e x hxV;exact ⟨y,Set.mem_insert_of_mem _ hyW,r⟩}};{intro y hy;rcases Set.mem_insert_iff.1 hy with rfl|hyW;{rw[G8,c a' m,c b' j]};{exact c y hyW}}
lemma Bi.no_dom {mz tm fm a b k:ℕ} {d:O} {S v:I ℕ} (r:tm=T&&&mz) (t:fm=mz^^^tm) (e:∀ x∈S,x&&&mz=x) (h:Bi R d a b S v) (hl:k6 R mz tm k v) (hm:∀ q<k+1,¬ x9 Z0 mz tm q (C mz S))
  {u:ℕ} (hu:u∈C mz S) (j:V0 tm fm u (op d a b)):False:=by
 refine hm k (by omega) (hl.sol.dom_replace r t (W:=C mz S) ?_ ?_);{intro x z;have c:=h.sub.2.2 z;rw[CJ] at c;rcases c with rfl|hxS;{exact ⟨u,hu,j⟩};{exact ⟨x,u6 _ _ (by simpa using hxS),V0.refl tm fm x⟩}};{intro y w;rcases w with m|(rfl|rfl);{exact e y (by simpa using m)};{simp};{rw[AR]}}
abbrev m7 (tm fm n x:ℕ):Prop:=x&&&(tm&&&n)=0\/x&&&(fm&&&n)=fm&&&n
lemma eg {mz tm n:ℕ} (c:tm=T&&&mz) (e:n&&&mz=n):tm&&&n=T&&&n:=by rw[c,AQ,Nat.and_comm mz n,e]
lemma ac {mz tm fm n:ℕ} (_htm:tm=T&&&mz) (j:fm=mz^^^tm) (m:n&&&mz=n) :
  fm&&&n=n^^^(tm&&&n):=by
 apply tE;intro i;have c:n.testBit i=true->mz.testBit i=true:=fun h=>(by rw[← m,AA,AE] at h;exact h.2);rw[j,AA,AC,AC,AA];cases e:n.testBit i;{simp};{rw[c e];simp}
lemma z7 {mz tm fm n x:ℕ} {S:I ℕ} (m:tm=T&&&mz) (q:fm=mz^^^tm) (w:n&&&mz=n) (hd:m7 tm fm n x) :
  ∃ u∈C n (Im n S),V0 (tm&&&n) (fm&&&n) u (x&&&n):=by
 have z:=ac m q w;rcases hd with h0|h1;{refine ⟨0,lR (lI rfl),fun t j h=>?_,fun _ _ _=>by simp⟩;have e:=congrArg (fun v=>v.testBit t) h0;rw[AA,AD,j,CP] at e;rw[AA,e,AP] at h;exact bN h};{refine ⟨n,lR (lR rfl),fun t j _=>?_,fun f r h=>?_⟩;{rw[AA,AE] at j;exact j.2};{have c:=congrArg (fun v=>v.testBit f) h1;rw[AA,r,CP] at c;rw[AA,AE] at r;rw[AA,c,r.2] at h;exact bN h}}
lemma m7.op2 {tm fm n a b:ℕ} (d:O) (ha:m7 tm fm n a) (hb:m7 tm fm n b) :
   m7 tm fm n (op d a b):=by
 cases d
 · rcases ha with ha|ha;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;rw[op,AG,AA,AA,AD];rw[AA,AD] at h1;revert h1;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   · rcases hb with hb|hb;{left;apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AG,AA,AA];rw[AA] at h1 h2;revert h1 h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
 · rcases ha with ha|ha
   · rcases hb with hb|hb;{left;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AH,AA,AB,AD];rw[AA,AD] at h1 h2;revert h1 h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
     {right;apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) hb;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {right;apply tE;intro i;have h1:=congrArg (fun v=>v.testBit i) ha;rw[op,AH,AA,AB];rw[AA] at h1;revert h1;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
lemma k5 {mz tm fm n a b:ℕ} {S:I ℕ} (d:O) (e:tm=T&&&mz) (h:fm=mz^^^tm) (r:n&&&mz=n) (ha:m7 tm fm n a) (hb:b∈S) :
   ∃ u∈C n (Im n S),V0 (tm&&&n) (fm&&&n) u (op d a b&&&n):=by
 rcases ha with w|h1
 · cases d;{refine z7 e h r (lI ?_);apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) w;rw[op,AG,AA,AA,AD];rw[AA,AD] at h2;revert h2;cases (tm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}
   {refine ⟨b&&&n,x8 hb,fun t x c=>?_,fun f _ c=>?_⟩;{have m:=congrArg (fun v=>v.testBit t) w;rw[AA,AD,x,CP] at m;simp only[op,AH,AA,AB,m,AK] at c ⊢;exact c};{simp only[op,AH,AA,AB,CR,CQ] at c ⊢;rcases c with ⟨_,q⟩|hnf;{exact lI q};{exact lR hnf}}}
 {cases d;{refine ⟨b&&&n,x8 hb,fun t _ c=>?_,fun f z c=>?_⟩;{simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.2,c.2⟩};{have j:=congrArg (fun v=>v.testBit f) h1;rw[AA,z,CP] at j;simp only[op,AG,AA,j,AN] at c ⊢;exact c}};{refine z7 e h r (lR ?_);apply tE;intro i;have h2:=congrArg (fun v=>v.testBit i) h1;rw[op,AH,AA,AB];rw[AA] at h2;revert h2;cases (fm&&&n).testBit i<;>cases a.testBit i<;>cases b.testBit i<;>decide}}
lemma F1 {tm fm n a b:ℕ} (h:∀ t,(tm&&&n).testBit t=true->b.testBit t=true->a.testBit t=true) :
  V0 (tm&&&n) (fm&&&n) (a&&&n) (op true a b&&&n):=by
 constructor;{intro t j c;simp only[op,AH,AA,AB,AE,AF] at c ⊢;exact ⟨c.1.elim id (h t j),c.2⟩};{intro f _ c;simp only[op,AH,AA,AB,CR,CQ] at c ⊢;rcases c with ⟨e,_⟩|hnf;{exact lI e};{exact lR hnf}}
lemma E3 {tm fm n a b:ℕ} (h:∀ f,(fm&&&n).testBit f=true->b.testBit f=false->a.testBit f=false) :
  V0 (tm&&&n) (fm&&&n) (a&&&n) (op false a b&&&n):=by
 constructor;{intro t _ c;simp only[op,AG,AA,AE] at c ⊢;exact ⟨c.1.1,c.2⟩};{intro f e c;simp only[op,AG,AA,CR] at c ⊢;rcases c with (haf|hbf)|hnf;{exact lI haf};{exact lI (h f e hbf)};{exact lR hnf}}
lemma Bi.kill_dom {mz tm fm n a b q:ℕ} {d:O} {S w:I ℕ} (e:tm=T&&&mz) (t:fm=mz^^^tm) (v:n&&&mz=n) (h:Bi R d a b S w) {u:ℕ} (hu:u∈C n (Im n S)) (j:V0 (tm&&&n) (fm&&&n) u (op d a b&&&n)) (hs:x9 Z0 n (tm&&&n) q (C n (Im n w))) :
  x9 Z0 n (tm&&&n) q (C n (Im n S)):=by
 have m:=eg e v;have r:=ac e t v;refine hs.dom_replace m r (W:=C n (Im n S)) ?_ ?_;{rintro x (⟨y,hy,rfl⟩|hx);{have c:=h.sub.2.2 hy;rw[CJ] at c;rcases c with rfl|hyS;{exact ⟨u,hu,j⟩};{exact ⟨y&&&n,x8 hyS,V0.refl _ _ _⟩}};{exact ⟨x,lR hx,V0.refl _ _ _⟩}};{rintro y (⟨z,_,rfl⟩|(rfl|rfl));{rw[AQ,AR]};{simp};{rw[AR]}}
lemma H7.const_dom {mz tm fm n:ℕ} (j:tm=T&&&mz) (m:fm=mz^^^tm) (z:n&&&mz=n) (fz:tm&&&n≠0) (b1:tm&&&n≠n) {k:ℕ} {S:I ℕ} (h:H7 R mz tm k S) :
  ∃ q,q+(S.filter (m7 tm fm n)).card≤k/\x9 Z0 n (tm&&&n) q (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (x8 (by simp))⟩
  rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;rw[hx];rintro (h0|h1);{exact fz (by rwa[← AQ,AR] at h0)};{apply b1;have a2:=ac j m z;apply tE;intro i;have a1:=congrArg (fun v=>v.testBit i) h1;have a0:=congrArg (fun v=>v.testBit i) a2;rw[AA] at a1 ⊢;rw[AA,AC,AA] at a0;cases bh:n.testBit i<;>cases b2:tm.testBit i<;>cases bs:fm.testBit i<;>simp_all}
 | @bi k d a b U b0 ax hl ih =>
  have w:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨b0,U,rfl,rfl,ax⟩;obtain ⟨q,hq,hs⟩:=ih (w.min hl hm).2;have hf:op d a b∉U:=fun h=>w.fresh hl hm (u6 _ _ (by simp[h]));have h1:(U.filter (m7 tm fm n)).card≤((insert (op d a b) U).filter (m7 tm fm n)).card:=Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _));have ca:=card_insert_le a (U.filter (m7 tm fm n));have cb:=card_insert_le b (U.filter (m7 tm fm n));by_cases r:m7 tm fm n a
  · obtain ⟨u,t,e⟩:=k5 (S:=insert a (insert b U)) d j m z r (fIo (Finset.mem_insert_self b U));refine ⟨q,?_,w.kill_dom j m z t e hs⟩;rw[CY,iL r,CY];by_cases c:m7 tm fm n b
    · rw[iL c];rw[CY,iL (m7.op2 d r c),card_insert_of_notMem (by simp[hf])] at hq
      have:=card_insert_le a (insert b (U.filter (m7 tm fm n)));omega
    {rw[iR c];omega}
  {rw[CY,iR r,CY];by_cases c:m7 tm fm n b;{obtain ⟨u,t,e⟩:=k5 (S:=insert a (insert b U)) d j m z c (Finset.mem_insert_self a (insert b U));rw[r9] at e;refine ⟨q,?_,w.kill_dom j m z t e hs⟩;rw[iL c];omega};{refine ⟨q+1,?_,w.im hs⟩;rw[iR c];omega}}
def Q4 (P:ℕ->ℕ->Prop):Prop:=∀ t f t' f':ℕ,P t f->P t' f'->P t f'
lemma V5 (x:ℕ):Q4 (x6 x):=fun _ _ _ _ h1 h2=>⟨h1.1,h2.2⟩
def KS (tm fm:ℕ) (D:I ℕ) (j:ℕ) (f:ℕ->ℕ->ℕ) (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ)
  (Pi:ℕ->ℕ->ℕ->Prop):Prop:=
 (∀ t i,TF tm fm t i->f t i∈D/\e (f t i) t i) /\
 (∀ x∈D,Q4 (e x)) /\
 (∀ x∈D,∀ t i,e x t i->x6 x t i) /\
 (∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,e x t i->e y t i->False) /\
 (∀ x∈D,1≤c x->∀ t i,e x t i->Pi (c x) t i) /\
 (∀ n,Q4 (Pi n)) /\
 (∀ n t i,1≤n->Pi n t i->∃ y∈D,1≤c y/\c y≤n/\e y t i) /\
 (∀ x∈D,c x≤j)
lemma KS.own {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ t i,TF tm fm t i->f t i∈D/\e (f t i) t i:=h.1
lemma KS.fk {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,Q4 (e x):=h.2.1
lemma KS.fp {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,∀ t i,e x t i->x6 x t i:=h.2.2.1
lemma KS.s1 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,e x t i->e y t i->False:=h.2.2.2.1
lemma KS.s2 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ x∈D,1≤c x->∀ t i,e x t i->Pi (c x) t i:=h.2.2.2.2.1
lemma KS.fq {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ n,Q4 (Pi n):=h.2.2.2.2.2.1
lemma KS.s3 {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi) : ∀ n t i,1≤n->Pi n t i->∃ y∈D,1≤c y/\c y≤n/\e y t i:=h.2.2.2.2.2.2.1
lemma KS.lab {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f e c Pi):∀ x∈D,c x≤j:=h.2.2.2.2.2.2.2
lemma KS.uq_env {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {r:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f r c Pi) {x t i:ℕ}
  (v:TF tm fm t i) (z:Uq D x t i):r x t i:=by
 obtain ⟨q,m⟩:=h.own t i v;have e:=h.fp _ q t i m;have w:f t i=x:=(by by_contra hne;exact z.2 _ q hne e);rwa[w] at m
lemma en {tg tm fm:ℕ} (e:∀ t,tm.testBit t=true->tg.testBit t=true) (j:∀ i,fm.testBit i=true->tg.testBit i=false) :
  KS tm fm {tg} 0 (fun _ _=>tg) (fun _ t i=>x6 tg t i) (fun _=>0) (fun _ _ _=>False):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i htf;exact ⟨by simp,e t htf.1,j i htf.2⟩};{intro x _;exact V5 tg};{intro x c t i h;rw[Finset.mem_singleton.1 c];exact h};{intro x c y m hxy;exact absurd ((Finset.mem_singleton.1 c).trans (Finset.mem_singleton.1 m).symm) hxy};{intro x _ h;simp at h};{intro n t i t' i' h;exact h.elim};{intro n t i _ h;exact h.elim};{intro x _;exact le_rfl}
def s6 (c:ℕ->ℕ) (x y:ℕ):ℕ:=if y=x then 1 else if c y=0 then 0 else c y+1
lemma k4 (c:ℕ->ℕ) (x:ℕ):s6 c x x=1:=by unfold s6;exact iL rfl
lemma g9 (c:ℕ->ℕ) (x y:ℕ) (h:y≠x) :
  (c y=0/\s6 c x y=0)\/(1≤c y/\s6 c x y=c y+1):=by
 unfold s6;rw[iR h];by_cases e:c y=0;{rw[iL e];exact lI ⟨e,rfl⟩};{rw[iR e];exact lR ⟨by omega,rfl⟩}
lemma KS.promote {tm fm:ℕ} {D:I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f a0 c Pi) (x:ℕ) (a1:x∈D) : KS tm fm D (j+1) f (fun y t i=>(y=x/\x6 x t i)\/(y≠x/\a0 y t i)) (s6 c x)
     (fun n t i=>(n=1/\x6 x t i)\/(2≤n/\Pi (n-1) t i)):=by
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
def R5 (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ):Prop:=(∀ t i,x6 x t i->e x t i)/\1≤c x/\(1≤c w->c x≤c w)
lemma u8 (e:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ) : R5 (fun y t i=>(y=x/\x6 x t i)\/(y≠x/\e y t i)) (s6 c x) w x:=⟨fun _ _ h=>lI ⟨rfl,h⟩,by rw[k4],fun h=>by rw[k4];exact h⟩
lemma V7 (j:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x y:ℕ) (e:y≠x) (m:w≠x) (h:R5 j c w y) :
   R5 (fun y t i=>(y=x/\x6 x t i)\/(y≠x/\j y t i)) (s6 c x) w y:=by
 obtain ⟨h1,h2,h3⟩:=h;refine ⟨fun t i r=>lR ⟨e,h1 t i r⟩,?_,?_⟩;{rcases g9 c x y e with ⟨_,q⟩|⟨_,q⟩<;>omega}
 · intro z
   rcases g9 c x y e with ⟨_,q⟩|⟨_,q⟩ <;>
    rcases g9 c x w m with ⟨_,v⟩|⟨_,v⟩<;>omega
lemma ep {tm fm:ℕ} {D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (r:KS tm fm D' j f e c Pi) (u v w:ℕ) (_huw:u≠w) (t:v≠w) (x:u≠v) (ka kb:O) (q:u∈D' ↔ ka=true) (m:v∈D' ↔ kb=true) : ∃ (j2:ℕ) (env2:ℕ->ℕ->ℕ->Prop) (z:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop), KS tm fm D' j2 f env2 z Pi2/\j2=j+((bif ka then 1 else 0)+(bif kb then 1 else 0)) /\
  (u∈D'->R5 env2 z w u)/\(v∈D'->R5 env2 z w v):=by
 cases ka<;>cases kb
 {exact ⟨j,e,c,Pi,r,rfl,fun h=>bN (q.1 h),fun h=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,r.promote v (m.2 rfl),rfl,fun h=>bN (q.1 h),fun _=>u8 e c w v⟩};{exact ⟨_,_,_,_,r.promote u (q.2 rfl),rfl,fun _=>u8 e c w u,fun h=>bN (m.1 h)⟩};{exact ⟨_,_,_,_,(r.promote u (q.2 rfl)).promote v (m.2 rfl),rfl, fun _=>V7 _ _ w v u x (Ne.symm t) (u8 e c w u),fun _=>u8 _ _ w v⟩}
lemma KS.step_c {tm fm:ℕ} {D D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {c0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f c0 c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D) (cx:u≠v) (cs:w∉D) (hw:w∈D') (d1:∀ x∈D',x≠w->x∈D) (cc:ℕ->ℕ->O) (cb:∀ t i,x6 w t i->cc t i=true->x6 u t i) (ca:∀ t i,x6 w t i->cc t i=false->x6 v t i) (d0:∀ (b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b) (c3:u∈D'->R5 c0 c w u) (c2:v∈D'->R5 c0 c w v) : ∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop),
     KS tm fm D j f2 env2 (fun x=>if x∈D' then c x else c w) Pi:=by
 classical
 have m:∀ x,x∈D'->(if x∈D' then c x else c w)=c x:=fun x hx=>iL hx;have z:∀ x,x∉D'->(if x∈D' then c x else c w)=c w:=fun x hx=>iR hx;refine ⟨fun t i=>if f t i=w then (bif cc t i then u else v) else f t i, fun x t i=>(x∈D'/\c0 x t i) \/ (x∉D'/\c0 w t i/\((x=u/\cc t i=true)\/(x=v/\cc t i=false))),?_⟩;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;{intro t i e1;obtain ⟨h1,h2⟩:=h.own t i e1;dsimp only;by_cases c4:f t i=w;{rw[iL c4];rw[c4] at h2;have ax:=h.fp w hw t i h2;cases bh:cc t i;{simp only[AG];refine ⟨hv,?_⟩;by_cases q:v∈D';{exact lI ⟨q,(c2 q).1 t i (ca t i ax bh)⟩};{exact lR ⟨q,h2,lR ⟨trivial,trivial⟩⟩}};{simp only[AH];refine ⟨hu,?_⟩;by_cases r:u∈D';{exact lI ⟨r,(c3 r).1 t i (cb t i ax bh)⟩};{exact lR ⟨r,h2,lI ⟨trivial,trivial⟩⟩}}};{rw[iR c4];exact ⟨d1 _ h1 c4,lI ⟨h1,h2⟩⟩}}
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
lemma KS.step {tm fm:ℕ} {D D':I ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {e:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f e c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D) (q:u≠v) (m:w∉D) (hw:w∈D') (ax:∀ x∈D',x≠w->x∈D) (cc:ℕ->ℕ->O) (a1:∀ t i,x6 w t i->cc t i=true->x6 u t i) (a0:∀ t i,x6 w t i->cc t i=false->x6 v t i) (a2:∀ (b:O) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b) (z:u∈D'->R5 e c w u) (r:v∈D'->R5 e c w v) : ∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ),KS tm fm D j f2 env2 c2 Pi:=let ⟨f2,env2,hK⟩:=h.step_c u v w hu hv q m hw ax cc a1 a0 a2 z r;⟨f2,env2,_,hK⟩
lemma H7.ks {m tg tm fm k:ℕ} {S:I ℕ} (cd:∀ t,tm.testBit t=true->tg.testBit t=true) (cm:∀ i,fm.testBit i=true->tg.testBit i=false) (hl:k6 R m tg k S) (hm:∀ q<k,¬ x9 Z0 m tg q (C m (S:Set ℕ))) : ∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (c5:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop),
    KS tm fm S j f c5 c Pi/\j+S.card=k+1:=by
 classical
 induction hl with
 | stop => exact ⟨0,_,_,_,_,en cd cm,by simp⟩
 | @bi k d a b U b0 cs hl ih =>
  have hb_bi:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨b0,U,rfl,rfl,cs⟩;obtain ⟨j,f,c5,c,Pi,hK,hj⟩:=ih (hb_bi.min hl hm).2;have a2:op d a b∉insert a (insert b U):=fun h=>hb_bi.fresh hl hm (u6 _ _ (by simpa using h));have ca:op d a b∉U:=fun h=>a2 (by simp[h]);have b2:a≠op d a b:=fun e=>a2 (by rw[← e];simp);have b1:b≠op d a b:=fun e=>a2 (by rw[← e];simp);rw[card_insert_of_notMem ca] at hj;set ka:=decide (a∈U);set kb:=decide (b∈U);have cc:a∈insert (op d a b) U ↔ ka=true:=(by simp only[CJ,b2,CM,ka,CL]);have cb:b∈insert (op d a b) U ↔ kb=true:=(by simp only[CJ,b1,CM,kb,CL]);obtain ⟨j2,env2,c2,Pi2,c1,v,bs,bh⟩:=ep hK a b (op d a b) b2 b1 b0 ka kb cc cb;have c4:∀ x∈insert (op d a b) U,x≠op d a b->x∈insert a (insert b U):=fun x hx ch=>(by rcases fI1 hx with h|h;{exact absurd h ch};{simp[h]})
  have c0:∃ (f2:ℕ->ℕ->ℕ) (env3:ℕ->ℕ->ℕ->Prop) (c3:ℕ->ℕ),
      KS tm fm (insert a (insert b U)) j2 f2 env3 c3 Pi2:=by
    cases d
    · refine c1.step a b (op false a b) (by simp) (by simp) b0 a2 (Finset.mem_insert_self _ _) c4 (fun _ i=>!(a.testBit i)) ?_ ?_ (fun _ _ _ _ _ _ h2=>h2) bs bh;{intro t i r ax;simp only[op,x6,AG,AA,AE,CR] at r;exact ⟨r.1.1,by cases h:a.testBit i<;>simp_all⟩}
      · intro t i r ax;simp only[op,x6,AG,AA,AE,CR] at r;have cx:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
        exact ⟨r.1.2,r.2.resolve_left (by simp[cx])⟩
    {refine c1.step a b (op true a b) (by simp) (by simp) b0 a2 (Finset.mem_insert_self _ _) c4 (fun t _=>a.testBit t) ?_ ?_ (fun _ _ _ _ _ h1 _=>h1) bs bh;{intro t i r ax;simp only[op,x6,AH,AB,AF,CQ] at r;exact ⟨ax,r.2.1⟩};{intro t i r ax;simp only[op,x6,AH,AB,AF,CQ] at r;exact ⟨r.1.resolve_left (by simp[ax]),r.2.2⟩}}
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
 (∀ x∈S,x∉P->c x=0\/(e=true/\c x=h))
lemma x3 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S v:I ℕ} (ch:∀ t,tm.testBit t=true->tg.testBit t=true) (cx:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:H7 R m tg (k0+1) S) (hb:Bi R d a b S v) (hl:k6 R m tg k0 v) : ∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (z:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop) (j2:ℕ) (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop), j+v.card=k0+1 /\ KS tm fm v j f z c Pi /\ j2=j+((bif decide (a∈v) then 1 else 0)+(bif decide (b∈v) then 1 else 0)) /\ KS tm fm S j2 f2 env2 c2 Pi2 /\ (a∈v->b∉v->∀ x∈S,x≠a->c2 x=0\/2≤c2 x) /\
     (a∈v->b∈v->∀ x∈S,x≠a->x≠b->c2 x=0\/3≤c2 x):=by
 classical
 obtain ⟨c3,U,e1,e2,_⟩:=id hb;obtain ⟨j,f,z,c,Pi,hK,hj⟩:=H7.ks ch cx hl (hb.min hl hm.2).2;have b2:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have c5:a≠op d a b:=fun e=>b2 (by rw[← e,e1];simp);have c4:b≠op d a b:=fun e=>b2 (by rw[← e,e1];simp);have cb:a∈S:=(by rw[e1];simp);have ca:b∈S:=(by rw[e1];simp);have c0:op d a b∈v:=(by rw[e2];simp);have cc:∀ x∈v,x≠op d a b->x∈S:=fun x hx cm=>(by rw[e2] at hx;rw[e1];rcases fI1 hx with h|h;exact absurd h cm;simp[h])
 have a0:∀ {j2:ℕ} {env2:ℕ->ℕ->ℕ->Prop} {c2:ℕ->ℕ} {Pi2:ℕ->ℕ->ℕ->Prop}, KS tm fm v j2 f env2 c2 Pi2 -> (a∈v->R5 env2 c2 (op d a b) a)->(b∈v->R5 env2 c2 (op d a b) b) ->
     ∃ f3 env3,KS tm fm S j2 f3 env3 (fun x=>if x∈v then c2 x else c2 (op d a b)) Pi2:=by
   intro j2 env2 c2 Pi2 a1 bs bh;cases d
   · exact a1.step_c a b (op false a b) cb ca c3 b2 c0 cc (fun _ i=>!(a.testBit i))
      (fun t i q b1=>by
       simp only[op,x6,AG,AA,AE,CR] at q
       exact ⟨q.1.1,by cases h:a.testBit i<;>simp_all⟩)
      (fun t i q b1=>by
       simp only[op,x6,AG,AA,AE,CR] at q;have d1:a.testBit i=true:=(by cases h:a.testBit i<;>simp_all)
       exact ⟨q.1.2,q.2.resolve_left (by simp[d1])⟩)
      (fun _ _ _ _ _ _ h2=>h2) bs bh
   · exact a1.step_c a b (op true a b) cb ca c3 b2 c0 cc (fun t _=>a.testBit t)
      (fun t i q b1=>by
       simp only[op,x6,AH,AB,AF,CQ] at q
       exact ⟨b1,q.2.1⟩)
      (fun t i q b1=>by
       simp only[op,x6,AH,AB,AF,CQ] at q
       exact ⟨q.1.resolve_left (by simp[b1]),q.2.2⟩)
      (fun _ _ _ _ _ h1 _=>h1) bs bh
 by_cases r:a∈v<;>by_cases w:b∈v
 · have a1:=(hK.promote a r).promote b w;let ax:ℕ->ℕ->ℕ->Prop:=fun y t i=>(y=a/\x6 a t i)\/(y≠a/\z y t i)
   have bs:a∈v->R5 (fun y t i=>(y=b/\x6 b t i)\/(y≠b/\ax y t i)) (s6 (s6 c a) b) (op d a b) a:=fun _ =>
     V7 ax (s6 c a) (op d a b) b a c3 (Ne.symm c4) (u8 z c (op d a b) a)
   have bh:b∈v->R5 (fun y t i=>(y=b/\x6 b t i)\/(y≠b/\ax y t i)) (s6 (s6 c a) b) (op d a b) b:=fun _ =>
     u8 ax (s6 c a) (op d a b) b
   obtain ⟨f3,env3,a2⟩:=a0 a1 bs bh;refine ⟨j,f,z,c,Pi,j+2,f3,env3,_,_,hj,hK,by simp[r,w],a2, fun _ cs=>absurd w cs,fun _ _ x _ c1 cd=>?_⟩;by_cases b0:x∈v;{rw[iL b0];rcases g9 (s6 c a) b x cd with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases g9 c a x c1 with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
   {rw[iR b0];rcases g9 (s6 c a) b (op d a b) (Ne.symm c4) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{rcases g9 c a (op d a b) (Ne.symm c5) with ⟨_,h2⟩|⟨_,h2⟩<;>omega}}
 {have a1:=hK.promote a r;obtain ⟨f3,env3,a2⟩:=a0 a1 (fun _=>u8 z c (op d a b) a) (fun h=>absurd h w);refine ⟨j,f,z,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,w],a2, fun _ _ x _ c1=>?_,fun _ d0=>absurd d0 w⟩;by_cases b0:x∈v;{rw[iL b0];rcases g9 c a x c1 with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}};{rw[iR b0];rcases g9 c a (op d a b) (Ne.symm c5) with ⟨_,h1⟩|⟨_,h1⟩;{exact lI h1};{exact lR (by omega)}}};{have a1:=hK.promote b w;obtain ⟨f3,env3,a2⟩:=a0 a1 (fun h=>absurd h r) (fun _=>u8 z c (op d a b) b);exact ⟨j,f,z,c,Pi,j+1,f3,env3,_,_,hj,hK,by simp[r,w],a2, fun h=>absurd h r,fun h=>absurd h r⟩};{obtain ⟨f3,env3,a2⟩:=a0 hK (fun h=>absurd h r) (fun h=>absurd h w);exact ⟨j,f,z,c,Pi,j,f3,env3,_,_,hj,hK,by simp[r,w],a2, fun h=>absurd h r,fun h=>absurd h r⟩}
lemma x4 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (b0:∀ t,tm.testBit t=true->tg.testBit t=true) (bs:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:H7 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:k6 R m tg k0 S') (c0:S.card=k0+1) (q:a∈S') (v:b∉S') :
  ∃ f c4 c Pi,s7 tm fm S {a} false 1 f c4 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have w:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have ax:op d a b∉U:=fun h=>w (by rw[e1];simp[h]);have a2:a≠op d a b:=fun e=>w (by rw[← e,e1];simp);have c3:a∈U:=(by rw[e2,CJ] at q;exact q.resolve_left a2);have c1:b∉U:=fun h=>v (by rw[e2];simp[h]);have z:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c3]);rw[e2,eS,card_insert_of_notMem ax,card_insert_of_notMem c1]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bh,a0,b2,_⟩:=x3 b0 bs hm hb hl;simp only[q,v,decide_true,decide_false,AH,AG] at bh;have r:j2=1:=(by omega);subst r;refine ⟨f2,env2,c2,Pi2,a0,fun h=>bN h,fun x hx a1=>?_⟩;have b1:x≠a:=fun e=>a1 (by simp[e]);have c5:=a0.lab x hx;rcases b2 q v x hx b1 with h0|hge;{exact lI h0};{omega}
lemma L0 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (b1:∀ t,tm.testBit t=true->tg.testBit t=true) (c0:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:H7 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:k6 R m tg k0 S') (c1:k0≤S.card) (v:a∈S') (z:b∉S') :
  ∃ f c5 c Pi,s7 tm fm S {a} true 2 f c5 c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have a0:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have b0:op d a b∉U:=fun h=>a0 (by rw[e1];simp[h]);have ax:a≠op d a b:=fun e=>a0 (by rw[← e,e1];simp);have c4:a∈U:=(by rw[e2,CJ] at v;exact v.resolve_left ax);have c3:b∉U:=fun h=>z (by rw[e2];simp[h]);have a1:S'.card=S.card:=(by have eS:S=insert b U:=(by rw[e1,insert_comm,insert_eq_of_mem c4]);rw[e2,eS,card_insert_of_notMem b0,card_insert_of_notMem c3]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,bs,q,bh,_⟩:=x3 b1 c0 hm hb hl;simp only[v,z,decide_true,decide_false,AH,AG] at bs;have r:j2≤2:=(by omega);have w:KS tm fm S 2 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,fun x hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,w,fun _=>by omega,fun x hx a2=>?_⟩;have b2:x≠a:=fun e=>a2 (by simp[e]);have ca:=w.lab x hx;rcases bh v z x hx b2 with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
lemma X5 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (bh:∀ t,tm.testBit t=true->tg.testBit t=true) (c1:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:H7 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:k6 R m tg k0 S') (c3:S.card=k0) (r:a∈S') (q:b∈S') :
  ∃ f ca c Pi,s7 tm fm S ({a,b}:I ℕ) false 2 f ca c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have w:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have b2:op d a b∉U:=fun h=>w (by rw[e1];simp[h]);have b1:a≠op d a b:=fun e=>w (by rw[← e,e1];simp);have b0:b≠op d a b:=fun e=>w (by rw[← e,e1];simp);have c5:a∈U:=(by rw[e2,CJ] at r;exact r.resolve_left b1);have c4:b∈U:=(by rw[e2,CJ] at q;exact q.resolve_left b0);have a0:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c4,insert_eq_of_mem c5]);rw[e2,eS,card_insert_of_notMem b2]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,c0,a1,_,bs⟩:=x3 bh c1 hm hb hl;simp only[r,q,decide_true,AH] at c0;have z:j2=2:=(by omega);subst z;refine ⟨f2,env2,c2,Pi2,a1,fun h=>bN h,fun x hx v=>?_⟩;have ax:x≠a:=fun e=>v (by simp[e]);have a2:x≠b:=fun e=>v (by simp[e]);have cb:=a1.lab x hx;rcases bs r q x hx ax a2 with h0|hge;{exact lI h0};{omega}
lemma X4 {m tg tm fm k0:ℕ} {d:O} {a b:ℕ} {S S':I ℕ} (bs:∀ t,tm.testBit t=true->tg.testBit t=true) (c3:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:H7 R m tg (k0+1) S) (hb:Bi R d a b S S') (hl:k6 R m tg k0 S') (c4:k0≤S.card+1) (w:a∈S') (v:b∈S') :
  ∃ f cb c Pi,s7 tm fm S ({a,b}:I ℕ) true 3 f cb c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb;have a1:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));have bh:op d a b∉U:=fun h=>a1 (by rw[e1];simp[h]);have b2:a≠op d a b:=fun e=>a1 (by rw[← e,e1];simp);have b1:b≠op d a b:=fun e=>a1 (by rw[← e,e1];simp);have ca:a∈U:=(by rw[e2,CJ] at w;exact w.resolve_left b2);have c5:b∈U:=(by rw[e2,CJ] at v;exact v.resolve_left b1);have a2:S'.card=S.card+1:=(by have eS:S=U:=(by rw[e1,insert_eq_of_mem c5,insert_eq_of_mem ca]);rw[e2,eS,card_insert_of_notMem bh]);obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,c1,q,_,c0⟩:=x3 bs c3 hm hb hl;simp only[w,v,decide_true,AH] at c1;have r:j2≤3:=(by omega);have a0:KS tm fm S 3 f2 env2 c2 Pi2:=⟨q.own,q.fk,q.fp,q.s1,q.s2,q.fq,q.s3,fun x hx=>lTr (q.lab x hx) r⟩;refine ⟨f2,env2,c2,Pi2,a0,fun _=>by omega,fun x hx z=>?_⟩;have b0:x≠a:=fun e=>z (by simp[e]);have ax:x≠b:=fun e=>z (by simp[e]);have cc:=a0.lab x hx;rcases c0 w v x hx b0 ax with h0|hge;{exact lI h0};{exact lR ⟨rfl,by omega⟩}
inductive B8 (R : ℕ->ℕ) (m tg : ℕ) : ℕ->I ℕ->I ℕ->Prop
 | stop:B8 R m tg 0 {tg} ∅
 | bi {k:ℕ} {d:O} {a b:ℕ} {U G:I ℕ}:a≠b ->
  B8 R m tg k (insert (op d a b) U) G ->
  B8 R m tg (k+1) (insert a (insert b U))
   (if R a≠0/\R b≠0 then insert (j8 (R a) (R b) d) G else G)
lemma k6.toG {m tg k:ℕ} {S:I ℕ} (h:k6 Z0 m tg k S):∃ G,B8 R m tg k S G:=by
 induction h with
 | stop => exact ⟨∅,.stop⟩
 | bi c _ _ ih => obtain ⟨G,e⟩:=ih;exact ⟨_,.bi c e⟩
lemma B8.toZ0 {m tg k:ℕ} {S G:I ℕ} (h:B8 R m tg k S G):k6 Z0 m tg k S:=by
 induction h with
 | stop => exact .stop
 | bi hab _ ih => exact .bi hab (U5 _ _ _) ih
lemma B8.toR {m tg k:ℕ} {S G:I ℕ} (h:B8 R m tg k S G) (c:G=∅):k6 R m tg k S:=by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl q => by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;exact absurd c (Finset.insert_ne_empty _ _)};{rw[iR j] at c;have e:Al R d a b:=(by by_contra hc;simp only[Al,not_or] at hc;exact j hc);exact .bi hab e (q c)}
lemma B8.toLiveL {lb m tg k:ℕ} {S G:I ℕ} (h:B8 R m tg k S G) (c:∀ g∈G,lb≤g) :
  B7 R lb m tg k S:=by
 induction h with
 | stop => exact .stop
 | @bi k d a b U G' hab hl q => by_cases j:R a≠0/\R b≠0;{rw[iL j] at c;refine .bi hab (lR (lR (c _ (by simp)))) (q fun g r=>c g (by simp[r]))};{rw[iR j] at c;have e:R a=0\/R b=0:=(by by_contra hc;push Not at hc;exact j hc);exact .bi hab (e.imp id lI) (q c)}
lemma T2 {R:ℕ->ℕ} (fx:∀ x,R x≤15) (r:∀ x y,R x≠0->R x=R y->x=y) {m tg k:ℕ} {S G:I ℕ} (hl:B8 R m tg k S G) (hm:∀ q<k,¬ x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) (hG:G.Nonempty) : ∃ t d a b S1,k=t+1/\R a≠0/\R b≠0/\j8 (R a) (R b) d=G.min' hG /\
    Bi Z0 d a b S S1/\B8 R m tg t S1 (G.erase (G.min' hG)):=by
 classical
 induction hl with
 | stop => simp at hG
 | @bi k d0 a b U G' b1 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have bs:op d0 a b∉C m (Q ∪ ((insert a (insert b U):I ℕ):Set ℕ)):=(by intro hg;apply hm k (by omega);refine hl.toZ0.sol.mono le_rfl fun x hx=>?_;simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;exact hg;exact lI (lR (by simp[hx])));have c4:op d0 a b∉U:=fun h=>bs (lI (lR (by simp[h])));have c0:R (op d0 a b)=0:=(by by_contra h;exact bs (lI (lI h)));have a0:∀ q<k,¬ x9 Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:I ℕ):Set ℕ))):=(by intro q hq hs;refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (lI (lR (by simp))) (lI (lR (by simp))) (U5 _ _ _) (hs.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{simp only[coe_insert,CZ,mem_coe] at hx;rcases hx with rfl|hx;exact lI rfl;exact lR (lI (lR (by simp[hx])))};{exact lR (lR hx)})
  have swap_xy:∀ {t:ℕ} {d:O} {x y:ℕ} {V G1:I ℕ}, k=t+1->R x≠0->R y≠0->x≠y -> insert (op d0 a b) U=insert x (insert y V) -> B8 R m tg t (insert (op d x y) V) G1 -> ∃ S1',Bi Z0 d x y (insert a (insert b U)) S1' /\
        B8 R m tg (t+1) S1' (if R a≠0/\R b≠0 then insert (j8 (R a) (R b) d0) G1 else G1):=by
    intro t d x y V G1 _ hx hy v e1 j;set o:=op d0 a b with ho;have nx:x≠o:=fun e=>hx (e▸c0);have ny:y≠o:=fun e=>hy (e▸c0)
    have c2:o∈V:=by
      have:o∈insert x (insert y V):=(by rw[← e1];simp)
      simp at this;rcases this with h|h|h;{exact absurd h.symm nx};{exact absurd h.symm ny};{exact h}
    have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o;{subst hz;simp[c4,Ne.symm nx,Ne.symm ny]}
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[CJ,hz,CM,CK,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
    refine ⟨insert a (insert b (insert (op d x y) (V.erase o))), ⟨v,insert a (insert b (V.erase o)),?_,?_,U5 _ _ _⟩,?_⟩;{rw[eU];ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])}
    {ext z;simp only[CJ];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])}
    · refine .bi b1 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=(by rw[insert_comm,← ho,Finset.insert_erase c2])
      rw[this];exact j
  by_cases w:R a≠0/\R b≠0
  · simp only[iL w] at hG ⊢;set g0:=j8 (R a) (R b) d0;by_cases c1:G'=∅;{subst c1;have c:({g0}:I ℕ).min' hG=g0:=Finset.min'_singleton g0;refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,w.1,w.2,c.symm,⟨b1,U,rfl,rfl,U5 _ _ _⟩,?_⟩;have b0:({g0}:I ℕ).erase (({g0}:I ℕ).min' hG)=∅:=(by rw[c];simp);change B8 R m tg k (insert (op d0 a b) U) (({g0}:I ℕ).erase (({g0}:I ℕ).min' hG));rw[b0];exact hl}
    · have b2:G'.Nonempty:=Finset.nonempty_iff_ne_empty.2 c1;set g':=G'.min' b2;rcases Nat.lt_trichotomy g0 g' with c3|heq|hgt
      · have c:(insert g0 G').min' hG=g0:=by
          apply le_antisymm;{exact min'_le _ _ (by simp)};{exact Finset.le_min' _ _ _ fun z hz=>(by rcases fI1 hz with rfl|hz;{exact le_rfl};{exact lTr (le_of_lt c3) (min'_le _ _ hz)})}
        have bh:g0∉G':=fun hm=>by have:=min'_le G' g0 hm;omega
        refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,w.1,w.2,c.symm,⟨b1,U,rfl,rfl,U5 _ _ _⟩,?_⟩;rw[c,Finset.erase_insert bh];exact hl
      · exfalso;obtain ⟨t,d,x,y,S1,rfl,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨rfl,⟨e1',e2'⟩|⟨e1',e2'⟩⟩:=bj (fx a) (fx b) (fx x) (fx y) (heq.trans a2.symm)
        · have e1a:a=x:=r a x w.1 e1';have e2b:b=y:=r b y w.2 e2';subst e1a e2b;refine a0 t (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert a (insert b V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
        · have e1a:a=y:=r a y w.1 e1';have e2b:b=x:=r b x w.2 e2';subst e1a e2b;rw[r9 d0 b a] at j;refine a0 t (by omega) (j.toZ0.sol.mono le_rfl fun z hz=>?_);simp only[coe_insert,CZ,mem_coe] at hz;rcases hz with rfl|hz;{exact lI (lR (by simp))}
          · have:z∈insert b (insert a V):=fIo (fIo hz)
            rw[← e1] at this;exact lI (lR this)
      · have c:(insert g0 G').min' hG=g':=by
          apply le_antisymm;{exact min'_le _ _ (fIo (Finset.min'_mem _ _))};{exact Finset.le_min' _ _ _ fun z hz=>(by rcases fI1 hz with rfl|hz;{exact le_of_lt hgt};{exact min'_le _ _ hz})}
        obtain ⟨t,d,x,y,S1,hk,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 b2;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy v e1 j;rw[iL w] at a1;have b0:(insert g0 G').erase ((insert g0 G').min' hG)=insert g0 (G'.erase g'):=(by rw[c,Finset.erase_insert_of_ne (ne_of_gt hgt)]);refine ⟨t+1,d,x,y,S1',by omega,hx,hy,a2.trans c.symm,ax,b0▸a1⟩
  {simp only[iR w] at hG ⊢;obtain ⟨t,d,x,y,S1,hk,hx,hy,a2,⟨v,V,e1,rfl,_⟩,j⟩:=ih a0 hG;obtain ⟨S1',ax,a1⟩:=swap_xy hk hx hy v e1 j;rw[iR w] at a1;exact ⟨t+1,d,x,y,S1',by omega,hx,hy,a2,ax,a1⟩}
end CoreTheory
section Packed
def pk:ℕ->(ℕ->ℕ)->ℕ
 | 0,_ => 0
 | n+1,f => (pk n (fun j => f (j+1)))*16+f 0
lemma A2 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j<n,f j=g j):pk n f=pk n g:=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  simp only[pk,h 0 (zero_lt_succ n)]
  congr 2;exact ih fun j c=>h (j+1) (Nat.succ_lt_succ c)
lemma bz {n:ℕ} {f g:ℕ->ℕ}:pk n f+pk n g=pk n (fun j=>f j+g j):=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih => simp only[pk];rw[← ih (f:=fun j=>f (j+1)) (g:=fun j=>g (j+1))];omega
lemma V8 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j<n,g j≤f j) :
  pk n f-pk n g=pk n (fun j=>f j-g j):=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  have q:=h 0 (zero_lt_succ n);have h1:=ih (f:=fun j=>f (j+1)) (g:=fun j=>g (j+1)) (fun j c=>h (j+1) (Nat.succ_lt_succ c))
  have e:pk n (fun j=>g (j+1))≤pk n (fun j=>f (j+1)):=by
   have:=bz (n:=n) (f:=fun j=>g (j+1)) (g:=fun j=>f (j+1)-g (j+1))
   have m:pk n (fun j=>g (j+1)+(f (j+1)-g (j+1)))=pk n (fun j=>f (j+1)):=A2 fun j c=>by have:=h (j+1) (Nat.succ_lt_succ c);omega
   omega
  simp only[pk];omega
lemma Y0 (q r i:ℕ) (j:r<16) :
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
lemma m6 {n:ℕ} {f:ℕ->ℕ} (hb:∀ j<n,f j<16) (i:ℕ) :
  (pk n f).testBit i=if i/4<n then (f (i/4)).testBit (i %4) else false:=by
 induction n generalizing f i with
 | zero => simp[pk]
 | succ n ih => have v:=hb 0 (zero_lt_succ n);simp only[pk];rw[Y0 _ _ _ v];by_cases c:i<4;{have r:i/4=0:=nDL c;have h:i %4=i:=nML c;simp[c,r,h]};{rw[iR c,ih (fun j t=>hb (j+1) (Nat.succ_lt_succ t)) (i-4)];have q:i/4=(i-4)/4+1:=(by omega);have e:i %4=(i-4) %4:=(by omega);rw[q,e];by_cases m:(i-4)/4<n<;>simp[m]}
lemma bx {n:ℕ} {f g:ℕ->ℕ} (c:∀ j<n,f j<16) (h:∀ j<n,g j<16) :
  pk n f&&&pk n g=pk n (fun j=>f j&&&g j):=by
 apply tE;intro i;rw[AA,m6 c,m6 h,m6 (fun j e=>lLT Nat.and_le_left (c j e))];split_ifs<;>simp
lemma Z2 {k:ℕ} (c:k<4) (h:(8:ℕ).testBit k=true):k=3:=by
 have:∀ j:Fin 4,(8:ℕ).testBit j.val=true->j.val=3:=(by decide)
 exact this ⟨k,c⟩ h
lemma J8 {n:ℕ} {f:ℕ->ℕ} (c:∀ j<n,f j<16) :
   (pk n f&&&pk n (fun _=>8)=pk n (fun _=>8)) ↔ ∀ j<n,8≤f j:=by
 rw[bx c (fun _ _=>by omega)];constructor
 · intro h j r;have hb:=congrArg (fun x=>x.testBit (4*j+3)) h
   rw[m6 (fun k q=>lLT Nat.and_le_left (c k q)),
    m6 (fun _ _=>by omega)] at hb
   have z:(4*j+3)/4=j:=(by omega);have e:(4*j+3) %4=3:=(by omega);rw[z,e,iL r,iL r] at hb;simp only[AA] at hb;have h8:(8:ℕ).testBit 3=true:=(by decide);rw[h8,CP] at hb;have m:=c j r;have v:(f j)/8 %2=1:=(by rw[AX] at hb;simpa using hb);omega
 · intro h;apply tE;intro i
   rw[m6 (fun k q=>lLT Nat.and_le_left (c k q)),
    m6 (fun _ _=>by omega)]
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
def st (n:ℕ) (f:ℕ->O):O:=Nat.rec (motive:=fun _=>O) (f 0) (fun m _=>f (Nat.succ m)) n
def bv {α:Type} (n:ℕ) (f:ℕ->α):α:=Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
def hb (H k:ℕ):O:=beq (land (shiftRight H k) 1) 1
def r5 (ra rb:ℕ) (d:O):ℕ:= rec (add (add (shiftLeft rb 5) (shiftLeft ra 1)) (rec 0 1 d)) (add (add (shiftLeft ra 5) (shiftLeft rb 1)) (rec 0 1 d)) (ble ra rb)
def af (n:ℕ) (chunk:ℕ) (e:J ℕ):J ℕ:= Nat.rec (motive:=fun _=>ℕ->J ℕ->J ℕ) (fun _ a=>a) (fun _ h c a => rec (bv (land c 0x1fffffffffffffff) fun w => bv (shiftRight c 61) fun c' => rec (w :: h c' a) a (beq w 0)) a (beq c 0)) n chunk e
def unpackOrc (chunks:J ℕ):J ℕ:= List.rec (motive:=fun _=>J ℕ) [] (fun ch _ c=>af 16 ch c) chunks
def GC:ℕ:=25
def GS:ℕ:=26
def ja:ℕ:=52
def gz:ℕ:=104
def gy:ℕ:=208
def gu:ℕ:=416
def GAllY:ℕ:=0x1ffffff
def gv:ℕ:=0x7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff7fffffdffffff
def jb:ℕ:=0x800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000800000200000080000020000008000002000000
def e5 (u:ℕ):ℕ:= bv (lor u (shiftRight u gu)) fun u => bv (lor u (shiftRight u gy)) fun u => bv (lor u (shiftRight u gz)) fun u => bv (lor u (shiftRight u ja)) fun u => land (lor u (shiftRight u GS)) GAllY
def a9 (u:ℕ):ℕ:= shiftRight (land (add u gv) jb) GC
def F8 (c:ℕ) (v:J WS):ℕ->ℕ->P2:= List.rec (motive:=fun _=>ℕ->ℕ->P2) P2.mk (fun w _ j e h => bv (lor h (land e w.sp)) fun z2' => rec (bv (lor e w.sp) fun z1'=>j z1' z2') ⟨c,c⟩ (beq z2' c)) v
def m0 (o:ℕ) (v:J WS) (k:J XS->O):O:= List.rec (motive:=fun _=>(J XS->O)->O) (fun k=>k []) (fun w _ h k => st (land w.sp o) fun u => rec (st (a9 u) fun e => st (Nat.mod e GAllY) fun xc => st (e5 u) fun y => h fun c=>k (⟨w,xc,y,e⟩ :: c)) (h fun c=>k (⟨w,0,0,0⟩ :: c)) (beq u 0)) v k
def L1 (v:J WS) (k:J XS->O):O:= List.rec (motive:=fun _=>(J XS->O)->O) (fun k=>k []) (fun w _ e k=>e fun c=>k (⟨w,0,0,0⟩ :: c)) v k
def m8 (c:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (k:J XS->O):O:= P2.rec (motive:=fun _=>O) (fun e h => rec (ret cur ws) (st (xor e h) fun o => rec (m0 o v k) (L1 v k) (beq o 0)) (beq e c)) (F8 c v 0 0)
def v9 (a b:XS):O:= rec (rec true false (beq (land a.y b.y) 0)) false (beq (land a.x b.x) 0)
def B3 (a:XS) (m:J XS):O:= List.rec (motive:=fun _=>O) false (fun u _ c=>rec c true (v9 a u)) m
def an (e:J XS):J XS->O:= List.rec (motive:=fun _=>J XS->O) (fun _=>false) (fun a _ c m => rec (rec (c (a :: m)) true (B3 a m)) (c m) (beq a.x 0)) e
def g6 (x y:J XS):J XS:= List.rec (motive:=fun _=>J XS) y (fun e _ c=>e :: c) x
def m4 (a c:ℕ) (h:J XS):J XS->O:= List.rec (motive:=fun _=>J XS->O) (fun _=>true) (fun u _ e m => rec (rec (rec (rec (e (u :: m)) false (B3 u m)) (e m) (beq u.x 0)) (e m) (beq u.w.tt c)) (e m) (beq u.w.tt a)) h
def u7 (a:ℕ) (h:J XS):J XS->J XS->(J XS->J XS->O)->O:= List.rec (motive:=fun _=>J XS->J XS->(J XS->J XS->O)->O) (fun p r k=>k p r) (fun e _ c p r k=>rec (c p (e :: r) k) (c (e :: p) r k) (beq e.w.tt a)) h
def D9 (a c:ℕ) (j:J XS):J XS->J XS->(J XS->J XS->O)->O:= List.rec (motive:=fun _=>J XS->J XS->(J XS->J XS->O)->O) (fun p r k=>k p r) (fun e _ h p r k => rec (rec (h p (e :: r) k) (h (e :: p) r k) (beq e.w.tt c)) (h (e :: p) r k) (beq e.w.tt a)) j
def z3 (onOdd:O) (k:J H9->O) (f:XS) (h:J H9):J XS->J XS->J H9->O:= List.rec (motive:=fun _=>J XS->J XS->J H9->O) (fun a b r=>k (⟨a,b⟩ :: r)) (fun c _ e a b r => rec (rec (e a b (c :: r)) (e (g6 c.a a) (g6 c.b b) r) (B3 f c.b)) (rec (e (g6 c.b a) (g6 c.a b) r) onOdd (B3 f c.b)) (B3 f c.a)) h
def s9 (j:J H9):J XS->J H9->(J XS->J H9->O)->O:= List.rec (motive:=fun _=>J XS->J H9->(J XS->J H9->O)->O) (fun free e k=>k free e) (fun c _ h free e k => List.rec (motive:=fun _=>O) (h (g6 c.a free) e k) (fun _ _ _=>h free (c :: e) k) c.b) j
def g3 (e:J H9) (F:ℕ->ℕ->O):O:=
 match e with
 | [] => F 1 1
 | [c] =>
  match c.a,c.b with
  | [a0],[b0] => F a0.w.tt b0.w.tt
  | [a0],_ :: _ :: _ => F a0.w.tt 0
  | _ :: _ :: _,[b0] => F b0.w.tt 0
  | _,_ => F 0 0
 | _ :: _ :: _ => F 0 0
def g1 (c e t:ℕ):O:= rec (rec (beq t e) true (beq t c)) true (beq c 1)
def n7 (F:ℕ->ℕ->O) (onOdd:O):J XS->J H9->O:= List.rec (motive:=fun _=>J H9->O) (fun c=>s9 c [] [] fun _ h=>g3 h F) (fun f _ e c => rec (z3 onOdd e f c [f] [] []) (e c) (beq f.x 0))
def B1 (c m:ℕ) (e n:ℕ) (q:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (F:ℕ->ℕ->ℕ->ℕ->J ℕ->O):O:= rec (rec (F 0 1 1 cur ws) (n7 (fun r t=>F (rec 0 1 (beq r 0)) r t cur ws) (ret cur ws) q []) (beq (add n 1) e)) (rec (F 0 1 1 cur ws) (ret cur ws) (an q [])) (beq n e)
def r7 (c uf:ℕ) (v:J WS):O:= List.rec (motive:=fun _=>O) false (fun w _ e => rec e (rec e true (beq (land uf w.f) uf)) (beq (land c w.tc) c)) v
def A8 (h uf q m j:ℕ) (P:J J0) (k:ℕ->ℕ->O):ℕ->ℕ->O:= List.rec (motive:=fun _=>ℕ->ℕ->O) k (fun e _ c gc fm => J0.rec (motive:=fun _=>O) (fun ptm pfm w => rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m pfm) 0)) (c gc (add fm w)) (beq (land q pfm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def D5 (h uf q m j:ℕ) (P:J J0) (k:ℕ->ℕ->O):ℕ->ℕ->O:= List.rec (motive:=fun _=>ℕ->ℕ->O) k (fun e _ c gc fm => J0.rec (motive:=fun _=>O) (fun ptm pfm w => rec (rec (rec (c gc (add fm w)) (rec (rec (c gc fm) (c gc (add fm w)) (beq (land m ptm) 0)) (c gc (add fm w)) (beq (land q ptm) 0)) (beq (land j w) 0)) (c (add gc w) (add fm w)) (beq (land uf pfm) 0)) (c (add gc w) (add fm w)) (beq (land h ptm) 0)) e) P
def cr (ls a b s:ℕ):O:= rec (rec (rec (ble (Nat.succ ls) s) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def Q7 (x:ℕ) (v:J WS):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h []) (fun w _ c h=>rec (c (fun r=>h (w :: r))) (c h) (beq w.tt x)) v
def dp (x y:ℕ) (v:J WS):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h []) (fun w _ c h=>rec (rec (c (fun r=>h (w :: r))) (c h) (beq w.tt y)) (c h) (beq w.tt x)) v
def dr (o:WS) (v:J WS) (onDup:O):(J WS->O)->O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun h=>h [o]) (fun w t c h=>rec (c (fun r=>h (w :: r))) (rec (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)) v
def J7 (tt j uf:ℕ) (a c:WS) (e:O) (gc:ℕ) (v:J WS) (onDup:O) (h:J WS->O):O:= st (rec (land a.t c.t) (lor a.t c.t) e) fun ut => st (mul ut uf) fun sp=>dr ⟨tt,j,uf,ut,sp,gc,0⟩ v onDup h
def w9 (e h:ℕ) (prom j:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (go:ℕ->J ℕ->O):O:= go cur ws
def w7 (c e:ℕ) (prom h:J XS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O) (go:ℕ->J ℕ->O):O:= go cur ws
def P6 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n z x y a c':ℕ) (t:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub (Nat.sub z x) y) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun q=>f zn q cur ws k)) (D9 a c' t [] [] fun pr1 pr2 => w7 h j pr1 pr2 cur ws k fun r m=>mk (k r m) (fun q=>f zn q r m k)) (beq (add n 2) e)) (rec (k cur ws) (D9 a c' t [] [] fun pr1 pr2 => w9 h j pr1 pr2 cur ws k fun r m=>mk (k r m) (fun q=>f zn q r m k)) (m4 a c' t [])) (beq (Nat.succ n) e)) (beq (land zn g) g)) (ble (Nat.succ n) e)
def L3 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n v1 x z y a c':ℕ) (oa:O) (w:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub z y) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun r=>Q7 a r (fun q=>f zn q cur ws k))) (u7 c' w [] [] fun pr1 pr2 => w7 h j pr1 pr2 cur ws k fun t m=>mk (k t m) (fun r=>Q7 a r (fun q=>f zn q t m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (u7 c' w [] [] fun pr1 pr2 => w9 h j pr1 pr2 cur ws k fun t m=>mk (k t m) (fun r=>Q7 a r (fun q=>f zn q t m k))) (g1 v1 x c')) (beq n e)) (beq (land zn g) g)) oa
def L4 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n v1 v2 z x a c':ℕ) (oc:O) (w:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (st (Nat.sub z x) fun zn => rec (k cur ws) (rec (rec (mk (k cur ws) (fun r=>Q7 c' r (fun q=>f zn q cur ws k))) (u7 a w [] [] fun pr1 pr2 => w7 h j pr1 pr2 cur ws k fun t m=>mk (k t m) (fun r=>Q7 c' r (fun q=>f zn q t m k))) (beq (Nat.succ n) e)) (rec (k cur ws) (u7 a w [] [] fun pr1 pr2 => w9 h j pr1 pr2 cur ws k fun t m=>mk (k t m) (fun r=>Q7 c' r (fun q=>f zn q t m k))) (g1 v1 v2 a)) (beq n e)) (beq (land zn g) g)) oc
def k8 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n r q z x y a c':ℕ) (v t:O) (m:J XS) (mk:O->(J WS->O)->O) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (k cur ws) (L4 f h j g e n r q z x a c' t m mk (L3 f h j g e n r q z y a c' v m mk (P6 f h j g e n z x y a c' m mk k)) cur ws) (ble n e)
def L2 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (z a c':ℕ) (j h:O) (mk:O->(J WS->O)->O) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (nxt cur ws) (rec (nxt cur ws) (mk (nxt cur ws) (fun r=>dp a c' r (fun e=>f z e cur ws nxt))) h) j
def Q8 (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h j g e n v t z x y a c':ℕ) (q m:O) (r:J XS) (mk:O->(J WS->O)->O) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= L2 f z a c' q m mk (k8 f h j g e n v t z x y a c' q m r mk k) cur ws
def M4 (r t:ℕ) (P:J J0) (f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n v1 v2 z:ℕ) (v:J WS) (xs:J XS)
  (a c:WS) (oa oc h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:=
 st tt fun tt =>
  rec
   (rec
    (st (rec (lor a.f c.f) (land a.f c.f) h) fun uf =>
     rec
      (st (rec (land a.tc c.tc) (lor a.tc c.tc) h) fun j =>
       rec
        (rec
         (st (lor a.c c.c) fun w =>
          let cont:=fun gc fm0 =>
           st gc fun gc =>
           st (Nat.sub (Nat.sub (add z (add a.c c.c)) fm0) gc) fun x =>
             rec (k cur ws)
              (Q8 f r t g e n v1 v2 x a.c c.c a.tt c.tt oa oc xs (J7 tt j uf a c h gc v) cur ws k)
              (beq (land x g) g)
          rec
           (st (land a.f c.f) fun q =>
            A8 j uf (xor c.f q) (xor a.f q) w P cont 0 0)
           (st (land a.tc c.tc) fun m =>
            D5 j uf (xor c.tc m) (xor a.tc m) w P cont 0 0)
           h)
         (k cur ws) (r7 j uf v))
        (k cur ws) (beq j 0))
      (k cur ws) (beq uf 0))
    (k cur ws) (beq tt c.tt))
   (k cur ws) (beq tt a.tt)
def W7 (j m:ℕ) (P:J J0) (ls:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n t r z:ℕ) (v:J WS) (q:J XS) (a c:WS) (x w h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= st tt fun tt => rec (k cur ws) (M4 j m P (f tt) g e n t r z v q a c x w h tt cur ws k) (cr ls a.tt c.tt tt)
def W6 (j m:ℕ) (P:J J0) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n t r z:ℕ) (v:J WS) (q:J XS) (a c:WS) (x w h:O) (tt cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= st tt fun tt=>M4 j m P (f tt) g e n t r z v q a c x w h tt cur ws k
abbrev B0:=WS->WS->O->O->O->ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O
abbrev x7:=ℕ->B0
def A4 (h:B0) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= rec (k j e) (rec (k j e) (h a c true true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (beq (land ya c.f) ya)
def v0 (h:B0) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (nxt cur ws) (rec (nxt cur ws) (h a c true true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (beq (land xa c.tc) xa)
def N4 (h:B0) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => v0 h a c xa xc (A4 h a c ya yc k) cur ws) cx) ax
def A3 (h:B0) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= rec (rec (k j e) (h a c false true true (lor a.tt c.tt) j e k) (beq (land yc a.f) yc)) (h a c true (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k) (beq (land ya c.f) ya)
def u9 (h:B0) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (rec (nxt cur ws) (h a c false true false (land a.tt c.tt) cur ws nxt) (beq (land xc a.tc) xc)) (h a c true (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (beq (land xa c.tc) xa)
def N3 (h:B0) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => u9 h a c xa xc (A3 h a c ya yc k) cur ws) cx) ax
def W0 (h:B0) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= h a c (beq (land ya c.f) ya) (beq (land yc a.f) yc) true (lor a.tt c.tt) j e k
def N2 (h:B0) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => h a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws (W0 h a c ya yc k)) cx) ax
def C9 (lb H:ℕ) (h:x7) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (r5 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (A4 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K2 (lb H:ℕ) (h:x7) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (r5 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (v0 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def D0 (lb H:ℕ) (h:x7) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => K2 lb H h a c xa xc (C9 lb H h a c ya yc k) cur ws) cx) ax
def C7 (lb H:ℕ) (h:x7) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (r5 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (A3 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K1 (lb H:ℕ) (h:x7) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (r5 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (u9 (h (Nat.succ gk)) a c xa xc nxt cur ws) (hb H gk)) (ble lb gk)
def C8 (lb H:ℕ) (h:x7) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => K1 lb H h a c xa xc (C7 lb H h a c ya yc k) cur ws) cx) ax
def C5 (lb H:ℕ) (h:x7) (a c:WS) (ya yc:ℕ) (k:ℕ->J ℕ->O) (j:ℕ) (e:J ℕ):O:= st (r5 a.r c.r true) fun gk => rec (k j e) (rec (k j e) (W0 (h (Nat.succ gk)) a c ya yc k j e) (hb H gk)) (ble lb gk)
def K0 (lb H:ℕ) (h:x7) (a c:WS) (xa xc:ℕ) (nxt:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= st (r5 a.r c.r false) fun gk => rec (nxt cur ws) (rec (nxt cur ws) (h (Nat.succ gk) a c (beq (land xa c.tc) xa) (beq (land xc a.tc) xc) false (land a.tt c.tt) cur ws nxt) (hb H gk)) (ble lb gk)
def C6 (lb H:ℕ) (h:x7) (ax cx:XS) (cur:ℕ) (ws:J ℕ) (k:ℕ->J ℕ->O):O:= XS.rec (motive:=fun _=>O) (fun a xa ya _=>XS.rec (motive:=fun _=>O) (fun c xc yc _ => K0 lb H h a c xa xc (C5 lb H h a c ya yc k) cur ws) cx) ax
def aj (p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (e:J XS) (k:ℕ->J ℕ->O):ℕ->J ℕ->O:= List.rec (motive:=fun _=>ℕ->J ℕ->O) k (fun c _ jh cur ws=>p c cur ws jh) e
def Z5 (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (c:J XS) (k:ℕ->J ℕ->O):ℕ->J ℕ->O:= List.rec (motive:=fun _=>ℕ->J ℕ->O) k (fun a r e cur ws=>aj (h a) r e cur ws) c
def ge (e:J XS):J XS:= List.rec (motive:=fun _=>J XS) [] (fun a _ c=>rec (a :: c) c (beq a.w.r 0)) e
def F7 (e:J XS):(J XS->J XS->O)->O:= List.rec (motive:=fun _=>(J XS->J XS->O)->O) (fun k=>k [] []) (fun a _ c k => rec (c fun r s=>k r (a :: s)) (c fun r s=>k (a :: r) s) (beq a.w.r 0)) e
def E0 (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (e:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= F7 e fun r s => Z5 h r (fun q j=>aj (fun a c w m=>aj (h a) s m c w) r k q j) cur ws
def N9 (h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (c:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= Z5 h (ge c) k cur ws
def C3 (h:B0) (e n:ℕ) (c:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (E0 (N4 h) c k cur ws) (rec (E0 (N3 h) c k cur ws) (E0 (N2 h) c k cur ws) (ble (Nat.succ n) e)) (ble n e)
def y9 (c h:ℕ) (P:J J0) (ls0:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (g e n q m z:ℕ) (v:J WS) (j:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (C3 (W7 c h P ls0 f g e n q m z v j) e n j k cur ws) (C3 (W6 c h P f g e n q m z v j) e n j k cur ws) (beq ls0 0)
def v8 (c j:ℕ) (P:J J0) (lb H:ℕ) (f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)
  (g e n r q z:ℕ) (v:J WS) (m:J XS) (k:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:=
 let h:=fun nl=>M4 c j P (f nl) g e n r q z v m
 rec (N9 (D0 lb H h) m k cur ws)
  (rec (N9 (C8 lb H h) m k cur ws) (N9 (C6 lb H h) m k cur ws) (ble (Nat.succ n) e))
  (ble n e)
def E9 (v:J WS):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ c=>Nat.succ c) v
def H3 (j c h:ℕ) (P:J J0) (g:ℕ) (m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:= Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun _ _ _ _ _ _ _=>false) (fun _ ih k ls0 z v cur ws ret => st (E9 v) fun n => rec (m8 j v cur ws ret fun q => B1 c h (Nat.succ k) n q cur ws ret fun y w t c1 r => st (Nat.sub k 1) fun x => st (Nat.sub k y) fun e => y9 c h P ls0 (ih x) g e n w t z v q ret c1 r) false (ble n 1)) m
def K5 (j c h:ℕ) (P:J J0) (g K:ℕ) (m:ℕ):ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O:= Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun _ _ _ _ _ _ _=>false) (fun _ ih k lb z v cur ws ret => st (E9 v) fun n => rec (m8 j v cur ws ret fun q => B1 c h (Nat.succ k) n q cur ws ret fun y t r c1 x => st (Nat.sub k 1) fun w => st (Nat.sub k y) fun e => v8 c h P lb FF (ih w) g e n t r z v q (y9 c h P 0 (H3 j c h P g K w) g e n t r z v q ret) c1 x) false (ble n 1)) m
def M9 (j c h:ℕ) (P:J J0) (g K H2 ph2 k lb z:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= st (E9 v) fun n => rec (m8 j v cur ws ret fun m => B1 c h (Nat.succ k) n m cur ws ret fun y r q x w => st (Nat.sub k 1) fun t => st (Nat.sub k y) fun e => v8 c h P lb H2 (K5 j c h P g K K t) g e n r q z v m (rec ret (y9 c h P 0 (H3 j c h P g K t) g e n r q z v m ret) (beq ph2 1)) x w) false (ble n 1)
def R9 (j c h:ℕ) (P:J J0) (g K H1 H2 ph2 z:ℕ) (v:J WS) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= st (E9 v) fun n => rec (m8 j v cur ws ret fun m => B1 c h (Nat.succ K) n m cur ws ret fun y t r x q => st (Nat.sub K 1) fun w => st (Nat.sub K y) fun e => v8 c h P 0 H1 (M9 j c h P g K H2 ph2 w) g e n t r z v m ret x q) false (ble n 1)
def pL (L:J ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ c=>add (shiftLeft c 4) d) L
def x2 (b:O):ℕ:=rec 0 1 b
def m3 (P:J ℕ) (m s k:ℕ):ℕ:=match P with
 | [] => 0
 | w :: ws => bif beq (land w m) s then k else m3 ws m s (k+1)
def T6 (m s:ℕ):ℕ:=m3 rankP m s 1
def a3 (m:ℕ):J ℕ:= (range NCELLS).foldr (fun i c=>if Nat.testBit m i then (1<<<i) :: c else c) []
def a4 (bits:J ℕ) (m:ℕ):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun b _ c=>add (shiftLeft c 1) (rec 0 1 (Bool.not (beq (land m b) 0)))) bits
def a6 (tc:ℕ) (bits:J ℕ):ℕ:= List.rec (motive:=fun _=>ℕ->ℕ) (fun _=>0) (fun _ _ e c=>add (shiftLeft (e (shiftRight c 1)) GS) (land c 1)) bits tc
def a7 (c e:J ℕ) (P:J ℕ) (w:ℕ):J J0:= List.rec (motive:=fun _=>ℕ->J J0) (fun _=>[]) (fun p _ h w=>⟨a4 c p,a4 e p,w⟩ :: h (shiftLeft w 4)) P w
def n5 (tc f:ℕ) (P:J J0):ℕ:= List.rec (motive:=fun _=>ℕ) 0 (fun e _ c => rec (rec c (add c e.w) (beq (land f e.pfm) 0)) (add c e.w) (beq (land tc e.ptm) 0)) P
def dc (e h:J ℕ) (P:J J0) (mz fm tt:ℕ):WS:=
 let tc:=a4 e tt
 let f:=a4 h (xor fm (land tt fm))
 let t:=a6 tc e
 let sp:=mul t f
 let c:=n5 tc f P
 ⟨tt,tc,f,t,sp,c,T6 mz tt⟩
def H6 (o:WS) (v:J WS):J WS:= List.rec (motive:=fun _=>J WS) [o] (fun w t c=>rec (w :: c) (rec (o :: w :: t) (w :: t) (beq o.tt w.tt)) (ble w.tt o.tt)) v
def X6 (c e:J ℕ) (P:J J0) (mz tm fm:ℕ) (L:J ℕ):J WS:=
 List.rec (motive:=fun _=>J WS) []
  (fun w _ h =>
   let s:=land w mz
   rec
    (rec (H6 (dc c e P mz fm s) h) h (beq (land s fm) fm))
    h (beq (land s tm) 0)) L
def cz (v:J WS) (k:J WS->O):O:= List.rec (motive:=fun _=>(J WS->O)->O) (fun k=>k []) (fun w _ e k=>st w.tt fun tt=>st w.tc fun tc=>st w.f fun f=>st w.t fun t=>st w.sp fun sp=>st w.c fun c=>st w.r fun r=>e fun rs=>k (⟨tt,tc,f,t,sp,c,r⟩ :: rs)) v k
def eu (P:J J0) (k:J J0->O):O:= List.rec (motive:=fun _=>(J J0->O)->O) (fun k=>k []) (fun e _ h k=>st e.ptm fun a=>st e.pfm fun b=>st e.w fun c=>h fun rs=>k (⟨a,b,c⟩ :: rs)) P k
def x5 (e:XS) (g K n z:ℕ) (m:ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (doSkip:ℕ->J ℕ->O) (cur:ℕ) (ws:J ℕ):O:= rec (doSkip cur ws) (st (Nat.sub z e.w.c) fun z' => rec (doSkip cur ws) (m (Nat.succ n) z' (fun j r=>h j (e.w :: r)) cur ws doSkip) (beq (land z' g) g)) (ble (Nat.succ n) (Nat.succ K))
def g7 (g K:ℕ) (m:J XS) (n z:ℕ) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O):O:= List.rec (motive:=fun _=>ℕ->ℕ->(ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O)->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (fun n z h cur ws ret=>rec (ret cur ws) (h z [] cur ws ret) (ble 2 n)) (fun e _ j n z h cur ws ret => x5 e g K n z j h (fun c w=>rec (ret c w) (j n z h c w ret) (beq e.x 0)) cur ws) m n z h cur ws ret
def E6 (L:J ℕ) (mz tm:ℕ):O:= List.rec (motive:=fun _=>O) false (fun w _ c=>rec c true (beq (land w mz) tm)) L
def chkK (T:ℕ) (Q:J (ℕ×ℕ)) (mz K H1 H2 ph2:ℕ) (orc:J ℕ) (ret:ℕ->J ℕ->O):O:=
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
     let v:=X6 c j P mz tm fm rawP
     cz v fun v=>eu P fun P=>st h fun h=>st g fun g=>st B fun B =>
      m8 h v 1 orc ret fun t =>
       g7 g K t 0 B (fun z r=>R9 h h 2 P g K H1 H2 ph2 z r) 1 orc ret)
    false (E6 rawP mz tm))
   false (beq tm mz))
  false (beq tm 0)
def chk (T:ℕ) (Q:J (ℕ×ℕ)) (mz K H1 H2 ph2:ℕ) (orc:J ℕ):O:= chkK T Q mz K H1 H2 ph2 (unpackOrc orc) (fun _ _=>true)
end FastEval
abbrev fM (tm fm:ℕ):ℕ:=a6 (a4 (a3 tm) tm) (a3 tm)*a4 (a3 fm) fm
def p9:J ℕ:=
 ((range MAXR).flatMap fun i => (range MAXR).flatMap fun j => if i<j then [j8 (i+1) (j+1) false,j8 (i+1) (j+1) true] else [])
def Y9 (e:ℕ) (M:J Shard):ℕ:=
 List.rec (motive:=fun _=>ℕ) 0
  (fun p _ c=>@rec (fun _=>ℕ) c (lor p.h2 c) (hb p.h1 e)) M
def mFull (M:J Shard):O:=
 p9.all fun c =>
  M.any (fun p=>hb p.h1 c&&beq p.h2 FF&&beq p.ph2 1) ||
  (M.any (fun p=>hb p.h1 c&&beq p.ph2 1) && st (Y9 c M) fun h => p9.all fun e=>ble e c||hb h e)
section Soundness
lemma bR (c e t:O):(@rec (fun _=>O) e t c:O)=bif c then t else e:=by cases c<;>rfl
lemma nl (a b:ℕ):land a b=a&&&b:=rfl
lemma no (a b:ℕ):lor a b=a|||b:=rfl
lemma nx (a b:ℕ):xor a b=a^^^b:=rfl
lemma gt (a b:ℕ):add a b=a+b:=rfl
lemma gq (a b:ℕ):shiftLeft a b=a<<<b:=rfl
lemma gx (a b:ℕ):shiftRight a b=a>>>b:=rfl
lemma b8 (n:ℕ) (f:ℕ->O):st n f=f n:=by cases n<;>rfl
lemma y5 {α:Type} (n:ℕ) (f:ℕ->α):bv n f=f n:=by cases n<;>rfl
lemma y3 {x y:ℕ} (h:x≠y):beq x y=false:=Bool.eq_false_iff.2 fun c=>h (qE c)
lemma F0 (ra rb:ℕ) (d:O):r5 ra rb d=j8 ra rb d:=by unfold r5 j8;cases ble ra rb<;>cases d<;>simp[CN]
lemma P5 (v:J WS):E9 v=v.length:=by
 induction v with|nil=>rfl|cons _ _ ih=>exact congrArg Nat.succ ih
lemma dw (v:J WS):∀ k:J WS->O,cz v k=k v:=by
 induction v with
 | nil => intro k;rfl
 | cons w t ih => intro k;cases w with|mk tt tc f e sp c r => change st tt (fun tt => st tc (fun tc => st f (fun f => st e (fun e => st sp (fun sp => st c (fun c => st r (fun r => cz t (fun rs => k (⟨tt,tc,f,e,sp,c,r⟩ :: rs)))))))))=_;simp only[b8];exact ih (fun rs => k (⟨tt,tc,f,e,sp,c,r⟩ :: rs))
lemma et (P:J J0):∀ k:J J0->O,eu P k=k P:=by
 induction P with
 | nil => intro k;rfl
 | cons e t ih => intro k;cases e with|mk a b c => change st a (fun a => st b (fun b => st c (fun c => eu t (fun rs => k (⟨a,b,c⟩ :: rs)))))=_;simp only[b8];exact ih (fun rs => k (⟨a,b,c⟩ :: rs))
lemma d5 (x y:J XS):g6 x y=x++y:=by
 induction x with|nil=>rfl|cons e t ih=>exact congrArg (e :: ·) ih
lemma gd (L:J ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil => rfl
 | cons d t ih => have c:pL (d :: t)=pL t*16+d:=(by unfold pL;dsimp only;rw[gt,gq,CN]);rw[c,ih];rfl
lemma Y2 {α β:Type} {f:α->β} {L:J α} (h:(L.map f).Nodup) :
  ∀ a∈L,∀ b∈L,f a=f b->a=b:=by
 induction L with
 | nil => simp
 | cons x t ih => rw[BM,BU] at h;intro a e b hb c;rcases mC1 e with rfl|ha';{rcases mC1 hb with rfl|hb';{rfl};{exact absurd (c▸mM hb') h.1}};{rcases mC1 hb with rfl|hb';{exact absurd (c.symm▸mM ha') h.1};{exact ih h.2 a ha' b hb' c}}
lemma n8 (i j:ℕ):(1<<<i).testBit j=decide (j=i):=by
  rw[Nat.testBit_shiftLeft];by_cases e:i≤j
  · have h:j≥i:=e;simp only[h,decide_true,AN]
    cases q:j-i with
    | zero => have:j=i:=by omega
              subst this;simp
    | succ m => have c:j≠i:=by omega
                simp[c,Nat.testBit_succ]
  · have c:j≠i:=by omega
    simp[e,c]
lemma y0 (x i:ℕ):beq (land x (1<<<i)) 0=!x.testBit i:=by
 cases h:x.testBit i;{simp only[CT];have e:x&&&(1<<<i)=0:=(by apply tE;intro j;rw[AA,n8,AD];by_cases m:j=i;{subst m;simp[h]};{simp[m]});change beq (x&&&(1<<<i)) 0=true;rw[e];rfl}
 · simp only[CS]
   have c:x&&&(1<<<i)≠0:=by
    intro e
    have:=congrArg (fun n=>n.testBit i) e
    rw[AA,n8,h,AD] at this;simp at this
   exact y3 c
lemma g2 {m i:ℕ} (e:m<2^NCELLS) (h:m.testBit i=true):i<NCELLS:=by by_contra j;have c:=nLT (lTL e (nPL (by omega) (nNG j)));rw[h] at c;exact bN c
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
lemma j6 {a b:ℕ} (h:beq (land a b) 0=false) :
  ∃ k,a.testBit k=true/\b.testBit k=true:=by
 by_contra hall;push Not at hall
 have e:a&&&b=0:=by
  apply tE;intro k;rw[AA,AD];cases c:a.testBit k;{simp}
  · have:=hall k c;cases hb:b.testBit k<;>simp_all
 change beq (a&&&b) 0=false at h;rw[e] at h;exact bN h
def e6 (p:ℕ->J ℕ->(ℕ->J ℕ->O)->O):Prop:=∀ cur ws k,p cur ws k=true->∃ c' w',k c' w'=true
lemma e6.ret:e6 (fun cur ws k=>k cur ws):=fun cur ws _ h=>⟨cur,ws,h⟩
lemma e6.false:e6 (fun _ _ _=>false):=fun _ _ _ h=>bN h
lemma y6 {p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀ x∈e,e6 (p x)):e6 (fun cur ws k=>aj p e k cur ws):=by
 induction e with
 | nil => exact e6.ret
 | cons c t ih => intro cur ws k h;obtain ⟨r,m,h1⟩:=j c (by simp) cur ws _ h;exact ih (fun x q=>j x (by simp[q])) r m k h1
lemma C2 {p:XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS} (m:∀ x∈e,e6 (p x)) {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (h:aj p e k cur ws=true) :
  ∀ x∈e,∃ q j k1,p x q j k1=true:=by
 induction e generalizing cur ws with
 | nil => intro x hx;simp at hx
 | cons c t ih => intro x hx;rcases mC1 hx with rfl|hx;{exact ⟨cur,ws,_,h⟩};{obtain ⟨q,j,h1⟩:=m c (by simp) cur ws _ h;exact ih (fun y r=>m y (by simp[r])) h1 x hx}
lemma E1 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {e:J XS}
  (j:∀ a∈e,∀ b∈e,e6 (h a b)):e6 (fun cur ws k=>Z5 h e k cur ws):=by
 induction e with
 | nil => exact e6.ret
 | cons a r ih => intro cur ws k w;obtain ⟨z,m,h1⟩:=y6 (fun c v=>j a (by simp) c (by simp[v])) cur ws _ w;exact ih (fun x t y q=>j x (by simp[t]) y (by simp[q])) z m k h1
lemma V9 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} {j:J XS} (hh:∀ a∈j,∀ b∈j,e6 (h a b)) {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (h0:Z5 h j k cur ws=true) :
  ∀ a∈j,∀ b∈j,a≠b->(∃ t q w,h a b t q w=true)\/(∃ t q w,h b a t q w=true):=by
 induction j generalizing cur ws with
 | nil => intro a z;simp at z
 | cons x r ih => have e:∀ c∈r,e6 (h x c):=fun c hc=>hh x (by simp) c (by simp[hc]);intro a z b hb m;rcases mC1 z with rfl|ha';{rcases mC1 hb with rfl|hb';{exact absurd rfl m};{exact lI (C2 e h0 b hb')}};{rcases mC1 hb with rfl|hb';{exact lR (C2 e h0 a ha')};{obtain ⟨t,q,h1⟩:=y6 e cur ws _ h0;exact ih (fun u hu v hv=>hh u (by simp[hu]) v (by simp[hv])) h1 a ha' b hb' m}}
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
  simpa[List.mem_range] using this (range NCELLS)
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
      rw[BM];unfold a4;dsimp only;rw[y0,Bool.not_not,gt,gq,CN]
    rw[e];have q:(@rec (fun _=>ℕ) 0 1 (m.testBit i))<2^1:=(by cases m.testBit i<;>decide)
    rw[d9 q]
    cases k with
    | zero => simp only[↓reduceIte,CC,zero_lt_succ,↓reduceDIte,CX]
              cases m.testBit i<;>decide
    | succ k' => simp only[show ¬(k'+1<1) by omega,↓reduceIte,Nat.add_sub_cancel,CC];rw[ih k'];by_cases h:k'<ps.length;{simp[h,Nat.succ_lt_succ h]};{simp[h,show ¬(k'+1<ps.length+1) by omega]}
lemma A7 (bits:J ℕ) (m:ℕ):a4 bits m<2^bits.length:=by
 induction bits with
 | nil => simp[a4]
 | cons b bs ih =>
  have c:a4 (b :: bs) m=a4 bs m*2+(@rec (fun _=>ℕ) 0 1 (Bool.not (beq (land m b) 0))):=(by unfold a4;dsimp only;rw[gt,gq,CN]);have e:(@rec (fun _=>ℕ) 0 1 (Bool.not (beq (land m b) 0)))≤1:=(by cases Bool.not (beq (land m b) 0)<;>decide)
  rw[c,CC,BE];omega
lemma j7 (m k:ℕ) :
  (a4 (a3 m) m).testBit k=decide (k<(a5 m).length):=by
 rw[b4,d3];split_ifs with hk;{have c:(a5 m)[k]∈a5 m:=gM hk;rw[(b7 m _).1 c |>.2];simp[hk]};{simp[hk]}
lemma F2 (c:J ℕ) (a b:ℕ) : a4 (c.map (fun i=>1<<<i)) (a&&&b) =
  a4 (c.map (fun i=>1<<<i)) a&&&a4 (c.map (fun i=>1<<<i)) b:=by
 apply tE;intro k;rw[AA,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_and a b (c[k])};{rfl}
lemma H5 (c:J ℕ) (a b:ℕ) : a4 (c.map (fun i=>1<<<i)) (a|||b) =
  a4 (c.map (fun i=>1<<<i)) a|||a4 (c.map (fun i=>1<<<i)) b:=by
 apply tE;intro k;rw[AB,d3,d3,d3];split_ifs with hk;{exact Nat.testBit_or a b (c[k])};{rfl}
lemma t9 (tc b:ℕ) (bs:J ℕ) :
  a6 tc (b :: bs)=a6 (tc>>>1) bs*2^GS+(tc&&&1):=by
 unfold a6;dsimp only;rw[gt,gq,nl,gx,CN]
lemma p4 (bs:J ℕ):a6 0 bs=0:=by
 induction bs with
 | nil => rfl
 | cons b t ih => rw[t9];simp[ih]
lemma k9 (tc:ℕ) (bits:J ℕ) (k:ℕ) : (a6 tc bits).testBit k =
    (decide (k/GS<bits.length)&&decide (k %GS=0)&&tc.testBit (k/GS)):=by
 induction bits generalizing tc k with
 | nil => simp[a6]
 | cons b bs ih =>
  rw[t9];have h2:tc&&&1<2^GS:=(by rw[AZ];have v:2≤2^GS:=(by norm_num [GS]);have j:=mod_lt tc (by decide:0<2);omega);rw[d9 h2];by_cases q:k<GS
  · rw[iL q];have h:k/GS=0:=nDL q;have c:k %GS=k:=nML q;rw[h,c,CC];simp only[zero_lt_succ,decide_true,AN]
    cases k with
    | zero => simp
    | succ k' =>
     have j:tc %2<2^(k'+1):=by
      have:2≤2^(k'+1):=Nat.le_self_pow (by omega) 2
      have:=mod_lt tc (by decide:0<2);omega
     rw[AZ,nLT j];simp
  {rw[iR q];have r:GS≤k:=nNG q;have m:0<GS:=(by norm_num [GS]);have h:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div m r).symm;have c:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod r).symm;rw[ih (tc>>>1) (k-GS),c,AV,CC];have t:1+(k-GS)/GS=k/GS:=(by omega);rw[t];have e:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[← h];simp);rw[e]}
lemma c9 (tc y:ℕ) (bits:J ℕ) (hy:y<2^GC) : a6 tc bits*y<2^(GS*bits.length) /\ ∀ k,(a6 tc bits*y).testBit k =
    (decide (k/GS<bits.length)&&tc.testBit (k/GS)&&y.testBit (k %GS)):=by
 induction bits generalizing tc with
 | nil => refine ⟨by simp[a6],fun k=>by simp[a6]⟩
 | cons b bs ih =>
  obtain ⟨ih_lt,ih_bit⟩:=ih (tc>>>1);have c:a6 tc (b :: bs)*y=(a6 (tc>>>1) bs*y)*2^GS+(tc&&&1)*y:=(by rw[t9];ring);have r:(tc&&&1)*y<2^GC:=(by rw[AZ];rcases Nat.mod_two_eq_zero_or_one tc with h|h<;>rw[h]<;>simp[hy])
  have t:(tc&&&1)*y<2^GS:=lt_trans r (by norm_num [GC,GS]);constructor;{rw[c,CC];have v:2^(GS*(bs.length+1))=2^(GS*bs.length)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);have a1:a6 (tc>>>1) bs*y+1≤2^(GS*bs.length):=ih_lt;have hm:=Nat.mul_le_mul_right (2^GS) a1;rw[Nat.add_mul,BD] at hm;rw[v];omega}
  · intro k;rw[c,d9 t];by_cases x:k<GS
    · rw[iL x];have q:k/GS=0:=nDL x;have e:k %GS=k:=nML x;rw[q,e,CC];simp only[zero_lt_succ,decide_true,AN];rw[AZ,Nat.testBit_zero]
      cases h0:tc %2 with
      | zero => simp
      | succ m => have hm:m=0:=(by have:=mod_lt tc (by decide:0<2);omega);subst hm;simp
    {rw[iR x];have z:GS≤k:=nNG x;have w:0<GS:=(by norm_num [GS]);have q:(k-GS)/GS+1=k/GS:=(by have:=Nat.div_eq_sub_div w z;omega);have e:(k-GS) %GS=k %GS:=(by have:=Nat.mod_eq_sub_mod z;omega);rw[ih_bit (k-GS),e,AV,CC];have a0:1+(k-GS)/GS=k/GS:=(by omega);rw[a0];have j:decide ((k-GS)/GS<bs.length)=decide (k/GS<bs.length+1):=(by rw[← q];simp);rw[j]}
lemma t4 (a b:ℕ) (bits:J ℕ) :
  a6 (a|||b) bits=a6 a bits|||a6 b bits:=by
 apply tE;intro k;rw[AB,k9,k9,k9,AB];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma X2 (a b:ℕ) (bits:J ℕ) :
  a6 (a&&&b) bits=a6 a bits&&&a6 b bits:=by
 apply tE;intro k;rw[AA,k9,k9,k9,AA];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp
lemma m5 (tc:ℕ) (bits:J ℕ) (j:bits.length≤24) :
  a6 tc bits %GAllY=tc %2^bits.length:=by
 have h:∀ (bs:J ℕ) (c:ℕ),a6 c bs %GAllY=(c %2^bs.length) %GAllY:=by
  intro bs;induction bs with
  | nil => intro c;simp[a6,Nat.mod_one]
  | cons b t ih =>
   intro c;rw[t9,CC];have m:2^GS %GAllY=2:=(by norm_num [GS,GAllY]);have e:(c/2 %2^t.length)*2+c %2=c %2^(t.length+1):=(by have h1:=nDM (c %(2*2^t.length)) 2;rw[Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at h1;rw[BE,Nat.mul_comm (2^t.length) 2];linarith)
   calc (a6 (c>>>1) t*2^GS+(c&&&1)) %GAllY
     = ((a6 (c>>>1) t %GAllY)*(2^GS %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[Nat.add_mod,Nat.mul_mod])
    _=(((c>>>1) %2^t.length %GAllY)*(2 %GAllY) %GAllY+(c&&&1) %GAllY) %GAllY:=(by rw[ih (c>>>1),m,nML (by norm_num [GAllY]:2<GAllY)])
    _=((c>>>1 %2^t.length)*2+(c&&&1)) %GAllY:=(by rw[← Nat.mul_mod,← Nat.add_mod])
    _=(c %2^(t.length+1)) %GAllY:=(by rw[AY,Nat.pow_one,AZ,e])
 rw[h bits tc];have q:tc %2^bits.length<GAllY:=(by have h1:=mod_lt tc (two_pow_pos bits.length);have h2:2^bits.length≤2^24:=nPL (by omega) j;have h3:2^24<GAllY:=(by norm_num [GAllY]);omega);exact nML q
def T1:ℕ->ℕ
 | 0 => 0
 | n+1 => (T1 n<<<GS)+((1<<<GC)-1)
def P8:ℕ->ℕ
 | 0 => 0
 | n+1 => (P8 n<<<GS)+(1<<<GC)
lemma gb:gv=T1 24:=by decide
lemma gp:jb=P8 24:=by decide
lemma dv (n j:ℕ):(P8 n).testBit j=(decide (j/GS<n)&&decide (j %GS=GC)):=by
 induction n generalizing j with
 | zero => simp[P8]
 | succ n ih =>
  have m:P8 (n+1)=P8 n*2^GS+(1<<<GC):=(by rw[show P8 (n+1)=(P8 n<<<GS)+(1<<<GC) from rfl,CN]);have t:1<<<GC<2^GS:=(by rw[CN,BD];norm_num [GC,GS]);rw[m,d9 t];by_cases h:j<GS;{rw[iL h,n8,nDL h,nML h];simp}
  · rw[iR h,ih (j-GS)];have q:GS≤j:=nNG h;have c:0<GS:=(by norm_num [GS]);have r:(j-GS)/GS+1=j/GS:=(Nat.div_eq_sub_div c q).symm;have e:(j-GS) %GS=j %GS:=(Nat.mod_eq_sub_mod q).symm;rw[e]
    have:decide ((j-GS)/GS<n)=decide (j/GS<n+1):=(by rw[← r];simp)
    rw[this]
lemma ak (n:ℕ):∀ u<2^(GS*n),(∀ r<n,u.testBit (GS*r+GC)=false) -> ∀ k,(((u+T1 n)&&&P8 n)>>>GC).testBit k =
    (decide (k/GS<n)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
 have c2:GS=26:=rfl;have c3:GC=25:=rfl;have e2:2^GS=2*2^GC:=(by norm_num [GS,GC]);have e:2^GC<2^GS:=(by norm_num [GC,GS])
 induction n with
 | zero => intro u hu _ k;have e3:u=0:=(by simp at hu;exact hu);subst e3;simp[T1,P8]
 | succ n ih =>
  intro u hu x k;set uhi:=u/2^GS;set ulo:=u %2^GS
  have j:u=uhi*2^GS+ulo:=by
    have:=nDM u (2^GS);change u=u/2^GS*2^GS+u %2^GS;linarith
  have h:ulo<2^GC:=(by have e1:u.testBit GC=false:=(by simpa using x 0 (zero_lt_succ n));have b0:ulo<2^GS:=mod_lt u (two_pow_pos GS);have c5:ulo.testBit GC=false:=(by rw[j,d9 b0,iL (by omega:GC<GS)] at e1;exact e1);by_contra ch;have e0:2^GC≤ulo:=nNG ch;have m:ulo/2^GC=1:=Nat.div_eq_of_lt_le e0 (by rw[← e2];exact b0);rw[AX,m] at c5;simp at c5);have a1:uhi<2^(GS*n):=(by have cs:2^(GS*(n+1))=2^(GS*n)*2^GS:=(by rw[Nat.mul_add,BC,Nat.pow_add]);rw[cs] at hu;exact Nat.div_lt_of_lt_mul (by linarith));have c0:∀ r<n,uhi.testBit (GS*r+GC)=false:=(by intro r hr;have hg:=x (r+1) (Nat.succ_lt_succ hr);rw[j,d9 (lt_trans h e)] at hg;have ch:¬(GS*(r+1)+GC<GS):=(by rw[c2,c3];omega);rw[iR ch] at hg;have ax:GS*(r+1)+GC-GS=GS*r+GC:=(by rw[c2,c3];omega);rwa[ax] at hg);have ca:(1<<<GC)-1=2^GC-1:=(by rw[CN,BD]);have a2:ulo+((1<<<GC)-1)<2^GS:=(by rw[ca];omega);have cm:u+T1 (n+1)=(uhi+T1 n)*2^GS+(ulo+((1<<<GC)-1)):=(by rw[show T1 (n+1)=(T1 n<<<GS)+((1<<<GC)-1) from rfl,CN,j];ring);have dm:P8 (n+1)=P8 n*2^GS+(1<<<GC):=(by rw[show P8 (n+1)=(P8 n<<<GS)+(1<<<GC) from rfl,CN]);have b2:((ulo+((1<<<GC)-1))&&&(1<<<GC)).testBit GC=decide (ulo≠0):=(by rw[AA,n8];simp only[decide_true,CP];rw[AX,ca];by_cases h0:ulo=0;{rw[h0,BB,nDL (by have:=two_pow_pos GC;omega)];simp};{have w:0<ulo:=Nat.pos_of_ne_zero h0;have m:(ulo+(2^GC-1))/2^GC=1:=Nat.div_eq_of_lt_le (by have:=two_pow_pos GC;omega) (by omega);simp[h0,m]});have bs:1<<<GC<2^GS:=(by rw[CN,BD];exact e);rw[AV,AA,cm,dm,d9 a2,d9 bs];by_cases d2:k=0
  · subst d2;have d1:GC+0<GS:=(by omega);rw[iL d1,iL d1];simp only[BA,Nat.zero_div,zero_lt_succ,decide_true,Nat.zero_mod,AN,Nat.mul_zero];rw[← AA,b2]
    congr 1;apply propext;constructor
    · intro e4;by_contra hall;push Not at hall;apply e4;apply tE;intro c;rw[AD];by_cases hc:c<GC;{have a0:=hall c hc;simp only[BB] at a0;rw[j,d9 (lt_trans h e),iL (by omega:c<GS)] at a0;cases c1:ulo.testBit c<;>simp_all}
      {exact nLT (lTL h (nPL (by omega) (nNG hc)))}
    {rintro ⟨c,hc,a0⟩ h0;simp only[BB] at a0;have z:(0:ℕ)<2^GS:=two_pow_pos GS;rw[j,h0,d9 z,iL (by omega:c<GS)] at a0;simp at a0}
  · by_cases c4:k<GS
    · have t:¬(GC+k<GS):=by omega
      rw[iR t,iR t,dv];have cb:GC+k-GS=k-1:=(by rw[c3,c2];omega);have cd:(GC+k-GS) %GS=k-1:=(by rw[cb];exact nML (by omega));have cx:k-1≠GC:=(by rw[c3,c2] at *;omega);have cc:k %GS=k:=nML c4;rw[cd,cc];simp[cx,d2]
    · have t:¬(GC+k<GS):=by omega
      rw[iR t,iR t];have q:GS≤k:=nNG c4;have ax:GC+k-GS=GC+(k-GS):=(by omega);rw[ax,← AA,← AV,ih uhi a1 c0 (k-GS)];have w:0<GS:=(by omega);have m:(k-GS)/GS+1=k/GS:=(Nat.div_eq_sub_div w q).symm;have d0:(k-GS) %GS=k %GS:=(Nat.mod_eq_sub_mod q).symm;rw[d0];have b1:decide ((k-GS)/GS<n)=decide (k/GS<n+1):=(by rw[← m];simp);rw[b1]
      congr 1;congr 1
      apply propext;constructor<;>rintro ⟨c,hc,c1⟩<;>refine ⟨c,hc,?_⟩
      · rw[j,d9 (lt_trans h e)];have bh:1≤k/GS:=Nat.div_pos q w;have v:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS bh;rw[BC] at this;omega);rw[iR v]
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[← m,Nat.mul_add,BC];omega)
        rwa[this]
      · rw[j,d9 (lt_trans h e)] at c1;have bh:1≤k/GS:=Nat.div_pos q w;have v:¬(GS*(k/GS)+c<GS):=(by have:=Nat.mul_le_mul_left GS bh;rw[BC] at this;omega);rw[iR v] at c1
        have:GS*(k/GS)+c-GS=GS*((k-GS)/GS)+c:=(by rw[← m,Nat.mul_add,BC];omega)
        rwa[this] at c1
lemma F9 {u:ℕ} {bits:J ℕ} (a0:bits.length≤24) (bh:u<2^(GS*bits.length)) (hg:∀ r<bits.length,u.testBit (GS*r+GC)=false) : (a9 u=a6 (a9 u %GAllY) bits) /\
  ∀ r<bits.length,(a9 u %GAllY).testBit r=decide (∃ c<GC,u.testBit (GS*r+c)=true):=by
 have b2:u<2^(GS*24):=lTL bh (nPL (by omega) (Nat.mul_le_mul_left GS a0));have c1:∀ r<24,u.testBit (GS*r+GC)=false:=fun r hr=>(by by_cases v:r<bits.length;{exact hg r v};{exact nLT (lTL bh (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG v);omega)))})
 have c3:∀ k,(a9 u).testBit k =
   (decide (k/GS<24)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;unfold a9;rw[gb,gp];exact ak 24 u b2 c1 k
 have q:∀ k,(a9 u).testBit k =
   (decide (k/GS<bits.length)&&decide (k %GS=0)&&decide (∃ c<GC,u.testBit (GS*(k/GS)+c)=true)):=by
  intro k;rw[c3 k];by_cases v:k/GS<bits.length;{simp[v,lTL v a0]};{simp only[v,decide_false,AP];have b1:¬∃ c<GC,u.testBit (GS*(k/GS)+c)=true:=(by rintro ⟨c,hc,ca⟩;have c0:u<2^(GS*(k/GS)+c):=lTL bh (nPL (by omega) (by have:=Nat.mul_le_mul_left GS (nNG v);omega));have h0:=nLT c0;rw[ca] at h0;exact bN h0);simp[b1]}
 have bs:∀ (f:ℕ->O) (L:J ℕ) (r:ℕ), (L.foldr (fun j a1=>bif f j then a1|||(1<<<j) else a1) 0).testBit r =
   (decide (r∈L)&&f r):=by
  intro f L r;induction L with
  | nil => simp
  | cons a t ih => simp only[List.foldr_cons,BK];cases c2:f a;{simp only[AG,ih];by_cases x:r=a;{subst x;simp[c2]};{simp[x]}};{simp only[AH,AB,ih,n8];by_cases x:r=a;{subst x;simp[c2]};{simp[x]}}
 let xc:=(range bits.length).foldr (fun r a1=>bif (a9 u).testBit (GS*r) then a1|||(1<<<r) else a1) 0;have e:∀ r,xc.testBit r=(decide (r<bits.length)&&(a9 u).testBit (GS*r)):=fun r=>(by have h:=bs (fun j=>(a9 u).testBit (GS*j)) (range bits.length) r;change xc.testBit r=_ at h;simp only[List.mem_range] at h;exact h);have w:a9 u=a6 xc bits:=(by apply tE;intro k;rw[q k,k9,e (k/GS),q (GS*(k/GS))];have z:0<GS:=(by norm_num [GS]);simp only[Nat.mul_div_cancel_left _ z,Nat.mul_mod_right,decide_true,CP];cases decide (k/GS<bits.length)<;>cases decide (k %GS=0)<;>simp)
 have a2:xc<2^bits.length:=(by by_contra c5;have c4:xc/2^bits.length≠0:=Nat.div_ne_zero_iff.2 ⟨(two_pow_pos _).ne',nNG c5⟩;obtain ⟨j,hj⟩:∃ j,(xc/2^bits.length).testBit j=true:=(by by_contra b0;push Not at b0;exact c4 (tE fun j=>by rw[AD];cases h:(xc/2^bits.length).testBit j;rfl;exact absurd h (b0 j)));have ax:=e (bits.length+j);rw[Nat.testBit_div_two_pow,BF] at hj;rw[hj] at ax;simp[show ¬(bits.length+j<bits.length) by omega] at ax);have m:a9 u %GAllY=xc:=(by rw[w,m5 xc bits a0,nML a2]);refine ⟨m▸w,fun r hr=>?_⟩;rw[m,e r,q (GS*r)];have z:0<GS:=(by norm_num [GS]);simp[Nat.mul_div_cancel_left r z,hr]
lemma D3 {u v:ℕ} {m m2 s h:ℕ} (z:m2=2*m) (w:h=2*s) (q:∀ j,v.testBit j=true ↔ ∃ r<m,u.testBit (GS*(h*r)+j)=true) (j:ℕ) :
   (v|||(v>>>(GS*s))).testBit j=true ↔ ∃ r<m2,u.testBit (GS*(s*r)+j)=true:=by
 subst z;subst w;rw[AB,AF,AV,q j,q (GS*s+j)];constructor;{rintro (⟨r,t,c⟩|⟨r,t,c⟩);{exact ⟨2*r,by omega,by rwa[show s*(2*r)=2*s*r by ring]⟩};{exact ⟨2*r+1,by omega,by rwa[show GS*(s*(2*r+1))+j=GS*(2*s*r)+(GS*s+j) by ring]⟩}}
 · rintro ⟨r,t,c⟩;by_cases he:r %2=0
   · have e:2*(r/2)=r:=by omega
     exact lI ⟨r/2,by omega,by rwa[show 2*s*(r/2)=s*r by rw[show s*r=s*(2*(r/2)) from congrArg (fun x=>s*x) e.symm];ring]⟩
   · have e:2*(r/2)+1=r:=by omega
     exact lR ⟨r/2,by omega,by rwa[show GS*(2*s*(r/2))+(GS*s+j)=GS*(s*r)+j by rw[show GS*(s*r)=GS*(s*(2*(r/2)+1)) from congrArg (fun x=>GS*(s*x)) e.symm];ring]⟩
lemma L6 {u:ℕ} {n:ℕ} (hn:n≤24) (a1:u<2^(GS*n)) {c:ℕ} (hc:c<GC) :
  (e5 u).testBit c=decide (∃ r<n,u.testBit (GS*r+c)=true):=by
 unfold e5;simp only[y5,nl,no,gx,AA];have hg:GAllY.testBit c=true:=(by have h:∀ j:Fin GC,GAllY.testBit j.val=true:=(by decide);exact h ⟨c,hc⟩);rw[hg,CP];set x:=u|||(u>>>gu);set w:=x|||(x>>>gy);set u3:=w|||(w>>>gz);set u4:=u3|||(u3>>>ja);set u5:=u4|||(u4>>>GS)
 have h0:∀ j,u.testBit j=true ↔ ∃ r<1,u.testBit (GS*(32*r)+j)=true:=fun j =>
  ⟨fun h=>⟨0,by omega,by simpa using h⟩,fun ⟨r,hr,e⟩=>by have z:r=0:=(by omega);subst z;simpa using e⟩
 have h1:∀ j,x.testBit j=true ↔ ∃ r<2,u.testBit (GS*(16*r)+j)=true:=fun j=>D3 (s:=16) rfl rfl h0 j;have h2:∀ j,w.testBit j=true ↔ ∃ r<4,u.testBit (GS*(8*r)+j)=true:=fun j=>D3 (s:=8) rfl rfl h1 j;have h3:∀ j,u3.testBit j=true ↔ ∃ r<8,u.testBit (GS*(4*r)+j)=true:=fun j=>D3 (s:=4) rfl rfl h2 j;have h4:∀ j,u4.testBit j=true ↔ ∃ r<16,u.testBit (GS*(2*r)+j)=true:=fun j=>D3 (s:=2) rfl rfl h3 j;have h5:u5.testBit c=true ↔ ∃ r<32,u.testBit (GS*r+c)=true:=(by have v:=D3 (s:=1) rfl rfl h4 c;simp only[BD,BC] at v;exact v)
 have q:∀ k≥n,u.testBit (GS*k+c)=false:=fun k hk =>
  nLT (lTL a1 (nPL (by omega) (by have:=Nat.mul_le_mul_left GS hk;omega)))
 have m:u5.testBit c=true ↔ ∃ r<n,u.testBit (GS*r+c)=true:=(by rw[h5];constructor;{rintro ⟨r,_,e⟩;by_cases t:r<n;{exact ⟨r,t,e⟩};{rw[q r (nNG t)] at e;exact bN e}};{rintro ⟨r,hr,e⟩;exact ⟨r,by omega,e⟩});cases hb:u5.testBit c;{have a0:¬ ∃ r<n,u.testBit (GS*r+c)=true:=fun a2=>bN (hb.symm.trans (m.2 a2));simp[a0]};{simp[m.1 hb]}
structure n3 (tm fm : ℕ) (w : WS) : Prop where
 htc:w.tc=a4 (a3 tm) w.tt
 hf:w.f=a4 (a3 fm) (fm^^^(w.tt&&&fm))
 ht:w.t=a6 w.tc (a3 tm)
 hsp:w.sp=w.t*w.f
lemma n3.fs {tm fm:ℕ} {w:WS} (c:n3 tm fm w) {r:ℕ} :
  w.tc.testBit r=if hr:r<(a5 tm).length then w.tt.testBit ((a5 tm)[r]) else false:=by
 rw[c.htc,b4,d3]
lemma n3.fu {tm fm:ℕ} {w:WS} (j:n3 tm fm w) {c:ℕ} :
  w.f.testBit c=if h:c<(a5 fm).length then !w.tt.testBit ((a5 fm)[c]) else false:=by
 rw[j.hf,b4,d3];split_ifs with h;{have e:fm.testBit ((a5 fm)[c])=true:=((b7 fm _).1 (gM h)).2;rw[AC,AA,e];cases w.tt.testBit ((a5 fm)[c])<;>rfl}
 {rfl}
lemma n3.fv {tm fm:ℕ} {w:WS} (j:n3 tm fm w) (fy:(a5 fm).length≤GC) : w.sp<2^(GS*(a5 tm).length) /\ ∀ k,w.sp.testBit k =
  (decide (k/GS<(a5 tm).length)&&w.tc.testBit (k/GS)&&w.f.testBit (k %GS)):=by
 have c:w.f<2^GC:=(by rw[j.hf,b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have e:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=c9 w.tc w.f (a3 tm) c;rw[e] at h;rw[j.hsp,j.ht];exact h
lemma n3.fw {tm fm:ℕ} {w:WS} (e:n3 tm fm w) {r c:ℕ} (h:r<(a5 tm).length) (j:c<(a5 fm).length) :
  x6 w.tt ((a5 tm)[r]) ((a5 fm)[c]) ↔ w.tc.testBit r=true/\w.f.testBit c=true:=by
 rw[e.fs,e.fu,dite_eq_left h,dite_eq_left j];unfold x6;cases w.tt.testBit ((a5 tm)[r])<;>cases w.tt.testBit ((a5 fm)[c])<;>simp
def dn (v:J WS) (S:I ℕ):Prop:=(v.map WS.tt).Nodup/\(v.map WS.tt).toFinset=S
lemma dn.mem {v:J WS} {S:I ℕ} (h:dn v S) {x:ℕ}:x∈S ↔ ∃ w∈v,w.tt=x:=by rw[← h.2,CW,BL]
lemma dn.card {v:J WS} {S:I ℕ} (h:dn v S):S.card=v.length:=by rw[← h.2,List.toFinset_card_of_nodup h.1,BY]
def Q3 (tm fm:ℕ) (S:I ℕ) (a:XS):Prop:=
 n3 tm fm a.w/\a.xs=a6 a.x (a3 tm) /\
 (∀ r,a.x.testBit r=true ↔ ∃ e:r<(a5 tm).length,∃ c,∃ h:c<(a5 fm).length, Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c])) /\
 (∀ c,a.y.testBit c=true ↔ ∃ h:c<(a5 fm).length,∃ r,∃ e:r<(a5 tm).length, Uq S a.w.tt ((a5 tm)[r]) ((a5 fm)[c]))
lemma ah {tm fm:ℕ} (fy:(a5 fm).length≤GC) (v:J WS) (bs:(v.map WS.tt).Nodup) (b1:∀ w∈v,n3 tm fm w) :
  let c:=fM tm fm
  ∀ z1 z2:ℕ,
   (∀ k,z1.testBit k=true->c.testBit k=true) ->
   (∀ k,z2.testBit k=true->z1.testBit k=true) ->
   let p:=F8 c v z1 z2
   (∀ k,p.z1.testBit k=(z1.testBit k||decide (∃ w∈v,w.sp.testBit k=true))) /\
   (∀ k,p.z2.testBit k=true ↔ z2.testBit k=true\/(z1.testBit k=true/\∃ w∈v,w.sp.testBit k=true) \/
     ∃ w1∈v,∃ w2∈v,w1.tt≠w2.tt/\w1.sp.testBit k=true/\w2.sp.testBit k=true):=by
 intro c;have r:∀ k,c.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have c0:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have c3:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) c0).2 k;rw[c3,j7,j7] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have j:∀ w∈v,∀ k,w.sp.testBit k=true->c.testBit k=true:=(by intro w hw k hk;rw[(b1 w hw).fv fy |>.2 k] at hk;simp only[AE,CL] at hk;rw[r k,AE,CL,CL];refine ⟨hk.1.1,?_⟩;rw[(b1 w hw).fu] at hk;split_ifs at hk with hfc;{exact hfc};{exact False.elim hk.2})
 induction v with
 | nil => intro z1 z2 _ _;simp[F8]
 | cons w t ih =>
  intro z1 z2 ax c1;set z2':=z2|||(z1&&&w.sp)
  have bh:F8 c (w :: t) z1 z2 =
     @rec (fun _=>P2) (F8 c t (z1|||w.sp) z2') ⟨c,c⟩ (beq z2' c):=by
   unfold F8;dsimp only;rw[nl,no,y5];cases beq z2' c<;>simp only[y5,no]<;>rfl
  dsimp only;rw[bh];have m:∀ k,z2'.testBit k=true->(z1|||w.sp).testBit k=true:=(by intro k hk;simp only[z2',AB,AA,AF,AE] at hk ⊢;rcases hk with h2|⟨h1,_⟩;exact lI (c1 k h2);exact lI h1);have z:∀ k,(z1|||w.sp).testBit k=true->c.testBit k=true:=(by intro k hk;rw[AB,AF] at hk;exact hk.elim (ax k) (j w (by simp) k))
  cases a1:beq z2' c with
  | true =>
   have c5:z2'=c:=qE a1;constructor
   · intro k
     cases a2:c.testBit k with
     | true => have b0:=c5.symm▸a2;have c4:=m k b0;rw[AB,AF] at c4;rcases c4 with h1|hw1;{simp[h1]};{rw[dT ⟨w,by simp,hw1⟩,AL]}
     | false => have h1:z1.testBit k=false:=(by cases hb:z1.testBit k;rfl;have:=ax k hb;rw[a2] at this;exact bN this);have h2:¬∃ x∈w :: t,x.sp.testBit k=true:=(by rintro ⟨x,hx,q⟩;have:=j x hx k q;rw[a2] at this;exact bN this);rw[h1,decide_eq_false h2];rfl
   {intro k;constructor;{intro a2;have b0:z2'.testBit k=true:=c5.symm▸a2;simp only[z2',AB,AA,AF,AE] at b0;rcases b0 with h2|⟨h1,hw1⟩;{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)}};{rintro (h2|⟨h1,_⟩|⟨w1,hw1,_,_,_,c2,_⟩);{exact ax k (c1 k h2)};{exact ax k h1};{exact j w1 hw1 k c2}}}
  | false =>
   rw[BM,BU] at bs;obtain ⟨ih1,ih2⟩:=ih bs.2 (fun x hx=>b1 x (by simp[hx])) (fun x hx=>j x (by simp[hx])) (z1|||w.sp) z2' z m;constructor;{intro k;rw[ih1 k,AB];cases z1.testBit k<;>simp[exists_eq_or_imp]}
   · intro k;rw[ih2 k];simp only[z2',AB,AA,AF,AE];constructor;{rintro ((h2|⟨h1,hw1⟩)|⟨h1|hw1,x,hx,q⟩|⟨w1,hw1,w2,b2,a0,h1,h2⟩);{exact lI h2};{exact lR (lI ⟨h1,w,by simp,hw1⟩)};{exact lR (lI ⟨h1,x,by simp[hx],q⟩)};{have a0:w.tt≠x.tt:=fun e=>bs.1 (e▸mM hx);exact lR (lR ⟨w,by simp,x,by simp[hx],a0,hw1,q⟩)};{exact lR (lR ⟨w1,by simp[hw1],w2,by simp[b2],a0,h1,h2⟩)}}
     · rintro (h2|⟨h1,x,hx,q⟩|⟨w1,hw1,w2,b2,a0,h1,h2⟩);{exact lI (lI h2)};{rcases mC1 hx with rfl|hx;{exact lI (lR ⟨h1,q⟩)};{exact lR (lI ⟨lI h1,x,hx,q⟩)}}
       · rcases mC1 hw1 with rfl|hw1'<;>rcases mC1 b2 with rfl|hw2'
         {exact absurd rfl a0};{exact lR (lI ⟨lR h1,w2,hw2',h2⟩)};{exact lR (lI ⟨lR h2,w1,hw1',h1⟩)};{exact lR (lR ⟨w1,hw1',w2,hw2',a0,h1,h2⟩)}
lemma W5 {tm fm:ℕ} {S:I ℕ} (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {o:ℕ} (ho:∀ r (hr:r<(a5 tm).length),∀ c (hc:c<(a5 fm).length), o.testBit (GS*r+c)=true ↔ ∃ w∈S,Uq S w ((a5 tm)[r]'hr) ((a5 fm)[c]'hc)) (bs:∀ k,o.testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length) (v:J WS) (cc:∀ w∈v,n3 tm fm w) (hS:∀ w∈v,w.tt∈S) : ∀ (k:J XS->O),
   ∃ xs,m0 o v k=k xs/\xs.map XS.w=v/\∀ e∈xs,Q3 tm fm S e:=by
 induction v with
 | nil => intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih =>
  intro k;have c1:=cc w (by simp);have cx:=hS w (by simp);obtain ⟨wsp_lt,wsp_bit⟩:=c1.fv fy;set u:=w.sp&&&o;have b1:u<2^(GS*(a5 tm).length):=lLT Nat.and_le_left wsp_lt;have c2:∀ r<(a5 tm).length,u.testBit (GS*r+GC)=false:=fun r _=>(by rw[AA,wsp_bit];have a1:(GS*r+GC) %GS=GC:=(by rw[BG,nML (by norm_num [GC,GS]:GC<GS)]);rw[a1,c1.fu];split_ifs with hc;{omega};{simp})
  have m:∀ r (hr:r<(a5 tm).length),∀ c (hc:c<(a5 fm).length),
     u.testBit (GS*r+c)=true ↔ Uq S w.tt ((a5 tm)[r]'hr) ((a5 fm)[c]'hc):=fun r hr c hc=>by
   rw[AA,AE,wsp_bit,ho r hr c hc];have d2:0<GS:=(by norm_num [GS]);have dm:(GS*r+c)/GS=r:=(by rw[mul_add_div d2,nDL (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lTL hc (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);rw[dm,a1,AE,AE,CL];constructor;{rintro ⟨⟨⟨_,cd⟩,hf⟩,x,e4,z⟩;have d0:=(c1.fw hr hc).2 ⟨cd,hf⟩;have e0:w.tt=x:=(by by_contra hne;exact z.2 w.tt cx hne d0);rwa[e0]};{intro z;obtain ⟨cd,hf⟩:=(c1.fw hr hc).1 z.1;exact ⟨⟨⟨hr,cd⟩,hf⟩,w.tt,cx,z⟩}
  have q:(a3 tm).length≤24:=(by rw[b4,BY];exact fx)
  have j:=F9 (u:=u) (bits:=a3 tm) q
   (by rw[b4,BY];exact b1)
   (by rw[b4,BY];exact c2)
  have ch:m0 o (w :: t) k=@rec (fun _=>O) (m0 o t fun a0=>k (⟨w,a9 u %GAllY,e5 u,a9 u⟩ :: a0)) (m0 o t fun a0=>k (⟨w,0,0,0⟩ :: a0))
     (beq u 0):=by
   unfold m0;dsimp only;rw[nl,b8];cases beq u 0<;>simp only[b8]<;>rfl
  rw[ch]
  cases e1:beq u 0 with
  | true => have bh:u=0:=qE e1;obtain ⟨xs',c3,b2,ax⟩:=ih (fun x hx=>cc x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun a0=>k (⟨w,0,0,0⟩ :: a0));refine ⟨⟨w,0,0,0⟩ :: xs',c3,by simp[b2],fun e he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨c1,(p4 _).symm,fun r=>?_,fun c=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,c,hc,z⟩;have:=(m r hr c hc).2 z;rw[bh,AD] at this;exact bN this}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,z⟩;have:=(m r hr c hc).2 z;rw[bh,AD] at this;exact bN this}}};{exact ax e he}
  | false =>
   obtain ⟨xs',c3,b2,ax⟩:=ih (fun x hx=>cc x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun a0=>k (⟨w,a9 u %GAllY,e5 u,a9 u⟩ :: a0));refine ⟨⟨w,a9 u %GAllY,e5 u,a9 u⟩ :: xs',c3,by simp[b2],fun e he=>?_⟩;rcases mC1 he with rfl|he
   · refine ⟨c1,j.1,fun r=>?_,fun c=>?_⟩
     · constructor
       · intro d1
         have c4:r<(a5 tm).length:=by
          by_contra cm;have e2:(a5 tm).length≤r:=nNG cm
          have cb:a9 u %GAllY<2^(a5 tm).length:=by
           have:=m5 (a9 u %GAllY) (a3 tm) q
           rw[← j.1,b4,BY] at this;rw[this];exact mod_lt _ (two_pow_pos _)
          have h0:=nLT (lTL cb (nPL (by omega) e2));rw[d1] at h0;exact bN h0
         have h2:=j.2 r (by rw[b4,BY];exact c4);rw[d1] at h2;obtain ⟨c,e3,b0⟩:=of_decide_eq_true h2.symm;have a2:c<(a5 fm).length:=(by have c5:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at b0;exact b0.2);have hb:=(bs (GS*r+c) c5).2;have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans e3 (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨c4,c,a2,(m r c4 c a2).1 b0⟩
       {rintro ⟨hr,c,hc,z⟩;rw[j.2 r (by rw[b4,BY];exact hr)];exact dT ⟨c,lTL hc fy,(m r hr c hc).2 z⟩}
     {constructor;{intro ca;have c0:c<GC:=(by by_contra cm;have cs:e5 u<2^GC:=(by unfold e5;simp only[y5,nl];exact lLT Nat.and_le_right (by norm_num [GAllY,GC]));have h0:=nLT (lTL cs (nPL (by omega) (nNG cm)));rw[ca] at h0;exact bN h0);rw[L6 fx b1 c0] at ca;obtain ⟨r,hr,b0⟩:=of_decide_eq_true ca;have a2:c<(a5 fm).length:=(by have c5:o.testBit (GS*r+c)=true:=(by rw[AA,AE] at b0;exact b0.2);have hb:=(bs (GS*r+c) c5).2;have a1:(GS*r+c) %GS=c:=(by rw[BG,nML (lt_trans c0 (by norm_num [GC,GS]:GC<GS))]);rwa[a1] at hb);exact ⟨a2,r,hr,(m r hr c a2).1 b0⟩};{rintro ⟨hc,r,hr,z⟩;rw[L6 fx b1 (lTL hc fy)];exact dT ⟨r,hr,(m r hr c hc).2 z⟩}}
   {exact ax e he}
lemma W4 {tm fm:ℕ} {S:I ℕ} (c:∀ r (hr:r<(a5 tm).length),∀ z (hc:z<(a5 fm).length),∀ w∈S,¬ Uq S w ((a5 tm)[r]'hr) ((a5 fm)[z]'hc)) (v:J WS) (a2:∀ w∈v,n3 tm fm w) (hS:∀ w∈v,w.tt∈S) : ∀ (k:J XS->O),
  ∃ xs,L1 v k=k xs/\xs.map XS.w=v/\∀ e∈xs,Q3 tm fm S e:=by
 induction v with
 | nil => intro k;exact ⟨[],rfl,rfl,by simp⟩
 | cons w t ih => intro k;obtain ⟨xs',a1,q,j⟩:=ih (fun x hx=>a2 x (by simp[hx])) (fun x hx=>hS x (by simp[hx])) (fun a0=>k (⟨w,0,0,0⟩ :: a0));refine ⟨⟨w,0,0,0⟩ :: xs',a1,by simp[q],fun e he=>?_⟩;rcases mC1 he with rfl|he;{refine ⟨a2 w (by simp),(p4 _).symm,fun r=>?_,fun z=>?_⟩;{constructor;{intro h;simp at h};{rintro ⟨hr,z,hc,m⟩;exact False.elim (c r hr z hc w.tt (hS w (by simp)) m)}};{constructor;{intro h;simp at h};{rintro ⟨hc,r,hr,m⟩;exact False.elim (c r hr z hc w.tt (hS w (by simp)) m)}}};{exact j e he}
lemma v4 {mz tm fm:ℕ} (fn:mz<2^NCELLS) (ff:tm=T&&&mz) (fr:fm=mz^^^tm) (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {v:J WS} {S:I ℕ} (hr:dn v S) (a2:∀ w∈v,n3 tm fm w) (d0:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {k:J XS->O} :
  let a0:=fM tm fm
  ∃ xs,m8 a0 v cur ws ret k=k xs/\xs.map XS.w=v/\∀ e∈xs,Q3 tm fm S e:=by
 intro a0;obtain ⟨ea,d1⟩:=ah fy v hr.1 a2 0 0 (fun _ h=>by simp at h) (fun _ h=>by simp at h);set p:=F8 a0 v 0 0;have c:∀ k,a0.testBit k=(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length)):=(by intro k;have e0:a4 (a3 fm) fm<2^GC:=(by rw[b4];exact lTL (A7 _ _) (by rw[BY];exact nPL (by omega) fy));have ec:(a3 tm).length=(a5 tm).length:=(by rw[b4,BY]);have h:=(c9 (a4 (a3 tm) tm) (a4 (a3 fm) fm) (a3 tm) e0).2 k;rw[ec,j7,j7] at h;rw[h];cases decide (k/GS<(a5 tm).length)<;>simp)
 have m:p.z1=a0:=by
  apply tE;intro k;rw[ea k,AD,AK,c k];by_cases ax:k/GS<(a5 tm).length/\k %GS<(a5 fm).length;{simp only[ax.1,ax.2,decide_true,CP,CL];have ht:=(b7 tm ((a5 tm)[k/GS])).1 (gM ax.1);have hf:=(b7 fm ((a5 fm)[k %GS])).1 (gM ax.2);obtain ⟨x,c1,b1⟩:=d0 _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a1,rfl⟩:=hr.mem.1 c1;refine ⟨w,a1,?_⟩;rw[(a2 w a1).fv fy |>.2 k];obtain ⟨ex,f2⟩:=((a2 w a1).fw ax.1 ax.2).1 b1;simp[ax.1,ex,f2]}
  · have cd:(decide (k/GS<(a5 tm).length)&&decide (k %GS<(a5 fm).length))=false:=by
      by_cases h1:k/GS<(a5 tm).length;{have h2:¬(k %GS<(a5 fm).length):=fun h2=>ax ⟨h1,h2⟩;simp[h1,h2]};{simp[h1]}
    rw[cd,decide_eq_false_iff_not];rintro ⟨w,a1,bs⟩;rw[(a2 w a1).fv fy |>.2 k] at bs;simp only[AE,CL] at bs;rw[(a2 w a1).fu] at bs;split_ifs at bs with f3;{exact ax ⟨bs.1.1,f3⟩};{exact False.elim bs.2}
 have b2:∀ r (hr_lt:r<(a5 tm).length),∀ q (hc_lt:q<(a5 fm).length),
    (p.z1^^^p.z2).testBit (GS*r+q)=true ↔ ∃ w∈S,Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
  intro r hr_lt q hc_lt;have eb:0<GS:=(by norm_num [GS]);have cx:(GS*r+q)/GS=r:=(by rw[mul_add_div eb,nDL (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS))),BA]);have cs:(GS*r+q) %GS=q:=(by rw[BG,nML (lTL hc_lt (lTr fy (by norm_num [GC,GS]:GC≤GS)))]);have h1:p.z1.testBit (GS*r+q)=true:=(by rw[m,c,cx,cs];simp[hr_lt,hc_lt]);rw[AC,h1,Bool.true_xor]
  have e3:p.z2.testBit (GS*r+q)=false ↔ ∀ w1∈v,∀ w2∈v,w1.tt≠w2.tt->w1.sp.testBit (GS*r+q)=true->w2.sp.testBit (GS*r+q)=false:=by
    constructor
    · intro hf w1 b0 w2 c0 c4 z;by_contra c3;have bh:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
      have:=(d1 (GS*r+q)).2 (lR (lR ⟨w1,b0,w2,c0,c4,z,bh⟩))
      rw[hf] at this;exact bN this
    · intro c5;cases hb:p.z2.testBit (GS*r+q);{rfl}
      · exfalso;rcases (d1 (GS*r+q)).1 hb with h0|⟨h0,_⟩|⟨w1,b0,w2,c0,c4,z,c3⟩;{simp at h0};{simp at h0}
        · have:=c5 w1 b0 w2 c0 c4 z;rw[c3] at this;exact bN this
  have j:∀ w∈v,w.sp.testBit (GS*r+q)=true ↔ x6 w.tt ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=fun w hw=>(by rw[(a2 w hw).fv fy |>.2,cx,cs,(a2 w hw).fw hr_lt hc_lt];simp[hr_lt]);rw[Bool.not_eq_true',e3];constructor
  · intro c5;have ht:=(b7 tm ((a5 tm)[r])).1 (gM hr_lt);have hf:=(b7 fm ((a5 fm)[q])).1 (gM hc_lt);obtain ⟨x,c1,b1⟩:=d0 _ _ ⟨ht.2,hf.2⟩;obtain ⟨w,a1,rfl⟩:=hr.mem.1 c1;refine ⟨w.tt,c1,b1,fun y eq ef d2=>?_⟩;obtain ⟨w2,cm,rfl⟩:=hr.mem.1 eq;have fc:=(j w a1).2 b1;have e4:=(j w2 cm).2 d2
    have:=c5 w a1 w2 cm (Ne.symm ef) fc
    rw[e4] at this;exact bN this
  · rintro ⟨x,c1,b1,c2⟩ w1 b0 w2 c0 c4 z;by_contra c3;have bh:w2.sp.testBit (GS*r+q)=true:=(by cases h:w2.sp.testBit (GS*r+q)<;>simp_all)
    have f0:=(j w1 b0).1 z;have ey:=(j w2 c0).1 bh;have e1:w1.tt=x:=(by by_contra hc;exact c2 w1.tt (hr.mem.2 ⟨w1,b0,rfl⟩) hc f0);have e2:w2.tt=x:=(by by_contra hc;exact c2 w2.tt (hr.mem.2 ⟨w2,c0,rfl⟩) hc ey);exact c4 (e1.trans e2.symm)
 have cc:∀ k,(p.z1^^^p.z2).testBit k=true->k/GS<(a5 tm).length/\k %GS<(a5 fm).length:=by
  intro k hk
  have ch:p.z1.testBit k=true:=by
    cases h1:p.z1.testBit k
    · exfalso
      have h2:p.z2.testBit k=false:=by
        cases e4:p.z2.testBit k;{rfl}
        · rcases (d1 k).1 e4 with h0|⟨h0,_⟩|⟨w1,b0,_,_,_,z,_⟩;{simp at h0};{simp at h0}
          · have:=ea k;rw[h1] at this;simp[show ∃ w∈v,w.sp.testBit k=true from ⟨w1,b0,z⟩] at this
      rw[AC,h1,h2] at hk;exact bN hk
    {rfl}
  rw[m,c k,AE,CL,CL] at ch;exact ch
 have hS:∀ w∈v,w.tt∈S:=fun w hw=>hr.mem.2 ⟨w,hw,rfl⟩
 have ca:m8 a0 v cur ws ret k=@rec (fun _=>O)
    (m0 (p.z1^^^p.z2) v k) (L1 v k) (beq (p.z1^^^p.z2) 0):=by
  unfold m8;have cb:F8 a0 v 0 0=⟨p.z1,p.z2⟩:=rfl;rw[cb];dsimp only;rw[m,AS];dsimp only;rw[nx,b8]
 rw[ca]
 cases f1:beq (p.z1^^^p.z2) 0 with
 | true =>
  have fa:p.z1^^^p.z2=0:=qE f1
  have dm:∀ r (hr_lt:r<(a5 tm).length),∀ q (hc_lt:q<(a5 fm).length),∀ w∈S,¬ Uq S w ((a5 tm)[r]'hr_lt) ((a5 fm)[q]'hc_lt):=by
    intro r hr_lt q hc_lt w es ew
    have:=(b2 r hr_lt q hc_lt).2 ⟨w,es,ew⟩
    rw[fa,AD] at this;exact bN this
  exact W4 dm v a2 hS k
 | false => exact W5 fx fy b2 cc v a2 hS k
lemma C0 {m:ℕ} {v:J WS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {k:J XS->O} (hk:∀ x,k x=true->∃ c' w',ret c' w'=true)
  (h:m8 m v cur ws ret k=true):∃ c' w',ret c' w'=true:=by
 have a2:∀ o l (e:J XS->O),m0 o l e=true->∃ x,e x=true:=by
  intro o l;induction l with
  | nil => intro e q;exact ⟨[],q⟩
  | cons w t ih =>
    intro e q
    have a0:m0 o (w :: t) e=@rec (fun _=>O) (m0 o t fun j=>e (⟨w,a9 (land w.sp o) %GAllY,e5 (land w.sp o),a9 (land w.sp o)⟩ :: j)) (m0 o t fun j=>e (⟨w,0,0,0⟩ :: j))
      (beq (land w.sp o) 0):=by
     unfold m0;dsimp only;rw[b8];cases beq (land w.sp o) 0<;>simp only[b8]<;>rfl
    rw[a0] at q;cases hu:beq (land w.sp o) 0<;>rw[hu] at q
    {obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩};{obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩}
 have a1:∀ l (e:J XS->O),L1 l e=true->∃ x,e x=true:=by
  intro l;induction l with
  | nil => intro e q;exact ⟨[],q⟩
  | cons w t ih => intro e q;obtain ⟨r,hr⟩:=ih _ q;exact ⟨_,hr⟩
 unfold m8 at h;cases hp:F8 m v 0 0 with
 | mk z1 z2 =>
  rw[hp] at h;dsimp only at h;cases hz:beq z1 m<;>simp only[hz,b8] at h
  {exact ⟨cur,ws,h⟩}
  · cases ho:beq (xor z1 z2) 0<;>simp only[ho] at h
    {obtain ⟨x,z⟩:=a2 _ v k h;exact hk x z};{obtain ⟨x,z⟩:=a1 v k h;exact hk x z}
structure D6 (tm fm : ℕ) (S : I ℕ) (env : ℕ->ℕ->ℕ->Prop) (a : XS) : Prop where
 mem:a.w.tt∈S
 ws:n3 tm fm a.w
 hx:∀ r,a.x.testBit r=true->∃ hr:r<(a5 tm).length,∃ ci,∃ hc:ci<(a5 fm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
 hy:∀ ci,a.y.testBit ci=true->∃ hc:ci<(a5 fm).length,∃ r,∃ hr:r<(a5 tm).length,
  env a.w.tt ((a5 tm)[r]) ((a5 fm)[ci])
def b9 (tm fm:ℕ) (S:I ℕ) (c:ℕ->ℕ->ℕ->Prop) (a:XS):Prop:=D6 tm fm S c a/\a.xs=a6 a.x (a3 tm)
lemma b9.of_XOk {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {t:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:KS tm fm S hi f t c Pi) {a:XS} (z:a.w.tt∈S) (j:Q3 tm fm S a) :
  b9 tm fm S t a:=by
 refine ⟨⟨z,j.1,fun r hr=>?_,fun ci hc=>?_⟩,j.2.1⟩;{obtain ⟨e,ci,h,m⟩:=(j.2.2.1 r).1 hr;have v:=((b7 tm _).1 (gM e)).2;have x:=((b7 fm _).1 (gM h)).2;exact ⟨e,ci,h,q.uq_env ⟨v,x⟩ m⟩};{obtain ⟨h,r,e,m⟩:=(j.2.2.2 ci).1 hc;have v:=((b7 tm _).1 (gM e)).2;have x:=((b7 fm _).1 (gM h)).2;exact ⟨h,r,e,q.uq_env ⟨v,x⟩ m⟩}
lemma g8 {tm fm hi:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {h:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (e:KS tm fm S hi f h c Pi) {a b:XS} (m:D6 tm fm S h a) (hb:D6 tm fm S h b)
  (q:a.w.tt≠b.w.tt) (j:v9 a b=true):c a.w.tt≠c b.w.tt:=by
 unfold v9 at j;cases hx:beq (land a.x b.x) 0;{simp only[hx] at j;cases hy:beq (land a.y b.y) 0;{obtain ⟨r,a1,z⟩:=j6 hx;obtain ⟨ci,a0,v⟩:=j6 hy;obtain ⟨hr,ci1,_,e1⟩:=m.hx r a1;obtain ⟨_,ci2,_,e2⟩:=hb.hx r z;obtain ⟨hc,r1,_,e3⟩:=m.hy ci a0;obtain ⟨_,r2,_,e4⟩:=hb.hy ci v;have ea:=e.fk a.w.tt m.mem _ _ _ _ e1 e3;have eb:=e.fk b.w.tt hb.mem _ _ _ _ e2 e4;exact fun t=>e.s1 a.w.tt m.mem b.w.tt hb.mem q t _ _ ea eb};{simp only[hy] at j;exact bN j}};{simp only[hx] at j;exact bN j}
lemma am {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (z:KS tm fm S 0 f a0 c Pi) {xs:J XS} (j:(xs.map (fun e=>e.w.tt)).Nodup) (q:∀ u∈xs,D6 tm fm S a0 u) :
  ∀ m,(∀ u∈m,D6 tm fm S a0 u)->(∀ u∈xs,∀ v∈m,u.w.tt≠v.w.tt)->an xs m=false:=by
 induction xs with
 | nil => intro _ _ _;rfl
 | cons a t ih =>
  intro m hm h;rw[BM,BU] at j;have ha:=q a (by simp);have ax:c a.w.tt=0:=Nat.le_zero.1 (z.lab a.w.tt ha.mem)
  have r:B3 a m=false:=by
   clear ih j q
   induction m with
   | nil => rfl
   | cons u ms ihm => change @rec (fun _=>O) (B3 a ms) true (v9 a u)=false;have hu:=hm u (by simp);have a2:c u.w.tt=0:=Nat.le_zero.1 (z.lab u.w.tt hu.mem);have a1:a.w.tt≠u.w.tt:=h a (by simp) u (by simp);cases hh:v9 a u;{exact ihm (fun x hx=>hm x (by simp[hx])) (fun x hx y hy=>h x hx y (by simp[hy]))};{exfalso;exact g8 z ha hu a1 hh (ax.trans a2.symm)}
  change @rec (fun _=>O) (@rec (fun _=>O) (an t (a :: m)) true (B3 a m)) (an t m) (beq a.x 0)=false;cases hx:beq a.x 0;{simp only[hx,r];refine ih j.2 (fun u hu=>q u (by simp[hu])) (a :: m) (fun u hu=>by rcases mC1 hu with rfl|hu;exact ha;exact hm u hu) (fun u hu v hv=>by rcases mC1 hv with rfl|hv;exact fun e=>j.1 (e▸mM hu);exact h u (by simp[hu]) v hv)};{exact ih j.2 (fun u hu=>q u (by simp[hu])) m hm (fun u hu v hv=>h u (by simp[hu]) v hv)}
structure d4 (tm fm hi : ℕ) (Pi : ℕ->ℕ->ℕ->Prop) (Xhc Xhs Yh : ℕ) : Prop where
 hxs:Xhs=a6 Xhc (a3 tm)
 hy_lt:Yh<2^GC
 hx:∀ r,Xhc.testBit r=true->∃ hr:r<(a5 tm).length,∃ f,Pi hi ((a5 tm)[r]) f
 hy:∀ ci,Yh.testBit ci=true->∃ hc:ci<(a5 fm).length,∃ t,Pi hi t ((a5 fm)[ci])
def R6 (e:ℕ) (c:ℕ->ℕ) (cm:H9):Prop:=
 (∀ x∈cm.a,∀ y∈cm.a,c x.w.tt=c y.w.tt) /\
 (∀ x∈cm.b,∀ y∈cm.b,c x.w.tt=c y.w.tt) /\
 (∀ x∈cm.a,∀ y∈cm.b,c x.w.tt≠c y.w.tt) /\
 (∀ x∈cm.a,c x.w.tt=0\/c x.w.tt=e) /\
 (∀ x∈cm.b,c x.w.tt=0\/c x.w.tt=e)
def z6 (cm:H9):Prop:=
 (cm.b=[]->cm.a.length=1) /\
 (cm.b≠[]->(∀ x∈cm.a,∃ y∈cm.b,v9 x y=true)/\(∀ y∈cm.b,∃ x∈cm.a,v9 y x=true))
lemma ds (a b:XS):v9 a b=v9 b a:=by unfold v9;simp only[nl];rw[Nat.and_comm a.x b.x,Nat.and_comm a.y b.y]
lemma D1 {α:Type*} {l:J α} {x y:α} (h:l.length=1) (e:x∈l) (c:y∈l):x=y:=by
 cases l with
 | nil => simp at h
 | cons a t =>
  cases t with
  | nil => simp at e c;rw[e,c]
  | cons _ _ => simp at h
lemma p7 {f:XS} {m:J XS} (h:B3 f m=true):∃ e∈m,v9 f e=true:=by
 induction m with
 | nil => exact bN h
 | cons e t ih => change @rec (fun _=>O) (B3 f t) true (v9 f e)=true at h;cases j:v9 f e;{rw[j] at h;obtain ⟨u,q,c⟩:=ih h;exact ⟨u,by simp[q],c⟩};{exact ⟨e,by simp,j⟩}
lemma bc {onOdd:O} {k:J H9->O} (e:onOdd=true->False) (f:XS) (j:J H9) :
  ∀ a b r,z3 onOdd k f j a b r=true->∃ cs',k cs'=true:=by
 induction j with
 | nil => intro a b r h;exact ⟨⟨a,b⟩ :: r,h⟩
 | cons c t ih =>
  intro a b r h
  change @rec (fun _=>O)
   (@rec (fun _=>O) (z3 onOdd k f t a b (c :: r)) (z3 onOdd k f t (g6 c.a a) (g6 c.b b) r) (B3 f c.b))
   (@rec (fun _=>O) (z3 onOdd k f t (g6 c.b a) (g6 c.a b) r) onOdd (B3 f c.b))
   (B3 f c.a)=true at h
  cases m:B3 f c.a<;>cases hb:B3 f c.b<;>simp only[m,hb] at h
  {exact ih a b (c :: r) h};{exact ih (g6 c.a a) (g6 c.b b) r h};{exact ih (g6 c.b a) (g6 c.a b) r h};{exact False.elim (e h)}
def a8 (c:J H9):J XS:=c.flatMap (fun cm=>cm.a++cm.b)
lemma T0 {tm fm hi:ℕ} {S:I ℕ} {f0:ℕ->ℕ->ℕ} {ec:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (ey:KS tm fm S hi f0 ec c Pi) (h7:1≤hi) (onOdd:O) (k:J H9->O) (f:XS) (bh:D6 tm fm S ec f) (e3:c f.w.tt=0\/c f.w.tt=hi) : ∀ (cs:J H9) (a b:J XS) (r:J H9), ((a8 cs++a++b++a8 r).map (fun e=>e.w.tt)).Nodup -> (∀ e∈a8 cs++a++b++a8 r,D6 tm fm S ec e) -> (∀ cm∈cs,R6 hi c cm/\z6 cm)->(∀ cm∈r,R6 hi c cm/\z6 cm) -> R6 hi c ⟨a,b⟩->z6 ⟨a,b⟩->f∈a->(∀ x∈a,c x.w.tt=c f.w.tt)->(∀ x∈b,c x.w.tt≠c f.w.tt) -> ∃ b1,z3 onOdd k f cs a b r=k b1 /\ (a8 b1).Perm (a8 cs++a++b++a8 r) /\
     ∀ cm∈b1,R6 hi c cm/\z6 cm:=by
 intro cs;induction cs with
 | nil => intro a b r _ _ _ c2 c1 ax _ _ _;refine ⟨⟨a,b⟩ :: r,rfl,?_,fun cm hcm=>?_⟩;{simp only[a8,CU,CA,CV,BS];exact Perm.refl _};{rcases mC1 hcm with rfl|hcm;exact ⟨c1,ax⟩;exact c2 cm hcm}
 | cons cm t ih =>
  intro a b r ft fa bs c2 c1 ax ch d0 hb_ne;obtain ⟨j,b2⟩:=bs cm (by simp);have a0:∀ e∈cm.a++cm.b,e.w.tt≠f.w.tt:=fun e he h=>(by have gk:e∈a8 (cm :: t):=mem_flatMap.2 ⟨cm,by simp,he⟩;have f3:=ft;rw[CF,BT] at f3;have f2:=f3.1;rw[CF,BT] at f2;have f1:=f2.1;rw[CF,BT] at f1;exact f1.2.2 _ (mM gk) _ (mM ch) h);have a2:∀ e∈cm.a++cm.b,D6 tm fm S ec e:=fun e he=>fa e (by simp only[BJ];exact lI (lI (lI (mem_flatMap.2 ⟨cm,by simp,he⟩))))
  have v:∀ (a' b':J XS) (r':J H9), (a8 t++a'++b'++a8 r').Perm (a8 (cm :: t)++a++b++a8 r) -> ((a8 t++a'++b'++a8 r').map (fun e=>e.w.tt)).Nodup /\ (∀ e∈a8 t++a'++b'++a8 r',D6 tm fm S ec e):=fun a' b' r' hp =>
    ⟨(hp.map _).nodup_iff.2 ft,fun e he=>fa e (hp.subset he)⟩
  change ∃ b1,@rec (fun _=>O)
    (@rec (fun _=>O) (z3 onOdd k f t a b (cm :: r)) (z3 onOdd k f t (g6 cm.a a) (g6 cm.b b) r) (B3 f cm.b))
    (@rec (fun _=>O) (z3 onOdd k f t (g6 cm.b a) (g6 cm.a b) r) onOdd (B3 f cm.b))
    (B3 f cm.a)=k b1/\_
  cases ha:B3 f cm.a<;>cases hb:B3 f cm.b
  · have c3:(a8 t++a++b++a8 (cm :: r)).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CV]
     have p1:((cm.a++cm.b)++(t.flatMap (fun c=>c.a++c.b)++a++b++r.flatMap (fun c=>c.a++c.b))).Perm
           (t.flatMap (fun c=>c.a++c.b)++a++b++((cm.a++cm.b)++r.flatMap (fun c=>c.a++c.b))):=by
       have:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b)++a++b)
       simpa only[BS] using this.append_right (r.flatMap (fun c=>c.a++c.b))
     simpa only[BS] using p1.symm
    obtain ⟨c4,b0⟩:=v a b (cm :: r) c3
    obtain ⟨b1,cb,ca,c5⟩:=ih a b (cm :: r) c4 b0
     (fun x hx=>bs x (by simp[hx])) (fun x hx=>by rcases mC1 hx with rfl|hx;exact ⟨j,b2⟩;exact c2 x hx)
     c1 ax ch d0 hb_ne
    exact ⟨b1,cb,ca.trans c3,c5⟩
  · obtain ⟨e0,a1,d1⟩:=p7 hb
    have z:cm.b≠[]:=fun h0=>by simp[h0] at a1
    have dm:=g8 ey bh (a2 e0 (by simp[a1])) (Ne.symm (a0 e0 (by simp[a1]))) d1
    have eq:∀ x∈cm.b,c x.w.tt≠c f.w.tt:=fun x hx=>by rw[j.2.1 x hx e0 a1];exact dm.symm
    have ex:∀ x∈cm.a,c x.w.tt=c f.w.tt:=fun x hx=>(by have h1:=j.2.2.1 x hx e0 a1;have ff:=j.2.2.2.1 x hx;have d2:=j.2.2.2.2 e0 a1;omega)
    have c3:(a8 t++g6 cm.a a++g6 cm.b b++a8 r).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CV,d5]
     have p1:(cm.a++cm.b++t.flatMap (fun c=>c.a++c.b)++a++b).Perm
           (t.flatMap (fun c=>c.a++c.b)++cm.a++a++cm.b++b):=by
       have q1:=pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b));have q2:=pAC (l₁:=cm.b) (l₂:=a);have s1:=q1.append_right (a++b);have s2:=(Perm.append_left (t.flatMap (fun c=>c.a++c.b)++cm.a) (q2.append_right b));simp only[BS] at s1 s2 ⊢;exact s1.trans s2
     simpa only[BS] using (p1.append_right (r.flatMap (fun c=>c.a++c.b))).symm
    obtain ⟨c4,b0⟩:=v (g6 cm.a a) (g6 cm.b b) r c3;have m:∀ x∈g6 cm.a a,c x.w.tt=c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (ex x) (d0 x));have q:∀ x∈g6 cm.b b,c x.w.tt≠c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (eq x) (hb_ne x))
    have eb:R6 hi c ⟨g6 cm.a a,g6 cm.b b⟩:=by
     refine ⟨fun x hx y hy=>(m x hx).trans (m y hy).symm, fun x hx y hy=>?_, fun x hx y hy fn=>q y hy (fn.symm.trans (m x hx)),
          fun x hx=>by rw[m x hx];exact e3,
          fun x hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.2 x) (c1.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ff:=hx.elim (j.2.2.2.2 x) (c1.2.2.2.2 x);have g0:=hy.elim (j.2.2.2.2 y) (c1.2.2.2.2 y);omega
    have cx:z6 ⟨g6 cm.a a,g6 cm.b b⟩:=by
     refine ⟨fun h0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) z,fun _=>⟨fun x hx=>?_,fun y hy=>?_⟩⟩;{dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2;{obtain ⟨y,hy,cd⟩:=(b2.2 z).1 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cd⟩};{by_cases c0:b=[];{have fc:=D1 (ax.1 c0) h2 ch;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a1,fc▸d1⟩};{obtain ⟨y,hy,cd⟩:=(ax.2 c0).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cd⟩}}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{obtain ⟨x,hx,cc⟩:=(b2.2 z).2 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cc⟩}
       · have c0:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cc⟩:=(ax.2 c0).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cc⟩
    obtain ⟨b1,cb,ca,c5⟩:=ih (g6 cm.a a) (g6 cm.b b) r c4 b0
     (fun x hx=>bs x (by simp[hx])) c2 eb cx (by rw[d5];exact mR _ ch) m q
    exact ⟨b1,cb,ca.trans c3,c5⟩
  · obtain ⟨e0,a1,d1⟩:=p7 ha
    have ea:cm.a≠[]:=fun h0=>by simp[h0] at a1
    have dm:=g8 ey bh (a2 e0 (by simp[a1])) (Ne.symm (a0 e0 (by simp[a1]))) d1
    have ew:∀ x∈cm.a,c x.w.tt≠c f.w.tt:=fun x hx=>by rw[j.1 x hx e0 a1];exact dm.symm
    have es:∀ x∈cm.b,c x.w.tt=c f.w.tt:=fun x hx=>(by have h1:=j.2.2.1 e0 a1 x hx;have ff:=j.2.2.2.2 x hx;have d2:=j.2.2.2.1 e0 a1;omega)
    have c3:(a8 t++g6 cm.b a++g6 cm.a b++a8 r).Perm (a8 (cm :: t)++a++b++a8 r):=by
     simp only[a8,CV,d5]
     have p1:(cm.a++cm.b++t.flatMap (fun c=>c.a++c.b)++a++b).Perm
           (t.flatMap (fun c=>c.a++c.b)++cm.b++a++cm.a++b):=by
       have q0:=(pAC (l₁:=cm.a) (l₂:=cm.b)).append_right (t.flatMap (fun c=>c.a++c.b)++a++b);have q1:=(pAC (l₁:=cm.b++cm.a) (l₂:=t.flatMap (fun c=>c.a++c.b))).append_right (a++b);have q2:=Perm.append_left (t.flatMap (fun c=>c.a++c.b)++cm.b) ((pAC (l₁:=cm.a) (l₂:=a)).append_right b);simp only[BS] at q0 q1 q2 ⊢;exact (q0.trans q1).trans q2
     simpa only[BS] using (p1.append_right (r.flatMap (fun c=>c.a++c.b))).symm
    obtain ⟨c4,b0⟩:=v (g6 cm.b a) (g6 cm.a b) r c3;have m:∀ x∈g6 cm.b a,c x.w.tt=c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (es x) (d0 x));have q:∀ x∈g6 cm.a b,c x.w.tt≠c f.w.tt:=fun x hx=>(by rw[d5,BJ] at hx;exact hx.elim (ew x) (hb_ne x))
    have eb:R6 hi c ⟨g6 cm.b a,g6 cm.a b⟩:=by
     refine ⟨fun x hx y hy=>(m x hx).trans (m y hy).symm, fun x hx y hy=>?_, fun x hx y hy fn=>q y hy (fn.symm.trans (m x hx)),
          fun x hx=>by rw[m x hx];exact e3,
          fun x hx=>by dsimp only at hx;rw[d5,BJ] at hx;exact hx.elim (j.2.2.2.1 x) (c1.2.2.2.2 x)⟩
     have h1:=q x hx;have h2:=q y hy;dsimp only at hx hy;rw[d5,BJ] at hx hy;have ff:=hx.elim (j.2.2.2.1 x) (c1.2.2.2.2 x);have g0:=hy.elim (j.2.2.2.1 y) (c1.2.2.2.2 y);omega
    have cx:z6 ⟨g6 cm.b a,g6 cm.a b⟩:=by
     refine ⟨fun h0=>absurd (by dsimp only at h0;rw[d5] at h0;exact (List.append_eq_nil_iff.1 h0).1) ea,fun _=>⟨fun x hx=>?_,fun y hy=>?_⟩⟩
     · dsimp only at hx;rw[d5,BJ] at hx;rcases hx with h1|h2
       · have z:cm.b≠[]:=fun h0=>by simp[h0] at h1
         obtain ⟨y,hy,cd⟩:=(b2.2 z).2 x h1;exact ⟨y,by dsimp only;rw[d5];exact mL _ hy,cd⟩
       {by_cases c0:b=[];{have fc:=D1 (ax.1 c0) h2 ch;exact ⟨e0,by dsimp only;rw[d5];exact mL _ a1,fc▸d1⟩};{obtain ⟨y,hy,cd⟩:=(ax.2 c0).1 x h2;exact ⟨y,by dsimp only;rw[d5];exact mR _ hy,cd⟩}}
     · dsimp only at hy;rw[d5,BJ] at hy;rcases hy with h1|h2;{by_cases e4:cm.b=[];{have fr:=D1 (b2.1 e4) h1 a1;exact ⟨f,by dsimp only;rw[d5];exact mR _ ch,fr▸(ds e0 f).trans d1⟩};{obtain ⟨x,hx,cc⟩:=(b2.2 e4).1 y h1;exact ⟨x,by dsimp only;rw[d5];exact mL _ hx,cc⟩}}
       · have c0:b≠[]:=fun h0=>by simp[h0] at h2
         obtain ⟨x,hx,cc⟩:=(ax.2 c0).2 y h2;exact ⟨x,by dsimp only;rw[d5];exact mR _ hx,cc⟩
    obtain ⟨b1,cb,ca,c5⟩:=ih (g6 cm.b a) (g6 cm.a b) r c4 b0
     (fun x hx=>bs x (by simp[hx])) c2 eb cx (by rw[d5];exact mR _ ch) m q
    exact ⟨b1,cb,ca.trans c3,c5⟩
  {exfalso;obtain ⟨e1,ef,h4⟩:=p7 ha;obtain ⟨e2,d2,gs⟩:=p7 hb;have h6:=g8 ey bh (a2 e1 (by simp[ef])) (Ne.symm (a0 e1 (by simp[ef]))) h4;have h5:=g8 ey bh (a2 e2 (by simp[d2])) (Ne.symm (a0 e2 (by simp[d2]))) gs;have gc:=j.2.2.1 e1 ef e2 d2;have h1:=j.2.2.2.1 e1 ef;have h2:=j.2.2.2.2 e2 d2;omega}
def j9 (j:J H9) (free:J XS) (e:J H9):J XS×J H9:=
 List.rec (motive:=fun _=>J XS->J H9->J XS×J H9) Prod.mk
  (fun c _ h free e => List.rec (motive:=fun _=>J XS×J H9) (h (g6 c.a free) e) (fun _ _ _=>h free (c :: e)) c.b) j free e
lemma J5 (j:J H9):∀ free e (k:J XS->J H9->O),
  s9 j free e k=k (j9 j free e).1 (j9 j free e).2:=by
 induction j with
 | nil => intro free e k;rfl
 | cons c t ih =>
  intro free e k
  cases h:c.b with
  | nil => change List.rec (motive:=fun _=>O) (s9 t (g6 c.a free) e k) (fun _ _ _=>s9 t free (c :: e) k) c.b=_;have h1:j9 (c :: t) free e=j9 t (g6 c.a free) e:=(by unfold j9;simp[h]);simp only[h,h1];exact ih _ _ k
  | cons b0 bs => change List.rec (motive:=fun _=>O) (s9 t (g6 c.a free) e k) (fun _ _ _=>s9 t free (c :: e) k) c.b=_;have h1:j9 (c :: t) free e=j9 t free (c :: e):=(by unfold j9;simp[h]);simp only[h,h1];exact ih _ _ k
lemma L9 (r:J H9):∀ free e,(∀ c∈e,c.b≠[]) ->
  let q:=j9 r free e
  (q.1++a8 q.2).Perm (a8 r++free++a8 e) /\
  (∀ c∈q.2,c∈r\/c∈e) /\
  (∀ c∈q.2,c.b≠[]):=by
 induction r with
 | nil => intro free e h;dsimp only[j9,a8,CU,CA];exact ⟨Perm.refl _,fun c hc=>lR hc,h⟩
 | cons cm t ih =>
  intro free e h
  cases j:cm.b with
  | nil => have m:j9 (cm :: t) free e=j9 t (g6 cm.a free) e:=(by unfold j9;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih (g6 cm.a free) e h;refine ⟨h1.trans ?_,fun c hc=>(h2 c hc).imp (mC _) id,h3⟩;simp only[a8,CV,j,BR,d5];have p:=(pAC (l₁:=cm.a) (l₂:=t.flatMap (fun c=>c.a++c.b))).append_right (free++e.flatMap (fun c=>c.a++c.b));simpa only[BS] using p.symm
  | cons b0 bs => have m:j9 (cm :: t) free e=j9 t free (cm :: e):=(by unfold j9;simp[j]);dsimp only;rw[m];obtain ⟨h1,h2,h3⟩:=ih free (cm :: e) (fun c hc=>by rcases mC1 hc with rfl|hc;simp[j];exact h c hc);refine ⟨h1.trans ?_,fun c hc=>?_,h3⟩;{simp only[a8,CV];have p:=(pAC (l₁:=cm.a++cm.b) (l₂:=t.flatMap (fun c=>c.a++c.b)++free)).append_right (e.flatMap (fun c=>c.a++c.b));simpa only[BS] using p.symm};{rcases h2 c hc with v|hnt';{exact lI (mC _ v)};{rcases mC1 hnt' with rfl|hnt';exact lI (by simp);exact lR hnt'}}
lemma U3 (F:ℕ->ℕ->O) (onOdd:O) :
  ∀ l e,n7 F onOdd l e=true->onOdd=true\/∃ v1 v2,F v1 v2=true:=by
 intro l;induction l with
 | nil =>
  intro e h;change s9 e [] [] (fun _ nt=>g3 nt F)=true at h;rw[J5] at h
  cases r:(j9 e [] []).2 with
  | nil => rw[r] at h;exact lR ⟨1,1,h⟩
  | cons c m =>
   rw[r] at h;cases m with
   | nil =>
    cases j:c.a with
    | nil => simp[g3,j] at h;exact lR ⟨0,0,h⟩
    | cons a0 as =>
     cases as with
     | nil =>
      cases hb:c.b with
      | nil => simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs =>
       cases bs with
       | nil => simp[g3,j,hb] at h;exact lR ⟨a0.w.tt,b0.w.tt,h⟩
       | cons _ _ => simp[g3,j,hb] at h;exact lR ⟨a0.w.tt,0,h⟩
     | cons _ _ =>
      cases hb:c.b with
      | nil => simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
      | cons b0 bs =>
       cases bs with
       | nil => simp[g3,j,hb] at h;exact lR ⟨b0.w.tt,0,h⟩
       | cons _ _ => simp[g3,j,hb] at h;exact lR ⟨0,0,h⟩
   | cons _ _ => simp[g3] at h;exact lR ⟨0,0,h⟩
 | cons f t ih =>
  intro e h;change @rec (fun _=>O) (z3 onOdd (n7 F onOdd t) f e [f] [] []) (n7 F onOdd t e) (beq f.x 0)=true at h;cases hx:beq f.x 0<;>simp only[hx] at h
  {by_cases q:onOdd=true;{exact lI q};{obtain ⟨z,v⟩:=bc (fun ht=>q ht) f e [f] [] [] h;exact ih z v}};{exact ih e h}
lemma r3 {c e t:ℕ} (h:g1 c e t=false):t≠c:=fun j=>by subst j;unfold g1 at h;rw[AS] at h;cases h1:beq t 1<;>rw[h1] at h<;>exact bN h
lemma J3 {c e t:ℕ} (h:g1 c e t=false):t≠e:=fun j=>by subst j;unfold g1 at h;rw[AS] at h;cases h1:beq c 1<;>cases h2:beq t c<;>rw[h1,h2] at h<;>exact bN h
lemma R3 {tm fm:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {hv:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h7:KS tm fm S 1 f hv c Pi) {xs:J XS} (hp:(xs.map (fun e=>e.w.tt)).Nodup) (e3:∀ e∈xs,D6 tm fm S hv e) (F:ℕ->ℕ->O) (onOdd:O) : ∃ v1 v2,n7 F onOdd xs []=F v1 v2 /\ (v1=0->∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\
   (∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true):=by
 have gc:∀ e∈xs,c e.w.tt=0\/c e.w.tt=1:=fun e v=>by
  have:=h7.lab e.w.tt (e3 e v).mem;omega
 have h4:∀ (l:J XS) (cs:J H9), ((l.filter (fun e=>!beq e.x 0)++a8 cs).map (fun e=>e.w.tt)).Nodup -> (∀ e∈l,e∈xs)->(∀ e∈a8 cs,e∈xs) -> (∀ cm∈cs,R6 1 c cm/\z6 cm) -> ∃ c0,n7 F onOdd l cs=n7 F onOdd [] c0 /\ (a8 c0).Perm (l.filter (fun e=>!beq e.x 0)++a8 cs) /\
     (∀ cm∈c0,R6 1 c cm/\z6 cm):=by
  intro l;induction l with
  | nil => intro cs _ _ _ f3;exact ⟨cs,rfl,Perm.refl _,f3⟩
  | cons e t ih =>
   intro cs b2 hl h5 f3
   change ∃ c0,@rec (fun _=>O)
     (z3 onOdd (n7 F onOdd t) e cs [e] [] [])
     (n7 F onOdd t cs) (beq e.x 0)=_/\_
   cases hx:beq e.x 0
   · simp only[hx,CE,CT,↓reduceIte,CB] at b2 ⊢;have ew:=hl e (by simp);have ec:((a8 cs++[e]++[]++a8 []).map (fun (u:XS)=>u.w.tt)).Nodup:=(by simp only[a8,CU,BR];rw[BM,BU] at b2;have d1:(a8 cs).Sublist (t.filter (fun x=>!beq x.x 0)++a8 cs):=List.sublist_append_right _ _;have fa:=b2.2.sublist (d1.map _);have d0:e.w.tt∉(a8 cs).map (fun (u:XS)=>u.w.tt):=fun hm=>b2.1 ((d1.map _).subset hm);exact ((pAC (l₁:=a8 cs) (l₂:=[e])).map _).nodup_iff.2 (nodup_cons.2 ⟨d0,fa⟩));have h6:R6 1 c ⟨[e],[]⟩:=⟨fun x hx y hy=>by simp at hx hy;rw[hx,hy],by simp,by simp,fun x hx=>by simp at hx;rw[hx];exact gc e ew,by simp⟩;have fr:z6 ⟨[e],[]⟩:=⟨fun _=>rfl,fun h0=>absurd rfl h0⟩
     obtain ⟨h8,hz,dm,hn⟩:=T0 h7 le_rfl onOdd _ e (e3 e ew) (gc e ew) cs [e] [] [] ec
      (fun u hu=>by simp only[a8,CU,BR,BJ,BW] at hu;rcases hu with h1|rfl;exact e3 u (h5 u h1);exact e3 u ew)
      f3 (by simp) h6 fr (by simp) (fun x hx=>by simp at hx;rw[hx]) (by simp)
     have e0:(t.filter (fun x=>!beq x.x 0)++a8 h8).Perm (e :: (t.filter (fun x=>!beq x.x 0)++a8 cs)):=(by have p1:(a8 h8).Perm (e :: a8 cs):=(by refine dm.trans ?_;simpa only[a8,CU,BR,BX] using pAC (l₁:=a8 cs) (l₂:=[e]));exact (Perm.append_left _ p1).trans pMd)
     obtain ⟨c0,hj,f2,hk⟩:=ih h8 ((e0.map _).nodup_iff.2 b2) (fun u hu=>hl u (by simp[hu]))
      (fun u hu=>by have:=dm.subset hu;simp only[a8,CU,BR,BJ,BW] at this;rcases this with h1|rfl;exact h5 u h1;exact ew) hn
     exact ⟨c0,hz.trans hj,f2.trans e0,hk⟩
   {simp only[hx,CE,CS,AJ,↓reduceIte] at b2 ⊢;exact ih cs b2 (fun u hu=>hl u (by simp[hu])) h5 f3}
 have eb:((xs.filter (fun e=>!beq e.x 0)++a8 []).map (fun e=>e.w.tt)).Nodup:=(by simp only[a8,CU,BR];exact hp.sublist (filter_sublist.map _));obtain ⟨c0,ff,c2,fc⟩:=h4 xs [] eb (fun _ h=>h) (by simp[a8]) (by simp);set pr:=j9 c0 [] [];obtain ⟨ea,c4,d2⟩:=L9 c0 [] [] (by simp);have ax:∀ e∈a8 pr.2,e∈xs.filter (fun x=>!beq x.x 0):=fun e v=>(by obtain ⟨cm,ch,hs⟩:=mem_flatMap.1 v;have fn:cm∈c0:=(c4 cm ch).elim id (fun h0=>by simp at h0);have hm:=c2.subset (mem_flatMap.2 ⟨cm,fn,hs⟩);simpa only[a8,CU,BR] using hm);have j:∀ e∈a8 pr.2,e∈xs:=fun e v=>(mem_filter.1 (ax e v)).1;have c5:∀ e∈a8 pr.2,e.w.tt≠0:=fun e v h0=>(by have hd:e.x≠0:=(by have hf:=(mem_filter.1 (ax e v)).2;intro hx0;rw[hx0] at hf;simp at hf);obtain ⟨r,hr⟩:∃ r,e.x.testBit r=true:=(by by_contra gs;push Not at gs;exact hd (tE fun r=>by rw[AD];cases hb:e.x.testBit r;rfl;exact absurd hb (gs r)));obtain ⟨_,ci,_,hq⟩:=(e3 e (j e v)).hx r hr;have ft:=(h7.fp e.w.tt (e3 e (j e v)).mem _ _ hq).1;rw[h0,AD] at ft;exact bN ft);have e1:((a8 pr.2).map (fun e=>e.w.tt)).Nodup:=(by have eq:(pr.1++a8 pr.2).Perm (xs.filter (fun e=>!beq e.x 0)):=(by refine ea.trans ?_;simpa only[a8,CU,BR] using c2);have cd:=(eq.map _).nodup_iff.2 (hp.sublist (filter_sublist.map _));rw[CF,BT] at cd;exact cd.2.1);have c1:∀ cm∈pr.2,z6 cm:=fun cm ch=>((c4 cm ch).elim (fc cm) (fun h0=>by simp at h0)).2;rw[ff];change ∃ v1 v2,s9 c0 [] [] (fun _ nt=>g3 nt F)=F v1 v2/\_;rw[J5]
 cases ca:pr.2 with
 | nil => refine ⟨1,1,rfl,fun h=>by omega,fun u hu=>?_⟩;simp[g1] at hu
 | cons cm1 hc =>
  cases hc with
  | nil =>
   have hE:=c1 cm1 (by rw[ca];simp);have hb_ne:=d2 cm1 (by rw[ca];simp);have q:((cm1.a++cm1.b).map (fun e=>e.w.tt)).Nodup:=(by simpa only[a8,ca,CV,CU,BR] using e1);rw[CF,BT] at q;have m:∀ e∈cm1.a++cm1.b,e∈xs:=fun e v=>j e (by simp[a8,ca,v]);have cx:∀ e∈cm1.a++cm1.b,e.w.tt≠0:=fun e v=>c5 e (by simp[a8,ca,v])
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
       | nil => refine ⟨a0.w.tt,b0.w.tt,by simp[g3,ha,hb],fun h0=>absurd h0 (cx a0 (by simp[ha])),fun u hu=>?_⟩;have e4:u≠a0.w.tt:=r3 hu;have ef:u≠b0.w.tt:=J3 hu;obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a0 (by simp[ha]);rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a0,m a0 (by simp[ha]),b0,m b0 (by simp[hb]), q.2.2 _ (by simp[ha]) _ (by simp[hb]),Ne.symm e4,Ne.symm ef,hh⟩
       | cons b1 bs' => refine ⟨a0.w.tt,0,by simp[g3,ha,hb],fun h0=>absurd h0 (cx a0 (by simp[ha])),fun u hu=>?_⟩;have e4:u≠a0.w.tt:=r3 hu;have cb:=q.2.1;rw[hb,BM,BU] at cb;have ex:b0.w.tt≠b1.w.tt:=fun v=>cb.1 (v▸mM (by simp));have ⟨b',z,ey⟩:∃ b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],fun h1=>ex (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨x,hx,hh⟩:=(hE.2 hb_ne).2 b' z;rw[ha,BW] at hx;rw[hx] at hh;exact ⟨b',m b' (by simp[z]),a0,m a0 (by simp[ha]), fun v=>q.2.2 _ (by simp[ha]) _ (mM z) v.symm,ey,Ne.symm e4,hh⟩
     | cons a1 as' =>
      cases hb:cm1.b with
      | nil => exact absurd hb hb_ne
      | cons b0 bs =>
       cases bs with
       | nil => refine ⟨b0.w.tt,0,by simp[g3,ha,hb],fun h0=>absurd h0 (cx b0 (by simp[hb])),fun u hu=>?_⟩;have ef:u≠b0.w.tt:=r3 hu;have cc:=q.1;rw[ha,BM,BU] at cc;have f0:a0.w.tt≠a1.w.tt:=fun v=>cc.1 (v▸mM (by simp));have ⟨a',a2,f1⟩:∃ a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],fun h1=>f0 (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨y,hy,hh⟩:=(hE.2 hb_ne).1 a' a2;rw[hb,BW] at hy;rw[hy] at hh;exact ⟨a',m a' (by simp[a2]),b0,m b0 (by simp[hb]), q.2.2 _ (mM a2) _ (by simp[hb]),f1,Ne.symm ef,hh⟩
       | cons b1 bs' => have bh:∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=(by intro u;by_cases e4:u∈cm1.a.map (fun e=>e.w.tt);{have ef:u∉cm1.b.map (fun e=>e.w.tt):=fun j1=>q.2.2 u e4 u j1 rfl;have cc:=q.1;rw[ha,BM,BU] at cc;have f0:a0.w.tt≠a1.w.tt:=fun v=>cc.1 (v▸mM (by simp));have ⟨a',a2,f1⟩:∃ a'∈cm1.a,a'.w.tt≠u:=(by by_cases h0:a0.w.tt=u;{exact ⟨a1,by simp[ha],fun h1=>f0 (h0.trans h1.symm)⟩};{exact ⟨a0,by simp[ha],h0⟩});obtain ⟨b',z,hh⟩:=(hE.2 hb_ne).1 a' a2;exact ⟨a',m a' (by simp[a2]),b',m b' (by simp[z]), q.2.2 _ (mM a2) _ (mM z), f1,fun v=>ef (v▸mM z),hh⟩};{have cb:=q.2.1;rw[hb,BM,BU] at cb;have ex:b0.w.tt≠b1.w.tt:=fun v=>cb.1 (v▸mM (by simp));have ⟨b',z,ey⟩:∃ b'∈cm1.b,b'.w.tt≠u:=(by by_cases h0:b0.w.tt=u;{exact ⟨b1,by simp[hb],fun h1=>ex (h0.trans h1.symm)⟩};{exact ⟨b0,by simp[hb],h0⟩});obtain ⟨a',a2,hh⟩:=(hE.2 hb_ne).2 b' z;exact ⟨b',m b' (by simp[z]),a',m a' (by simp[a2]), fun v=>q.2.2 _ (mM a2) _ (mM z) v.symm, ey,fun v=>e4 (v▸mM a2),hh⟩});exact ⟨0,0,by simp[g3,ha,hb],fun _=>bh,fun u _=>bh u⟩
  | cons cm2 rest' =>
   have bh:∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=by
     intro u;have c3:(((cm1.a++cm1.b)++(cm2.a++cm2.b)).map (fun e=>e.w.tt)).Nodup:=(by have d1:((cm1.a++cm1.b)++(cm2.a++cm2.b)).Sublist (a8 pr.2):=(by simp only[a8,ca,CV];simpa only[BS] using List.sublist_append_left ((cm1.a++cm1.b)++(cm2.a++cm2.b)) (rest'.flatMap (fun c=>c.a++c.b)));exact e1.sublist (d1.map _));rw[CF,BT] at c3
     have es:∀ (cm:H9),cm∈pr.2->((cm.a++cm.b).map (fun e=>e.w.tt)).Nodup->u∉(cm.a++cm.b).map (fun e=>e.w.tt) ->
       ∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=by
      intro cm ch g0 hu;have gk:=d2 cm ch;have j2:=c1 cm ch;rw[CF,BT] at g0
      cases hb:cm.b with
      | nil => exact absurd hb gk
      | cons b0 bs => obtain ⟨a0,ht,hh⟩:=(j2.2 gk).2 b0 (by simp[hb]);have e2:a0∈cm.a++cm.b:=mL _ ht;have hb_mem:b0∈cm.a++cm.b:=mR _ (by simp[hb]);exact ⟨b0,j b0 (mem_flatMap.2 ⟨cm,ch,hb_mem⟩), a0,j a0 (mem_flatMap.2 ⟨cm,ch,e2⟩), fun v=>g0.2.2 _ (mM ht) _ (by simp[hb]) v.symm, fun v=>hu (v▸mM hb_mem), fun v=>hu (v▸mM e2),hh⟩
     by_cases hg:u∈(cm1.a++cm1.b).map (fun e=>e.w.tt);{exact es cm2 (by simp[ca]) c3.2.1 (fun hw=>c3.2.2 u hg u hw rfl)};{exact es cm1 (by simp[ca]) c3.1 hg}
   exact ⟨0,0,by simp[g3],fun _=>bh,fun u _=>bh u⟩
lemma d4.zero (tm fm c:ℕ) (Pi:ℕ->ℕ->ℕ->Prop):d4 tm fm c Pi 0 0 0:=⟨(p4 _).symm,two_pow_pos GC,by simp,by simp⟩
lemma D8 {m v e n:ℕ} {x:J XS} {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {F:ℕ->ℕ->ℕ->ℕ->J ℕ->O} (hF:∀ y v1 v2 r q,F y v1 v2 r q=true->∃ c' w',ret c' w'=true)
   (h:B1 m v e n x cur ws ret F=true):∃ c' w',ret c' w'=true:=by
 unfold B1 at h;cases h0:beq n e<;>simp only[h0] at h
 · cases h1:beq (add n 1) e<;>simp only[h1] at h
   · exact hF 0 1 1 cur ws h
   · rcases U3 _ (ret cur ws) x [] h with z|⟨v1,v2,a0⟩;{exact ⟨cur,ws,z⟩};{exact hF _ v1 v2 cur ws a0}
 · cases hr:an x []<;>simp only[hr] at h;{exact hF 0 1 1 cur ws h};{exact ⟨cur,ws,h⟩}
lemma C1 {tm fm e n j a0:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a1:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (m:KS tm fm S j f a1 c Pi) (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) (hj:j+n≤e) {xs:J XS} (a2:(xs.map (fun a=>a.w.tt)).Nodup) (z:∀ a∈xs,b9 tm fm S a1 a) (ax:∀ x∈S,∃ a∈xs,a.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} {F:ℕ->ℕ->ℕ->ℕ->J ℕ->O} (hF:∀ y v1 v2 c1 w1, (y=0\/(y=1/\n+1=e/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) -> (∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) -> F y v1 v2 c1 w1=true->False) :
   let v:=fM tm fm
   B1 v a0 e n xs cur ws ret F=true->False:=by
 intro v h;unfold B1 at h;cases h0:beq n e
 · simp only[h0] at h;cases h1:beq (add n 1) e
   · simp only[h1] at h;exact hF 0 1 1 cur ws (lI rfl) (fun u hu=>by simp[g1] at hu) h
   · simp only[h1] at h;have c2:n+1=e:=qE h1;have c4:j≤1:=(by omega);have t:KS tm fm S 1 f a1 c Pi:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) c4⟩
     obtain ⟨v1,v2,ca,c0,bh⟩:=R3 t a2 (fun a ha=>(z a ha).1) (fun v1 v2=>F (@rec (fun _=>ℕ) 0 1 (beq v1 0)) v1 v2 cur ws) (ret cur ws)
     rw[ca] at h;refine hF (@rec (fun _=>ℕ) 0 1 (beq v1 0)) v1 v2 cur ws ?_ bh h;cases bs:beq v1 0;{exact lI rfl};{exact lR ⟨rfl,c2,c0 (qE bs)⟩}
 · simp only[h0] at h;have cb:n=e:=qE h0;have c5:j=0:=(by omega);subst c5;rw[am m a2 (fun a ha=>(z a ha).1) [] (by simp) (by simp)] at h;exact hF 0 1 1 cur ws (lI rfl) (fun u hu=>by simp[g1] at hu) h
def er (n x:ℕ):Prop:=∀ i,x.testBit i=true->i %4=0/\i/4<n
lemma gr {n x:ℕ} (h:er n x):x=pk n (fun j=>(x.testBit (4*j)).toNat):=by
 apply tE;intro i;rw[m6 (fun j _=>by cases x.testBit (4*j)<;>simp)]
 cases c:x.testBit i with
 | true => obtain ⟨e,m⟩:=h i c;rw[iL m,show 4*(i/4)=i by omega,c];simp[e]
 | false =>
  split_ifs with m
  · cases e:i %4 with
    | zero => rw[show 4*(i/4)=i by omega,c];rfl
    | succ k => cases x.testBit (4*(i/4))<;>simp only[Bool.toNat_false,Bool.toNat_true,AD];· symm;rw[Bool.eq_false_iff];intro h1;rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at h1;omega
  {rfl}
lemma ct (n:ℕ):pk n (fun _=>0)=0:=by
 induction n with|zero=>rfl|succ n ih=>simp[pk,ih]
def fl (w:WS) (j:ℕ):ℕ:=(w.c.testBit (4*j)).toNat
lemma bm (w:WS) (j:ℕ):fl w j≤1:=by unfold fl;cases w.c.testBit (4*j)<;>simp
def cnt (v:J WS) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma r6 (w:WS) (v:J WS) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma Q1 {v c:J WS} (h:v.Perm c) (j:ℕ):cnt v j=cnt c j:=(h.map _).sum_eq
lemma ez {v:J WS} {a c:WS} (t:a∈v) (r:c∈v) (m:a.tt≠c.tt) (j:ℕ) :
  fl a j+fl c j≤cnt v j:=by
 classical
 have h:c≠a:=fun e=>m (by rw[e]);have q:c∈v.erase a:=(List.mem_erase_of_ne h).2 r;have e:=((List.perm_cons_erase t).trans ((List.perm_cons_erase q).cons a)).map (fun w=>fl w j) |>.sum_eq;change cnt v j=fl a j+(fl c j+_) at e;omega
lemma n6 {m u n:ℕ} (q:m<2^NCELLS) :
   beq (land (a4 (a3 m) u) (a4 (a3 m) n)) 0=true ↔ u&&&(m&&&n)=0:=by
 rw[nl,AT,b4];constructor
 · intro h;apply tE;intro i;rw[AA,AA,AD];by_cases c:m.testBit i=true;{have t:i∈a5 m:=(b7 m i).2 ⟨g2 q c,c⟩;obtain ⟨r,e,rfl⟩:=mem_iff_getElem.1 t;have hb:=congrArg (fun x=>x.testBit r) h;rw[AA,AD,d3,d3,dif_pos e,dif_pos e] at hb;cases v:u.testBit ((a5 m)[r])<;>cases w:n.testBit ((a5 m)[r])<;>simp_all}
   {cases j:m.testBit i<;>simp_all}
 {intro h;apply tE;intro r;rw[AA,AD,d3,d3];split_ifs with e;{have c:=((b7 m _).1 (gM e)).2;have hb:=congrArg (fun x=>x.testBit ((a5 m)[r])) h;rw[AA,AA,AD,c,AN] at hb;exact hb};{simp}}
lemma t5 {fm u n:ℕ} (c:fm<2^NCELLS) : beq (land (a4 (a3 fm) (fm^^^(u&&&fm))) (a4 (a3 fm) n)) 0=true ↔
  u&&&(fm&&&n)=fm&&&n:=by
 rw[n6 c];constructor;{intro h;apply tE;intro i;have hb:=congrArg (fun x=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
 {intro h;apply tE;intro i;have hb:=congrArg (fun x=>x.testBit i) h;simp only[AA,AC,AD] at hb ⊢;revert hb;cases fm.testBit i<;>cases n.testBit i<;>cases u.testBit i<;>decide}
lemma X3 (c e:J ℕ) (tc f:ℕ) (P:J ℕ) : ∀ s,n5 tc f (a7 c e P (16^s)) =
   16^s*pk P.length (fun j=>x2 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 induction P with
 | nil => intro s;simp[n5,a7,pk]
 | cons p ps ih =>
  intro s;have h:shiftLeft (16^s) 4=16^(s+1):=(by rw[gq,CN,BE];rfl)
  change @rec (fun _=>ℕ)
   (@rec (fun _=>ℕ) (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (add (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s)) (beq (land f (a4 e p)) 0))
   (add (n5 tc f (a7 c e ps (shiftLeft (16^s) 4))) (16^s))
   (beq (land tc (a4 c p)) 0)=_
  rw[h,ih (s+1)];simp only[CC,pk,List.getD_cons_zero,List.getD_cons_succ,BE];cases beq (land tc (a4 c p)) 0<;>cases beq (land f (a4 e p)) 0<;>simp[x2]<;>ring
lemma H4 (c e:J ℕ) (tc f:ℕ) (P:J ℕ) : n5 tc f (a7 c e P 1) =
  pk P.length (fun j=>x2 (beq (land tc (a4 c (P.getD j 0))) 0||beq (land f (a4 e (P.getD j 0))) 0)):=by
 simpa using X3 c e tc f P 0
def d6 (h:O) (j uf r q m:ℕ) (P:J J0):ℕ->ℕ->ℕ×ℕ:=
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
lemma K8 (c uf m j h:ℕ) (P:J J0) (k:ℕ->ℕ->O) : ∀ gc fm,A8 c uf m j h P k gc fm =
   let q:=d6 false c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil => intro gc fm;rfl
 | cons e t ih =>
  intro gc fm;cases e with|mk ptm pfm w =>
  dsimp only[A8,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases v:beq (land m pfm) 0 <;>
  cases r:beq (land j pfm) 0 <;>
  simp only[h1,h2,h3,v,r,CT,CS]<;>exact ih _ _
lemma M5 (c uf m j h:ℕ) (P:J J0) (k:ℕ->ℕ->O) : ∀ gc fm,D5 c uf m j h P k gc fm =
   let q:=d6 true c uf m j h P gc fm;k q.1 q.2:=by
 induction P with
 | nil => intro gc fm;rfl
 | cons e t ih =>
  intro gc fm;cases e with|mk ptm pfm w =>
  dsimp only[D5,d6]
  cases h1:beq (land c ptm) 0 <;>
  cases h2:beq (land uf pfm) 0 <;>
  cases h3:beq (land h w) 0 <;>
  cases v:beq (land m ptm) 0 <;>
  cases r:beq (land j ptm) 0 <;>
  simp only[h1,h2,h3,v,r,CT,CS]<;>exact ih _ _
lemma U0 (c e:J ℕ) (h:O) (m uf t r q:ℕ) (P:J ℕ) : ∀ s gc fm,
   let z:=d6 h m uf t r q (a7 c e P (16^s)) gc fm
   z.1=gc+16^s*pk P.length (fun j=>x2 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
   z.2=fm+16^s*pk P.length (fun j =>
    let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (fun _=>ℕ) pfm ptm h
    x2 (beq (land m ptm) 0||beq (land uf pfm) 0||!beq (land q (16^(s+j))) 0||beq (land t dm) 0||beq (land r dm) 0)):=by
 induction P with
 | nil => intro s gc fm;simp[d6,a7,pk]
 | cons p ps ih =>
  intro s gc fm;have x:shiftLeft (16^s) 4=16^(s+1):=(by rw[gq,CN,BE];rfl);set ptm:=a4 c p;set pfm:=a4 e p;set dm:=@rec (fun _=>ℕ) pfm ptm h;have h1:=ih (s+1) (gc+16^s) (fm+16^s);have h2:=ih (s+1) gc (fm+16^s);have h3:=ih (s+1) gc fm;dsimp only at h1 h2 h3
  have v : pk ps.length (fun j=>x2 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+1+j))) 0||beq (land t (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)) = pk ps.length (fun j=>x2 (beq (land m (a4 c (ps.getD j 0))) 0||beq (land uf (a4 e (ps.getD j 0))) 0||!beq (land q (16^(s+(j+1)))) 0||beq (land t (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0||beq (land r (@rec (fun _=>ℕ) (a4 e (ps.getD j 0)) (a4 c (ps.getD j 0)) h)) 0)):=A2 fun j _=>by rw[show s+1+j=s+(j+1) by omega]
  have w:d6 h m uf t r q (a7 c e (p :: ps) (16^s)) gc fm = @rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (@rec (fun _=>ℕ×ℕ) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc fm) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land r dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (beq (land t dm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) gc (fm+16^s)) (Bool.not (beq (land q (16^s)) 0))) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s)) (beq (land uf pfm) 0)) (d6 h m uf t r q (a7 c e ps (16^(s+1))) (gc+16^s) (fm+16^s))
     (beq (land m ptm) 0):=by
   change @rec (fun _=>ℕ×ℕ) _ _ _=_;rw[x];rfl
  dsimp only;rw[w]
  cases c1:beq (land m ptm) 0<;>cases c2:beq (land uf pfm) 0 <;>
  cases c3:beq (land q (16^s)) 0<;>cases c4:beq (land t dm) 0 <;>
  cases c5:beq (land r dm) 0 <;>
   simp only[c1,c2,c3,c4,c5,ptm,pfm,dm,CS,CT,Bool.true_or,AK,x2,CC,pk,List.getD_cons_zero,List.getD_cons_succ,BA,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,v] <;>
   simp only[BE]<;>constructor<;>ring
lemma s5 (c e:J ℕ) (h:O) (m uf r q acc:ℕ) (P:J ℕ) :
  let t:=d6 h m uf r q acc (a7 c e P 1) 0 0
  t.1=pk P.length (fun j=>x2 (beq (land m (a4 c (P.getD j 0))) 0||beq (land uf (a4 e (P.getD j 0))) 0)) /\
  t.2=pk P.length (fun j =>
   let p:=P.getD j 0;let ptm:=a4 c p;let pfm:=a4 e p;let dm:=@rec (fun _=>ℕ) pfm ptm h
   x2 (beq (land m ptm) 0||beq (land uf pfm) 0||acc.testBit (4*j)||beq (land r dm) 0||beq (land q dm) 0)):=by
 obtain ⟨h1,h2⟩:=U0 c e h m uf r q acc P 0 0 0;refine ⟨by simpa using h1,?_⟩;simp only[pow_zero,BB,BD] at h2;rw[h2];refine A2 fun j _=>?_;have v:16^j=1<<<(4*j):=(by rw[CN,BD,show (16:ℕ)=2^4 by rfl,← Nat.pow_mul]);rw[v,y0,Bool.not_not]
lemma cu {n:ℕ} {f:ℕ->ℕ} (h:∀ j<n,f j≤1):er n (pk n f):=fun i c=>by
 rw[m6 (fun j q=>by have:=h j q;omega)] at c;split_ifs at c with m;have e:=h (i/4) m
 generalize f (i/4)=d at e c
 interval_cases d
 {simp at c};{rw[Nat.testBit_one_eq_true_iff_self_eq_zero] at c;exact ⟨c,m⟩}
lemma y8 {n:ℕ} {f:ℕ->O} {j:ℕ} (c:j<n) :
  (pk n (fun i=>x2 (f i))).testBit (4*j)=f j:=by
 rw[m6 (fun i _=>by cases f i<;>simp[x2])]
 rw[show 4*j/4=j by omega,show 4*j %4=0 by omega,iL c];cases f j<;>rfl
structure ga (tm fm : ℕ) (P : J ℕ) (w : WS) : Prop where
 ws:n3 tm fm w
 pc:er P.length w.c
 cd:∀ j<P.length,w.c.testBit (4*j)=true->m7 tm fm (P.getD j 0) w.tt
lemma bk {tm fm:ℕ} {P:J ℕ} {w:WS} (h:ga tm fm P w):w.c=pk P.length (fl w):=gr h.pc
def Cl (P:J ℕ) (tm k:ℕ) (b:ℕ->ℕ) (S:I ℕ):Prop:=∀ j<P.length,∀ q,q+b j<k->¬ x9 Z0 (P.getD j 0) (tm&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure F3 (mz tm fm : ℕ) (P : J ℕ) (k z : ℕ) (v : J WS) (S : I ℕ) : Prop where
 rep:dn v S
 sub:∀ w∈v,w.tt&&&mz=w.tt
 wok:∀ w∈v,ga tm fm P w
 bud:∃ b:ℕ->ℕ,(∀ j<P.length,b j≤7)/\Cl P tm k b S/\z=pk P.length (fun j=>8+b j-cnt v j)
structure gh (T mz tm fm g : ℕ) (P : J ℕ) : Prop where
 hmz:mz<2^NCELLS
 htm:tm=T&&&mz
 hfm:fm=mz^^^tm
 fz:tm≠0
 hT1:tm≠mz
 fx:(a5 tm).length≤24
 fy:(a5 fm).length≤GC
 hP:∀ j<P.length,P.getD j 0&&&mz=P.getD j 0/\tm&&&P.getD j 0≠0/\tm&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>8)
lemma gh.htm_lt {mz tm fm g:ℕ} {P:J ℕ} (X:gh T mz tm fm g P):tm<2^NCELLS:=lLT (by rw[X.htm];exact Nat.and_le_right) X.hmz
lemma gh.hfm_lt {mz tm fm g:ℕ} {P:J ℕ} (X:gh T mz tm fm g P):fm<2^NCELLS:=by have c:=X.htm_lt;rw[X.hfm];exact Nat.xor_lt_two_pow X.hmz c
lemma c8 {mz tm:ℕ} (c:tm=T&&&mz) {f:ℕ} (e:(mz^^^tm).testBit f=true):tm.testBit f=false:=by rw[c,AC,AA] at e;rw[c,AA];revert e;cases T.testBit f<;>cases mz.testBit f<;>decide
lemma cj {mz tm fm g k z:ℕ} {P:J ℕ} {v:J WS} {S:I ℕ} {b:ℕ->ℕ} (X:gh T mz tm fm g P) (r:dn v S) (hw:∀ w∈v,ga tm fm P w)
  (hc:Cl P tm k b S) (hm:H7 R mz tm z S) (hk:z≤k):∀ j<P.length,cnt v j≤b j:=by
 intro j t;obtain ⟨p1,p2,p3⟩:=X.hP j t
 have m:cnt v j≤(S.filter (m7 tm fm (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (4*j))).length:=by
   clear r hw
   induction v with
   | nil => rfl
   | cons w v ih => rw[r6,ih,CE,fl];cases w.c.testBit (4*j)<;>simp;omega
  rw[e,← List.length_map WS.tt,← List.toFinset_card_of_nodup (r.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[CW,BL,CD] at hx;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact ⟨r.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cd j t h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const_dom X.htm X.hfm p1 p2 p3;have a0:¬ q+b j<k:=fun h=>hc j t q h hs;omega
lemma X0 {mz tm fm g k m z:ℕ} {P:J ℕ} {v:J WS} {S:I ℕ} (X:gh T mz tm fm g P) (c:F3 mz tm fm P k z v S) (r:H7 R mz tm m S) (t:m≤k) :
  beq (land z g) g=true:=by
 obtain ⟨b,hb,w,q⟩:=c.bud;have e:=cj X c.rep c.wok w r t;change (z&&&g==g)=true;rw[beq_iff_eq,q,X.hg,J8 (fun j h=>by have:=hb j h;omega)];intro j h;have:=e j h;omega
lemma W2 {tm fm:ℕ} (d:O) {a c:WS} (h:n3 tm fm a) (e:n3 tm fm c) (gc:ℕ) :
   let j:=rec (land a.tc c.tc) (lor a.tc c.tc) d;let uf:=rec (lor a.f c.f) (land a.f c.f) d;let ut:=rec (land a.t c.t) (lor a.t c.t) d
   n3 tm fm ⟨op d a.tt c.tt,j,uf,ut,mul ut uf,gc,0⟩:=by
 cases d
 · have hf:fm^^^((a.tt&&&c.tt)&&&fm)=(fm^^^(a.tt&&&fm))|||(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc&&&c.tc=a4 (a3 tm) (a.tt&&&c.tt);rw[h.htc,e.htc,b4,← F2]};{change a.f|||c.f=a4 (a3 fm) (fm^^^((a.tt&&&c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,← H5]};{change a.t&&&c.t=a6 (a.tc&&&c.tc) (a3 tm);rw[h.ht,e.ht,← X2]}
 · have hf:fm^^^((a.tt|||c.tt)&&&fm)=(fm^^^(a.tt&&&fm))&&&(fm^^^(c.tt&&&fm)):=by
    apply tE;intro i;simp only[AC,AA,AB];cases fm.testBit i<;>cases a.tt.testBit i<;>cases c.tt.testBit i<;>rfl
   refine ⟨?_,?_,?_,rfl⟩;{change a.tc|||c.tc=a4 (a3 tm) (a.tt|||c.tt);rw[h.htc,e.htc,b4,← H5]};{change a.f&&&c.f=a4 (a3 fm) (fm^^^((a.tt|||c.tt)&&&fm));rw[h.hf,e.hf,hf,b4,← F2]};{change a.t|||c.t=a6 (a.tc|||c.tc) (a3 tm);rw[h.ht,e.ht,← t4]}
lemma U7 (x:ℕ) (v:J WS):∀ h,Q7 x v h=h (v.filter (fun w=>!beq w.tt x)):=by
 induction v with
 | nil => intro h;rfl
 | cons w v ih => intro h;change @rec (fun _=>O) (Q7 x v (fun r=>h (w :: r))) (Q7 x v h) (beq w.tt x)=_;rw[ih,ih,CE];cases beq w.tt x<;>rfl
lemma Z4 (x y:ℕ) (v:J WS):∀ h,dp x y v h=h (v.filter (fun w=>!(beq w.tt x||beq w.tt y))):=by
 induction v with
 | nil => intro h;rfl
 | cons w v ih => intro h;change @rec (fun _=>O) (@rec (fun _=>O) (dp x y v (fun r=>h (w :: r))) (dp x y v h) (beq w.tt y)) (dp x y v h) (beq w.tt x)=_;rw[ih,ih,CE];cases beq w.tt x<;>cases beq w.tt y<;>rfl
lemma df (o:WS) (v:J WS) (onDup:O) (h:J WS->O) :
  dr o v onDup h=true->onDup=true\/∃ r,h r=true:=by
 induction v generalizing h with
 | nil => intro c;exact lR ⟨[o],c⟩
 | cons w t ih =>
  intro c
  change @rec (fun _=>O) (dr o t onDup (fun r=>h (w :: r)))
    (@rec (fun _=>O) (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=true at c
  cases h1:ble w.tt o.tt<;>simp only[h1] at c
  {rcases ih (fun r=>h (w :: r)) c with hd|⟨r,e⟩;{exact lI hd};{exact lR ⟨w :: r,e⟩}}
  · cases h2:beq o.tt w.tt<;>simp only[h2] at c
    {exact lR ⟨o :: w :: t,c⟩};{exact lI c}
lemma de (o:WS) (v:J WS) (e:∀ w∈v,w.tt≠o.tt) :
  ∃ r:J WS,r.Perm (o :: v)/\∀ onDup h,dr o v onDup h=h r:=by
 induction v with
 | nil => exact ⟨[o],Perm.refl _,fun _ _ => rfl⟩
 | cons w t ih =>
  obtain ⟨r,m,j⟩:=ih fun w' c=>e w' (by simp[c])
  cases hb:ble w.tt o.tt with
  | true => refine ⟨o :: w :: t,Perm.refl _,fun onDup h=>?_⟩;change @rec (fun _=>O) _ (@rec (fun _=>O) (h (o :: w :: t)) onDup (beq o.tt w.tt)) (ble w.tt o.tt)=_;rw[hb,y3 (Ne.symm (e w (by simp)))]
  | false => refine ⟨w :: r,(Perm.cons w m).trans (Perm.swap _ _ _),fun onDup h=>?_⟩;change @rec (fun _=>O) (dr o t onDup (fun r=>h (w :: r))) _ (ble w.tt o.tt)=_;rw[hb];exact j onDup (fun r=>h (w :: r))
lemma D4 {v:J WS} (c:(v.map WS.tt).Nodup) {a:WS} (ha:a∈v) :
  (a :: v.filter (fun w=>!beq w.tt a.tt)).Perm v:=by
 induction v with
 | nil => simp at ha
 | cons w v j =>
  simp only[BM,BU,BL,not_exists,not_and] at c;rcases mC1 ha with rfl|ha
  · have:v.filter (fun w=>!beq w.tt a.tt)=v:=by
     rw[List.filter_eq_self];intro w' h;rw[y3 (c.1 w' h)];rfl
    rw[CE,this];simp
  {rw[CE,y3 (fun e=>c.1 a ha e.symm)];simp only[CT,↓reduceIte];exact (Perm.swap _ _ _).trans ((j c.2 ha).cons w)}
lemma cg {v:J WS} {x y:ℕ}:v.filter (fun w=>!(beq w.tt x||beq w.tt y)) =
  (v.filter (fun w=>!beq w.tt x)).filter (fun w=>!beq w.tt y):=by
 rw[List.filter_filter];congr 1;funext w;cases beq w.tt x<;>cases beq w.tt y<;>rfl
inductive A9 (o a c : WS) (v : J WS) : O->O->J WS->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->A9 o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->A9 o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->A9 o a c v false true r
 | tt {r}:r.Perm (o :: v)->A9 o a c v true true r
lemma A9.cnt {o a c:WS} {v r:J WS} {ka kc:O} (h:A9 o a c v ka kc r) (j:ℕ) :
  cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h => have:=Q1 h j;simp only[r6] at this;simp;omega
 | tf h => have:=Q1 h j;simp only[r6] at this;simp;omega
 | ft h => have:=Q1 h j;simp only[r6] at this;simp;omega
 | tt h => have:=Q1 h j;simp only[r6] at this;simp;omega
lemma A9.mem {o a c:WS} {v r:J WS} {ka kc:O} (h:A9 o a c v ka kc r) {w:WS} (e:w∈r):w=o\/w∈v:=by
 have:w∈o :: v:=(by cases h with|ff h=>exact h.subset (by simp[e])|tf h=>exact h.subset (by simp[e])|ft h=>exact h.subset (by simp[e])|tt h=>exact h.subset (by simp[e]))
 simpa using this
lemma A9.len {o a c:WS} {v r:J WS} {ka kc:O} (h:A9 o a c v ka kc r) :
  r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h => have:=h.length_eq;simp at this ⊢;omega
 | tf h => have:=h.length_eq;simp at this ⊢;omega
 | ft h => have:=h.length_eq;simp at this ⊢;omega
 | tt h => have:=h.length_eq;simp at this ⊢;omega
lemma A9.rep {o a c:WS} {v r:J WS} {ka kc:O} (h:A9 o a c v ka kc r) {S S':I ℕ} (hr:dn v S) (ha:a∈v) (hc:c∈v) (_hac:a.tt≠c.tt) (ho:o.tt∉S)
  (hS:∀ x,x∈S' ↔ x=o.tt\/(x∈S/\(x=a.tt->ka=true)/\(x=c.tt->kc=true))):dn r S':=by
 have q:((o :: v).map WS.tt).Nodup:=(by simp only[BM,BU];refine ⟨fun w=>ho ?_,hr.1⟩;rw[← hr.2];simpa using w)
 have t:∀ x,x∈v.map WS.tt ↔ x∈S:=fun x=>by rw[← hr.2];simp
 have w:∀ x,x∈(o :: v).map WS.tt ↔ x=o.tt\/x∈S:=fun x=>by simp only[BM,BK,t]
 have a0:a.tt≠o.tt:=fun e=>ho (e▸(t a.tt).1 (mM ha));have z:c.tt≠o.tt:=fun e=>ho (e▸(t c.tt).1 (mM hc))
 cases h with
 | ff h => have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU,BK,not_or] at m;refine ⟨m.2.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n1:x≠a.tt:=fun e=>m.1.2 (e▸h1);have n2:x≠c.tt:=fun e=>m.2.1 (e▸h1);rcases j.1 (lR (lR h1)) with e|e;{exact lI e};{exact lR ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩}};{rintro (e|⟨e,f1,f2⟩);{rcases j.2 (lI e) with e'|e'|e';{exact absurd (e'.symm.trans e) a0};{exact absurd (e'.symm.trans e) z};{exact e'}};{rcases j.2 (lR e) with e'|e'|e';{exact absurd (f1 e') (by simp)};{exact absurd (f2 e') (by simp)};{exact e'}}}
 | tf h =>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n2:x≠c.tt:=fun e=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,fun _=>rfl,fun e=>absurd e n2⟩}}
  · rintro (e|⟨e,_,f2⟩);{exact (j.2 (lI e)).resolve_left fun e'=>z (e'.symm.trans e)}
    · exact (j.2 (lR e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have m:=(h.map WS.tt).nodup_iff.2 q;simp only[BM,BU] at m;refine ⟨m.2,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;simp only[BM,BK] at j;rw[CW,hS];constructor;{intro h1;have n2:x≠a.tt:=fun e=>m.1 (e▸h1);rcases j.1 (lR h1) with e|e;{exact lI e};{exact lR ⟨e,fun e=>absurd e n2,fun _=>rfl⟩}}
  · rintro (e|⟨e,f1,_⟩);{exact (j.2 (lI e)).resolve_left fun e'=>a0 (e'.symm.trans e)}
    · exact (j.2 (lR e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h => refine ⟨(h.map WS.tt).nodup_iff.2 q,Finset.ext fun x=>?_⟩;have j:=(h.map WS.tt).mem_iff (a:=x);rw[w] at j;rw[CW,hS,j];simp
lemma Z3 {o a c:WS} {v r:J WS} (ho:∀ w∈v,w.tt≠o.tt) (e:r.Perm (o :: v)) (hv:(v.map WS.tt).Nodup) (ha:a∈v) (hc:c∈v) (t:a.tt≠c.tt) : A9 o a c v false false (r.filter (fun w=>!(beq w.tt a.tt||beq w.tt c.tt))) /\ A9 o a c v true false (r.filter (fun w=>!beq w.tt c.tt)) /\
  A9 o a c v false true (r.filter (fun w=>!beq w.tt a.tt))/\A9 o a c v true true r:=by
 have h:(r.map WS.tt).Nodup:=(e.map WS.tt).nodup_iff.2 (nodup_cons.2 ⟨fun z=>by rw[BL] at z;obtain ⟨w,hw,he⟩:=z;exact ho w hw he,hv⟩);have q:a∈r:=e.symm.subset (by simp[ha]);have m:c∈r:=e.symm.subset (by simp[hc]);have x:=D4 h q;have p2:=D4 h m;have j:c∈r.filter (fun w=>!beq w.tt a.tt):=mem_filter.2 ⟨m,by rw[y3 t.symm];rfl⟩;have p12:=D4 (h.sublist (filter_sublist.map _)) j;exact ⟨.ff (by rw[cg];exact ((p12.cons a).trans x).trans e),.tf (p2.trans e),.ft (x.trans e),.tt e⟩
lemma Q2 {mz tm fm tt:ℕ} (z:mz<2^NCELLS) (a2:tm=T&&&mz) (b0:fm=mz^^^tm) {v:J WS} (j:∀ w∈v,n3 tm fm w) (q:∀ w∈v,¬ V0 tm fm w.tt tt) :
  r7 (a4 (a3 tm) tt) (a4 (a3 fm) (fm^^^(tt&&&fm))) v=false:=by
 have c:tm<2^NCELLS:=lLT (by rw[a2];exact Nat.and_le_right) z;have e:fm<2^NCELLS:=(by rw[b0];exact Nat.xor_lt_two_pow z c)
 induction v with
 | nil => rfl
 | cons w h ih =>
  change @rec (fun _=>O) (r7 _ _ h)
   (@rec (fun _=>O) (r7 _ _ h) true (beq (land _ w.f) _))
   (beq (land _ w.tc) _)=false
  cases h1:beq (land (a4 (a3 tm) tt) w.tc) (a4 (a3 tm) tt);{exact ih (fun u m=>j u (by simp[m])) (fun u m=>q u (by simp[m]))};{cases h2:beq (land (a4 (a3 fm) (fm^^^(tt&&&fm))) w.f) (a4 (a3 fm) (fm^^^(tt&&&fm)));{exact ih (fun u m=>j u (by simp[m])) (fun u m=>q u (by simp[m]))};{exfalso;have e1:=qE h1;have e2:=qE h2;have hw:=j w (by simp);refine q w (by simp) ⟨fun t ht a1=>?_,fun f hf ax=>?_⟩;{have hi:t∈a5 tm:=(b7 tm t).2 ⟨g2 c ht,ht⟩;obtain ⟨r,hr,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (fun x=>x.testBit r) e1;rw[nl,AA,hw.fs,b4,d3,dif_pos hr,dif_pos hr,a1] at hb;simpa using hb};{have hi:f∈a5 fm:=(b7 fm f).2 ⟨g2 e hf,hf⟩;obtain ⟨ci,a0,rfl⟩:=mem_iff_getElem.1 hi;have hb:=congrArg (fun x=>x.testBit ci) e2;rw[nl,AA,hw.fu,b4,d3,dif_pos a0,dif_pos a0, AC,AA,hf,ax,AP,Bool.xor_false,AN] at hb;cases b1:w.tt.testBit ((a5 fm)[ci])<;>simp_all}}}
lemma Q0 {mz tm fm k':ℕ} (t:tm=T&&&mz) (v:fm=mz^^^tm) {S S':I ℕ} {ax:XS} {c:WS} (hc:n3 tm fm c) (a0:Q3 tm fm S ax) (hb:Bi R false ax.w.tt c.tt S S') (hl:k6 R mz tm k' S') (hk:ax.w.tt∉S') :
  beq (land ax.x c.tc) ax.x=true:=by
 rw[nl,AT];apply tE;intro r;rw[AA];cases hx:ax.x.testBit r;{simp};{simp only[AN];obtain ⟨hr,ci,z,q⟩:=(a0.2.2.1 r).1 hx;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM z)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 t (by rwa[← v]));have j:=hb.sub.2.2 h;rw[CJ] at j;rcases j with rfl|hwS;{have h1:=m.1;change (ax.w.tt&&&c.tt).testBit ((a5 tm)[r])=true at h1;rw[AA,AE] at h1;rw[hc.fs,dif_pos hr];exact h1.2};{exact absurd m (q.2 w hwS (fun e=>hk (e▸h)))}}
lemma T3 {mz tm fm k':ℕ} (v:tm=T&&&mz) (x:fm=mz^^^tm) {S S':I ℕ} {ax:XS} {c:WS} (hc:n3 tm fm c) (z:Q3 tm fm S ax) (hb:Bi R true ax.w.tt c.tt S S') (hl:k6 R mz tm k' S') (hk:ax.w.tt∉S') :
  beq (land ax.y c.f) ax.y=true:=by
 rw[nl,AT];apply tE;intro ci;rw[AA];cases hy:ax.y.testBit ci;{simp};{simp only[AN];obtain ⟨q,r,hr,t⟩:=(z.2.2.2 ci).1 hy;have ht:=((b7 tm _).1 (gM hr)).2;have hf:=((b7 fm _).1 (gM q)).2;obtain ⟨w,h,m⟩:=hl.cov ht (c8 v (by rwa[← x]));have j:=hb.sub.2.2 h;rw[CJ] at j;rcases j with rfl|hwS;{have h2:=m.2;change (ax.w.tt|||c.tt).testBit ((a5 fm)[ci])=false at h2;rw[AB,CQ] at h2;rw[hc.fu,dif_pos q,h2.2];rfl};{exact absurd m (t.2 w hwS (fun e=>hk (e▸h)))}}
lemma bw {ls a b s:ℕ} (h:ls=0\/a=ls\/b=ls\/ls<s):cr ls a b s=true:=by
 unfold cr;simp only[bR];rcases h with rfl|rfl|rfl|hlt;{simp};{cases beq a 0<;>simp}
 {cases beq b 0<;>cases beq a b<;>simp}
 {have c:ble (Nat.succ ls) s=true:=bT (by omega);cases beq ls 0<;>cases beq a ls<;>cases beq b ls<;>simp[c]}
def e9 (a:ℕ) (h:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=fun _=>J XS->J XS->J XS×J XS) Prod.mk
  (fun e _ c p r=>@rec (fun _=>J XS×J XS) (c p (e :: r)) (c (e :: p) r) (beq e.w.tt a)) h
def e8 (a c:ℕ) (j:J XS):J XS->J XS->J XS×J XS:=
 List.rec (motive:=fun _=>J XS->J XS->J XS×J XS) Prod.mk
  (fun e _ h p r => @rec (fun _=>J XS×J XS) (@rec (fun _=>J XS×J XS) (h p (e :: r)) (h (e :: p) r) (beq e.w.tt c)) (h (e :: p) r) (beq e.w.tt a)) j
lemma j5 (a:ℕ) (c:J XS):∀ p r (k:J XS->J XS->O),
  u7 a c p r k=k (e9 a c p r).1 (e9 a c p r).2:=by
 induction c with
 | nil => intro p r k;rfl
 | cons e t h => intro p r k;dsimp only[u7,e9];cases beq e.w.tt a<;>exact h _ _ k
lemma v5 (a c:ℕ) (h:J XS):∀ p r (k:J XS->J XS->O),
  D9 a c h p r k=k (e8 a c h p r).1 (e8 a c h p r).2:=by
 induction h with
 | nil => intro p r k;rfl
 | cons e t j => intro p r k;dsimp only[D9,e8];cases beq e.w.tt a<;>[cases beq e.w.tt c<;>exact j _ _ k;exact j _ _ k]
lemma N1 (a:ℕ) (c:J XS):∀ p r, (∀ e∈p,e.w.tt=a)->(∀ e∈r,e.w.tt≠a) -> ((e9 a c p r).1++(e9 a c p r).2).Perm (c++p++r) /\
  (∀ e∈(e9 a c p r).1,e.w.tt=a)/\(∀ e∈(e9 a c p r).2,e.w.tt≠a):=by
 induction c with
 | nil => intro p r m j;exact ⟨Perm.refl _,m,j⟩
 | cons e t ih => intro p r m j;dsimp only[e9];cases h:beq e.w.tt a;{simp only[h];obtain ⟨h1,h2,h3⟩:=ih p (e :: r) m (fun u hu=>by rcases mC1 hu with rfl|hu;intro he;rw[he,AS] at h;exact bN h;exact j u hu);refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd};{simp only[h];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact qE h;exact m u hu) j;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma t6 (a:ℕ) (c:J XS) : ((e9 a c [] []).1++(e9 a c [] []).2).Perm c /\
  (∀ e∈(e9 a c [] []).1,e.w.tt=a)/\(∀ e∈(e9 a c [] []).2,e.w.tt≠a):=by
 simpa only[BR] using N1 a c [] [] (by simp) (by simp)
lemma N0 (a b:ℕ) (c:J XS):∀ p r, (∀ e∈p,e.w.tt=a\/e.w.tt=b)->(∀ e∈r,e.w.tt≠a/\e.w.tt≠b) -> ((e8 a b c p r).1++(e8 a b c p r).2).Perm (c++p++r) /\ (∀ e∈(e8 a b c p r).1,e.w.tt=a\/e.w.tt=b) /\
  (∀ e∈(e8 a b c p r).2,e.w.tt≠a/\e.w.tt≠b):=by
 induction c with
 | nil => intro p r q m;exact ⟨Perm.refl _,q,m⟩
 | cons e t ih =>
  intro p r q m;dsimp only[e8];cases j:beq e.w.tt a
  · cases hb:beq e.w.tt b
    · simp only[j,hb]
      obtain ⟨h1,h2,h3⟩:=ih p (e :: r) q (fun u hu=>by
       rcases mC1 hu with rfl|hu;{exact ⟨fun h=>by rw[h,AS] at j;exact bN j,fun h=>by rw[h,AS] at hb;exact bN hb⟩}
       · exact m u hu)
      refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact (Perm.append_left t pMd).trans pMd
    {simp only[j,hb];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact lR (qE hb);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
  {simp only[j];obtain ⟨h1,h2,h3⟩:=ih (e :: p) r (fun u hu=>by rcases mC1 hu with rfl|hu;exact lI (qE j);exact q u hu) m;refine ⟨h1.trans ?_,h2,h3⟩;simp only[CB,BS];exact pMd}
lemma G9 (a b:ℕ) (c:J XS) : ((e8 a b c [] []).1++(e8 a b c [] []).2).Perm c /\ (∀ e∈(e8 a b c [] []).1,e.w.tt=a\/e.w.tt=b) /\
  (∀ e∈(e8 a b c [] []).2,e.w.tt≠a/\e.w.tt≠b):=by
 simpa only[BR] using N0 a b c [] [] (by simp) (by simp)
lemma P4 (a c:ℕ) (xs:J XS) : ∀ m,((xs++m).map (fun e=>e.w.tt)).Nodup->(∀ e∈m,e.w.tt≠a/\e.w.tt≠c) -> m4 a c xs m=false ->
    ∃ x∈xs++m,∃ y∈xs++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\v9 x y=true:=by
 induction xs with
 | nil => intro m _ _ h;exact bN h
 | cons f t ih =>
  intro m v hm h;change @rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (m4 a c t (f :: m)) false (B3 f m)) (m4 a c t m) (beq f.x 0)) (m4 a c t m) (beq f.w.tt c)) (m4 a c t m) (beq f.w.tt a)=false at h;have ax:((t++m).map (fun e=>e.w.tt)).Nodup:=(by rw[CB,BM,BU] at v;exact v.2)
  have j:m4 a c t m=false ->
      ∃ x∈f :: t++m,∃ y∈f :: t++m,x.w.tt≠y.w.tt/\x.w.tt≠a/\x.w.tt≠c/\y.w.tt≠a/\y.w.tt≠c/\v9 x y=true:=fun ht=>by
    obtain ⟨x,hx,y,hy,r⟩:=ih m ax hm ht;exact ⟨x,mC _ hx,y,mC _ hy,r⟩
  cases q:beq f.w.tt a
  · cases z:beq f.w.tt c
    · have a1:f.w.tt≠a:=fun e=>by rw[e,AS] at q;exact bN q
      have a0:f.w.tt≠c:=fun e=>by rw[e,AS] at z;exact bN z
      cases b1:beq f.x 0
      · simp only[q,z,b1] at h;cases hh:B3 f m
        · simp only[hh] at h;have a2:(t++f :: m).Perm (f :: (t++m)):=pMd
          obtain ⟨x,hx,y,hy,r⟩:=ih (f :: m) ((a2.map _).nodup_iff.2 v)
           (fun u hu=>by rcases mC1 hu with rfl|hu;exact ⟨a1,a0⟩;exact hm u hu) h
          exact ⟨x,a2.subset hx,y,a2.subset hy,r⟩
        {obtain ⟨e,he,b0⟩:=p7 hh;rw[CB,BM,BU] at v;have b2:f.w.tt≠e.w.tt:=fun eq=>v.1 (eq▸mM (mR _ he));exact ⟨f,by simp,e,mC _ (mR _ he),b2,a1,a0,(hm e he).1,(hm e he).2,b0⟩}
      {simp only[q,z,b1] at h;exact j h}
    {simp only[q,z] at h;exact j h}
  {simp only[q] at h;exact j h}
lemma p8 {tm fm u:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {a0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:s7 tm fm S {u} false 1 f a0 c Pi) {q:J XS} (m:∀ e∈q,e.w.tt∈S/\Q3 tm fm S e)
  {a b:XS} (ha:a∈q) (hb:b∈q) (x:a.w.tt≠b.w.tt) (v:a.w.tt≠u) (r:b.w.tt≠u) (hh:v9 a b=true):False:=by
 have z:c a.w.tt=0:=(j.2.2 _ (m a ha).1 (by simp[v])).resolve_right (fun h=>bN h.1);have t:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[r])).resolve_right (fun h=>bN h.1);exact g8 j.1 (b9.of_XOk j.1 (m a ha).1 (m a ha).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 x hh (z.trans t.symm)
lemma P7 {tm fm t r:ℕ} {S:I ℕ} {f:ℕ->ℕ->ℕ} {b0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (j:s7 tm fm S ({t,r}:I ℕ) false 2 f b0 c Pi) {q:J XS} (m:∀ e∈q,e.w.tt∈S/\Q3 tm fm S e) {a b:XS} (ha:a∈q) (hb:b∈q) (a0:a.w.tt≠b.w.tt) (a2:a.w.tt≠t) (a1:a.w.tt≠r)
  (x:b.w.tt≠t) (v:b.w.tt≠r) (hh:v9 a b=true):False:=by
 have ax:c a.w.tt=0:=(j.2.2 _ (m a ha).1 (by simp[a2,a1])).resolve_right (fun h=>bN h.1);have z:c b.w.tt=0:=(j.2.2 _ (m b hb).1 (by simp[x,v])).resolve_right (fun h=>bN h.1);exact g8 j.1 (b9.of_XOk j.1 (m a ha).1 (m a ha).2).1 (b9.of_XOk j.1 (m b hb).1 (m b hb).2).1 a0 hh (ax.trans z.symm)
lemma w8 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀ c w,go c w=true->∃ c' w',ret c' w'=true)
   (h:w9 e j prom m cur ws ret go=true):∃ c' w',ret c' w'=true:=r cur ws h
lemma w6 {e j:ℕ} {prom m:J XS} {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (r:∀ c w,go c w=true->∃ c' w',ret c' w'=true)
   (h:w7 e j prom m cur ws ret go=true):∃ c' w',ret c' w'=true:=r cur ws h
lemma B5 {tm fm hi r:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {b0:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:s7 tm fm S P false hi f b0 c Pi) (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {prom j:J XS} (t:∀ e∈prom,n3 tm fm e.w) (v:∀ x∈P,∃ e∈prom,e.w.tt=x) (ax:(j.map (fun e=>e.w.tt)).Nodup) (m:∀ e∈j,e.w.tt∈S/\e.w.tt∉P/\Q3 tm fm S e) (a1:∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (h:w9 (fM tm fm) r prom j cur ws ret go=true) :
   ∃ c1 w1,go c1 w1=true:=⟨cur,ws,h⟩
lemma B4 {tm fm hi v:ℕ} {S P:I ℕ} {f:ℕ->ℕ->ℕ} {a2:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (q:s7 tm fm S P true hi f a2 c Pi) (fx:(a5 tm).length≤24) (fy:(a5 fm).length≤GC) {prom j:J XS} (r:∀ e∈prom,n3 tm fm e.w) (t:∀ x∈P,∃ e∈prom,e.w.tt=x) (a1:(j.map (fun e=>e.w.tt)).Nodup) (m:∀ e∈j,e.w.tt∈S/\e.w.tt∉P/\Q3 tm fm S e) (a0:∀ x∈S,x∉P->∃ e∈j,e.w.tt=x) {cur:ℕ} {ws:J ℕ} {ret go:ℕ->J ℕ->O} (h:w7 (fM tm fm) v prom j cur ws ret go=true) :
   ∃ c1 w1,go c1 w1=true:=⟨cur,ws,h⟩
lemma V6 (tt j uf:ℕ) (a c:WS) (e:O) (gc:ℕ) (v:J WS) (onDup:O) (h:J WS->O) :
  J7 tt j uf a c e gc v onDup h=true->onDup=true\/∃ r,h r=true:=by
 unfold J7;simp only[b8];exact df _ v onDup h
lemma Y3 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,e6 (f z v)) (t a0 g e n z x y a c':ℕ) (xs:J XS) (mk:O->(J WS->O)->O) (a1:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   e6 (fun cur ws k=>P6 f t a0 g e n z x y a c' xs mk k cur ws):=fun cur ws k h=>by
 unfold P6 at h;have j:∀ q m,mk (k q m) (fun v'=>f (Nat.sub (Nat.sub z x) y) v' q m k)=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases a1 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;exact hf _ r q m k hr);cases h1:ble (Nat.succ n) e<;>simp only[h1,b8] at h
 {exact ⟨cur,ws,h⟩}
 · cases h2:beq (land (Nat.sub (Nat.sub z x) y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq (Nat.succ n) e<;>simp only[h3] at h
     · cases h4:beq (add n 2) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[v5] at h;exact w6 j h}
     · cases h5:m4 a c' xs []<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[v5] at h;exact w8 j h}
lemma K6 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,e6 (f z v)) (t x g e n v1 v2 z y a c':ℕ) (oa:O) (xs:J XS) (mk:O->(J WS->O)->O) (a0:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   e6 (fun cur ws k=>L3 f t x g e n v1 v2 z y a c' oa xs mk k cur ws):=fun cur ws k h=>by
 unfold L3 at h;have j:∀ q m,mk (k q m) (fun r=>Q7 a r (fun v'=>f (Nat.sub z y) v' q m k))=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases a0 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[U7] at hr;exact hf _ _ q m k hr);cases oa;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z y) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[j5] at h;exact w6 j h}
     · cases h5:g1 v1 v2 c'<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[j5] at h;exact w8 j h}
lemma D2 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,e6 (f z v)) (t a0 g e n v1 v2 z x a c':ℕ) (oc:O) (xs:J XS) (mk:O->(J WS->O)->O) (a1:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
   e6 (fun cur ws k=>L4 f t a0 g e n v1 v2 z x a c' oc xs mk k cur ws):=fun cur ws k h=>by
 unfold L4 at h;have j:∀ q m,mk (k q m) (fun r=>Q7 c' r (fun v'=>f (Nat.sub z x) v' q m k))=true->∃ c' w',k c' w'=true:=fun q m hm=>(by rcases a1 _ _ hm with hk|⟨r,hr⟩;exact ⟨q,m,hk⟩;rw[U7] at hr;exact hf _ _ q m k hr);cases oc;{exact ⟨cur,ws,h⟩}
 · simp only[b8] at h;cases h2:beq (land (Nat.sub z x) g) g<;>simp only[h2] at h
   {exact ⟨cur,ws,h⟩}
   · cases h3:beq n e<;>simp only[h3] at h
     · cases h4:beq (Nat.succ n) e<;>simp only[h4] at h
       {exact j cur ws h};{rw[j5] at h;exact w6 j h}
     · cases h5:g1 v1 v2 a<;>simp only[h5] at h
       {exact ⟨cur,ws,h⟩};{rw[j5] at h;exact w8 j h}
lemma bb {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,e6 (f z v)) (m q g e n v1 v2 z x y a c':ℕ) (oa oc:O) (xs:J XS) (mk:O->(J WS->O)->O) (t:∀ onDup h,mk onDup h=true->onDup=true\/∃ r,h r=true) :
  e6 (Q8 f m q g e n v1 v2 z x y a c' oa oc xs mk):=fun cur ws k h=>by
 have j:e6 (fun c1 w k'=>k8 f m q g e n v1 v2 z x y a c' oa oc xs mk k' c1 w):=fun c1 w k' hh=>by
  unfold k8 at hh;cases a0:ble n e<;>simp only[a0] at hh
  {exact ⟨c1,w,hh⟩};{obtain ⟨c2,w2,h2⟩:=D2 hf m q g e n v1 v2 z x a c' oc xs mk t c1 w _ hh;obtain ⟨c3,w3,h3⟩:=K6 hf m q g e n v1 v2 z y a c' oa xs mk t c2 w2 _ h2;exact Y3 hf m q g e n z x y a c' xs mk t c3 w3 k' h3}
 unfold Q8 L2 at h;cases oa;{exact j cur ws k h};{cases oc;{exact j cur ws k h};{rcases t _ _ h with hk|⟨r,hr⟩;{exact j cur ws k hk};{rw[Z4] at hr;obtain ⟨c1,w,h1⟩:=hf z _ cur ws _ hr;exact j c1 w k h1}}}
lemma G4 {r t:ℕ} {P:J J0} {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ z v,e6 (f z v)) (g e n v1 v2 z:ℕ) (v:J WS) (xs:J XS) (a c:WS) (oa oc j:O) (tt:ℕ) :
   e6 (M4 r t P f g e n v1 v2 z v xs a c oa oc j tt):=fun cur ws k h=>by
 unfold M4 at h;simp only[b8] at h;set uf:=@rec (fun _=>ℕ) (lor a.f c.f) (land a.f c.f) j;set m:=@rec (fun _=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) j
 set x:=@rec (fun _=>ℕ×ℕ)
   (bv (land a.f c.f) fun w=>d6 false m uf (xor c.f w) (xor a.f w) (lor a.c c.c) P 0 0)
   (bv (land a.tc c.tc) fun q=>d6 true m uf (xor c.tc q) (xor a.tc q) (lor a.c c.c) P 0 0)
   j
 have a0:∀ (cont:ℕ->ℕ->O), @rec (fun _=>O) (A8 m uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P cont 0 0) (D5 m uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P cont 0 0) j =
     cont x.1 x.2:=fun cont=>by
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
lemma S9 {m q:ℕ} {P:J J0} {ls:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,e6 (f s z v)) (g e n w t z:ℕ) (v:J WS) (r:J XS) (a c:WS) (oa x j:O) (tt:ℕ) :
  e6 (W7 m q P ls f g e n w t z v r a c oa x j tt):=fun cur ws k h=>by
 unfold W7 at h;simp only[b8] at h;cases hp:cr ls a.tt c.tt tt<;>simp only[hp] at h
 {exact ⟨cur,ws,h⟩};{exact G4 (hf tt) g e n w t z v r a c oa x j tt cur ws k h}
lemma S8 {m q:ℕ} {P:J J0} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,e6 (f s z v)) (g e n w t z:ℕ) (v:J WS) (r:J XS) (a c:WS) (oa x j:O) (tt:ℕ) :
  e6 (W6 m q P f g e n w t z v r a c oa x j tt):=fun cur ws k h=>by
 unfold W6 at h;simp only[b8] at h;exact G4 (hf tt) g e n w t z v r a c oa x j tt cur ws k h
lemma S6 {h:B0} (w:∀ a c z x d tt,e6 (h a c z x d tt)) (ax cx:XS):e6 (N4 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have j:e6 (fun m e r=>A4 h a c ya yc r m e):=fun m e r h1=>by
   unfold A4 at h1;cases v:beq (land ya c.f) ya<;>simp only[v] at h1
   {exact ⟨m,e,h1⟩}
   · cases t:beq (land yc a.f) yc<;>simp only[t] at h1
     {exact ⟨m,e,h1⟩};{exact w a c true true true _ m e r h1}
 unfold N4 v0 at q;cases v:beq (land xa c.tc) xa<;>simp only[v] at q
 {exact j cur ws k q}
 · cases t:beq (land xc a.tc) xc<;>simp only[t] at q
   {exact j cur ws k q};{obtain ⟨m,e,h1⟩:=w a c true true false _ cur ws _ q;exact j m e k h1}
lemma S5 {h:B0} (t:∀ a c z x d tt,e6 (h a c z x d tt)) (ax cx:XS):e6 (N3 h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k q
 have m:e6 (fun j e r=>A3 h a c ya yc r j e):=fun j e r h1=>by
   unfold A3 at h1;cases w:beq (land ya c.f) ya<;>simp only[w] at h1
   · cases v:beq (land yc a.f) yc<;>simp only[v] at h1
     {exact ⟨j,e,h1⟩};{exact t a c false true true _ j e r h1}
   {exact t a c true _ true _ j e r h1}
 unfold N3 u9 at q;cases w:beq (land xa c.tc) xa<;>simp only[w] at q
 · cases v:beq (land xc a.tc) xc<;>simp only[v] at q
   {exact m cur ws k q};{obtain ⟨j,e,h1⟩:=t a c false true false _ cur ws _ q;exact m j e k h1}
 {obtain ⟨j,e,h1⟩:=t a c true _ false _ cur ws _ q;exact m j e k h1}
lemma S4 {h:B0} (j:∀ a c r q d tt,e6 (h a c r q d tt)) (ax cx:XS):e6 (N2 h ax cx):=by rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e;unfold N2 at e;obtain ⟨t,m,h1⟩:=j a c _ _ false _ cur ws _ e;exact j a c _ _ true _ t m k h1
lemma M3 {lb H:ℕ} {h:x7} (x:∀ nl a c oa z d tt,e6 (h nl a c oa z d tt)) (ax cx:XS):e6 (D0 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have j:e6 (fun q m t=>C9 lb H h a c ya yc t q m):=fun q m t h1=>by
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
lemma M2 {lb H:ℕ} {h:x7} (v:∀ nl a c oa z d tt,e6 (h nl a c oa z d tt)) (ax cx:XS):e6 (C8 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k e
 have m:e6 (fun q j t=>C7 lb H h a c ya yc t q j):=fun q j t h1=>by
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
lemma M1 {lb H:ℕ} {h:x7} (v:∀ nl a c x w d tt,e6 (h nl a c x w d tt)) (ax cx:XS):e6 (C6 lb H h ax cx):=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;intro cur ws k j
 have m:e6 (fun q e t=>C5 lb H h a c ya yc t q e):=fun q e t h1=>by
   unfold C5 at h1;simp only[b8] at h1;cases b0:ble lb (r5 a.r c.r true)<;>simp only[b0] at h1
   {exact ⟨q,e,h1⟩}
   · cases bh:hb H (r5 a.r c.r true)<;>simp only[bh] at h1
     {exact ⟨q,e,h1⟩};{exact v _ a c _ _ true _ q e t h1}
 unfold C6 K0 at j;simp only[b8] at j;cases b0:ble lb (r5 a.r c.r false)<;>simp only[b0] at j
 {exact m cur ws k j}
 · cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at j
   {exact m cur ws k j};{obtain ⟨q,e,h1⟩:=v _ a c _ _ false _ cur ws _ j;exact m q e k h1}
def gn (e:J XS):J XS:=List.rec (motive:=fun _=>J XS) [] (fun a _ c=>@rec (fun _=>J XS) c (a :: c) (beq a.w.r 0)) e
lemma L8 (c:J XS):∀ (k:J XS->J XS->O),
  F7 c k=k (gn c) (ge c):=by
 induction c with
 | nil => intro k;rfl
 | cons a t e => intro k;change @rec (fun _=>O) (F7 t fun r s=>k r (a :: s)) (F7 t fun r s=>k (a :: r) s) (beq a.w.r 0)=_;have h1:gn (a :: t)=@rec (fun _=>J XS) (gn t) (a :: gn t) (beq a.w.r 0):=rfl;have h2:ge (a :: t)=@rec (fun _=>J XS) (a :: ge t) (ge t) (beq a.w.r 0):=rfl;rw[h1,h2];cases beq a.w.r 0<;>exact e _
lemma G3 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (j:∀ a c,e6 (h a c)) (m:J XS) :
  e6 (fun cur ws k=>E0 h m k cur ws):=fun cur ws k e=>by
 unfold E0 at e;dsimp only at e;rw[L8] at e;obtain ⟨t,q,h1⟩:=E1 (fun a _ c _=>j a c) cur ws _ e;exact y6 (fun a _=>fun c w r h2=>y6 (fun b _=>j a b) c w r h2) t q k h1
lemma G2 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (m:∀ a c,e6 (h a c)) (e:J XS) : e6 (fun cur ws k=>N9 h e k cur ws):=fun cur ws k j =>
 E1 (fun a _ c _=>m a c) cur ws k j
lemma K4 {h:B0} (q:∀ a c t r d tt,e6 (h a c t r d tt)) (e n:ℕ) (m:J XS) :
   e6 (fun cur ws k=>C3 h e n m k cur ws):=fun cur ws k j=>by
 unfold C3 at j;cases h1:ble n e<;>simp only[h1] at j
 {exact G3 (S6 q) m cur ws k j}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at j
   {exact G3 (S5 q) m cur ws k j};{exact G3 (S4 q) m cur ws k j}
lemma K3 {j m:ℕ} {P:J J0} {ls0:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ s z v,e6 (f s z v)) (g e n t r z:ℕ) (v:J WS) (h:J XS) :
  e6 (fun cur ws k=>y9 j m P ls0 f g e n t r z v h k cur ws):=fun cur ws k q=>by
 unfold y9 at q;cases a0:beq ls0 0<;>simp only[a0] at q
 {exact K4 (fun a c x w d tt=>S9 hf g e n t r z v h a c x w d tt) e n h cur ws k q};{exact K4 (fun a c x w d tt=>S8 hf g e n t r z v h a c x w d tt) e n h cur ws k q}
lemma v7 {h j:ℕ} {P:J J0} {lb H:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hf:∀ nl z v,e6 (f nl z v)) (g e n t r z:ℕ) (v:J WS) (m:J XS) :
   e6 (fun cur ws k=>v8 h j P lb H f g e n t r z v m k cur ws):=fun cur ws k q=>by
 have hh:∀ nl a c x w d tt,e6 (M4 h j P (f nl) g e n t r z v m a c x w d tt):=fun nl a c x w d tt=>G4 (hf nl) g e n t r z v m a c x w d tt;unfold v8 at q;cases h1:ble n e<;>simp only[h1] at q
 {exact G2 (M3 hh) m cur ws k q}
 · cases h2:ble (Nat.succ n) e<;>simp only[h2] at q
   {exact G2 (M2 hh) m cur ws k q};{exact G2 (M1 hh) m cur ws k q}
lemma G5 (q j m:ℕ) (P:J J0) (g:ℕ) (c:ℕ) :
  ∀ k ls0 z v,e6 (H3 q j m P g c k ls0 z v):=by
 induction c with
 | zero => intro _ _ _ _;exact e6.false
 | succ c ih =>
  intro k ls0 z v cur ws ret h;have r:H3 q j m P g (c+1) k ls0 z v cur ws ret = st (E9 v) fun n=>@rec (fun _=>O) (m8 q v cur ws ret fun t => B1 j m (Nat.succ k) n t cur ws ret fun y v1 x c1 w => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => y9 j m P ls0 (H3 q j m P g c k1) g e n v1 x z v t ret c1 w) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
  {exact C0 (fun t a0=>D8 (fun y v1 x c1 w hF => K3 (ih _) g _ _ v1 x z v t c1 w ret hF) a0) h};{exact bN h}
lemma A5 (m c j:ℕ) (P:J J0) (g K:ℕ) (q:ℕ) :
  ∀ k lb z v,e6 (K5 m c j P g K q k lb z v):=by
 induction q with
 | zero => intro _ _ _ _;exact e6.false
 | succ q ih =>
  intro k lb z v cur ws ret h;have r:K5 m c j P g K (q+1) k lb z v cur ws ret = st (E9 v) fun n=>@rec (fun _=>O) (m8 m v cur ws ret fun t => B1 c j (Nat.succ k) n t cur ws ret fun y x w c1 w1 => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => v8 c j P lb FF (K5 m c j P g K q k1) g e n x w z v t (y9 c j P 0 (H3 m c j P g K k1) g e n x w z v t ret) c1 w1) false (ble n 1):=rfl;rw[r] at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
  · exact C0 (fun t a0=>D8 (fun y x w c1 w1 hF=>by
    obtain ⟨c2,w2,h2⟩:=v7 (ih _) g _ _ x w z v t c1 w1 _ hF
    exact K3 (G5 m c j P g K _) g _ _ x w z v t c2 w2 ret h2) a0) h
  {exact bN h}
lemma S3 (c e j:ℕ) (P:J J0) (g K H2 ph2 k lb z:ℕ) (v:J WS) :
   e6 (M9 c e j P g K H2 ph2 k lb z v):=fun cur ws ret h=>by
 unfold M9 at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
 · exact C0 (fun r m=>D8 (fun y x w c1 w1 hF=>by
    obtain ⟨c2,t,h2⟩:=v7 (A5 c e j P g K K _) g _ _ x w z v r c1 w1 _ hF;cases q:beq ph2 1<;>simp only[q] at h2
    {exact ⟨c2,t,h2⟩}
    · exact K3 (G5 c e j P g K _) g _ _ x w z v r c2 t ret h2) m) h
 {exact bN h}
lemma bu (c e j:ℕ) (P:J J0) (g K H1 H2 ph2 z:ℕ) (v:J WS) :
  e6 (R9 c e j P g K H1 H2 ph2 z v):=fun cur ws ret h=>by
 unfold R9 at h;simp only[b8] at h;cases hb:ble (E9 v) 1<;>simp only[hb] at h
 {exact C0 (fun q m=>D8 (fun y w t c1 r x => v7 (S3 c e j P g K H2 ph2 _) g _ _ w t z v q c1 r ret x) m) h};{exact bN h}
lemma U9 {c:J XS} {a:XS} (ha:a∈c) (h:a.w.r=0):a∈gn c:=by
 induction c with
 | nil => simp at ha
 | cons x c e => change a∈@rec (fun _=>J XS) (gn c) (x :: gn c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[h];simp};{cases beq x.w.r 0;exact e ha;exact mC _ (e ha)}
lemma U8 {c:J XS} {a:XS} (ha:a∈c) (h:a.w.r≠0):a∈ge c:=by
 induction c with
 | nil => simp at ha
 | cons x c e => change a∈@rec (fun _=>J XS) (x :: ge c) (ge c) (beq x.w.r 0);rcases mC1 ha with rfl|ha;{rw[y3 h];simp};{cases beq x.w.r 0;exact mC _ (e ha);exact e ha}
lemma ay {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (q:∀ a c,e6 (h a c)) {xs:J XS} {k:ℕ->J ℕ->O} {cur:ℕ} {ws:J ℕ} (v:E0 h xs k cur ws=true) {a c:XS} (ha:a∈xs) (hc:c∈xs) (a0:a≠c) (hr:a.w.r=0\/c.w.r=0) :
  (∃ z t k1,h a c z t k1=true)\/(∃ z t k1,h c a z t k1=true):=by
 unfold E0 at v;rw[L8] at v;by_cases j:a.w.r=0;{by_cases e:c.w.r=0;{exact V9 (fun x _ y _=>q x y) v a (U9 ha j) c (U9 hc e) a0};{obtain ⟨z,t,h1⟩:=E1 (fun x _ y _=>q x y) cur ws _ v;obtain ⟨c2,w2,k2,h2⟩:=C2 (fun x _=>fun c' w' k' m=>y6 (fun y _=>q x y) c' w' k' m) h1 a (U9 ha j);exact lI (C2 (fun y _=>q a y) h2 c (U8 hc e))}};{have e:=hr.resolve_left j;obtain ⟨z,t,h1⟩:=E1 (fun x _ y _=>q x y) cur ws _ v;obtain ⟨c2,w2,k2,h2⟩:=C2 (fun x _=>fun c' w' k' m=>y6 (fun y _=>q x y) c' w' k' m) h1 c (U9 hc e);exact lR (C2 (fun y _=>q c y) h2 a (U8 ha j))}
lemma J9 {h:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (hh:∀ a c,e6 (h a c)) {e:J XS} {k:ℕ->J ℕ->O} {cur:ℕ} {ws:J ℕ} (hp:N9 h e k cur ws=true) {a c:XS} (ha:a∈e) (hc:c∈e) (v:a≠c) (t:a.w.r≠0) (q:c.w.r≠0) : (∃ z j m,h a c z j m=true)\/(∃ z j m,h c a z j m=true):=V9 (fun x _ y _=>hh x y) hp a (U8 ha t) c (U8 hc q) v
def jc (R:ℕ->ℕ) (v:J WS):Prop:=∀ w∈v,w.r=0\/w.r=R w.tt
lemma k6.rel {R':ℕ->ℕ} {m tg k:ℕ} {S:I ℕ} (h:k6 R m tg k S) (e:∀ d a b,Al R d a b->Al R' d a b):k6 R' m tg k S:=by
 induction h with|stop=>exact .stop|bi hab c _ ih=>exact .bi hab (e _ _ _ c) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:O} {S j:I ℕ} (h:Bi R d a b S j) (m:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S j:=by obtain ⟨e,U,r,q,c⟩:=h;exact ⟨e,U,r,q,m _ _ _ c⟩
lemma z5 {ra rb:ℕ} {d:O} (m:1≤ra) (j:ra≤MAXR)
  (h:1≤rb) (e:rb≤MAXR) (c:ra≠rb):j8 ra rb d∈p9:=by
 have aux:∀ {a b:ℕ} {d':O},1≤a->a<b->b≤MAXR->j8 a b d'∈p9:=(by intro a b d' r q hb;unfold p9;rw[mem_flatMap];refine ⟨a-1,List.mem_range.2 (by omega),?_⟩;rw[mem_flatMap];refine ⟨b-1,List.mem_range.2 (by omega),?_⟩;rw[iL (by omega:a-1<b-1),show a-1+1=a by omega,show b-1+1=b by omega];cases d'<;>simp)
 rcases Nat.lt_or_gt_of_ne c with hlt|hgt;{exact aux m hlt e};{rw[L5];exact aux h hgt j}
set_option maxRecDepth 32000 in
lemma du:∀ k∈p9,hb FF k=true:=by decide +kernel
lemma W9 {R:ℕ->ℕ} {m tg j:ℕ} {d:O} {a b:ℕ} {S r:I ℕ} (c:Bi Z0 d a b S r) (h:∀ q<j+1,¬ x9 Z0 m tg q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) :
  ∀ q<j,¬ x9 Z0 m tg q (C m ({x|R x≠0} ∪ (r:Set ℕ))):=by
 intro q t e;refine h (q+1) (by omega) (.bi (d:=d) (a:=a) (b:=b) (lI (lR c.sub.1)) (lI (lR c.sub.2.1)) (U5 _ _ _) (e.mono le_rfl ?_));rintro x ((hx|hx)|hx);{exact lR (lI (lI hx))};{have hx':=c.sub.2.2 hx;simp only[CJ] at hx';rcases hx' with rfl|hx';exacts [lI rfl,lR (lI (lR hx'))]};{exact lR (lR hx)}
section SoundSearch
variable {mz tm fm g:ℕ} {P:J ℕ} (Xctx:gh T mz tm fm g P)
include Xctx
lemma T4 {k k' z:ℕ} {v r:J WS} {S S':I ℕ} {d':O} {a c:WS} {ka kc:O} (hs:F3 mz tm fm P (k+1) z v S) (hm:H7 R mz tm (k'+1) S) (hk:k'≤k) (hb:Bi R d' a.tt c.tt S S') (hl:k6 R mz tm k' S') (ha:a∈v) (hc:c∈v) (fc:ka=decide (a.tt∈S')) (fa:kc=decide (c.tt∈S')) :
    let a0:=rec (land a.tc c.tc) (lor a.tc c.tc) d';let uf:=rec (lor a.f c.f) (land a.f c.f) d';let ut:=rec (land a.t c.t) (lor a.t c.t) d'
    let pr:=@rec (fun _=>ℕ×ℕ)
      (bv (land a.f c.f) fun e4=>d6 false a0 uf (xor c.f e4) (xor a.f e4) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
      (bv (land a.tc c.tc) fun e3=>d6 true a0 uf (xor c.tc e3) (xor a.tc e3) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
    let o:WS:=⟨op d' a.tt c.tt,a0,uf,ut,mul ut uf,pr.1,0⟩
    A9 o a c v ka kc r ->
    F3 mz tm fm P k (z+(a.c+c.c)-pr.2-pr.1-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' /\
    beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  intro a0 uf ut pr o d2;obtain ⟨b,fr,cx,hz⟩:=hs.bud;have gc:=cj Xctx hs.rep hs.wok cx hm (by omega);have ft:a.tt≠c.tt:=hb.1;have gk:=hb.fresh hl hm.2;have gs:o.tt∉S:=fun h=>gk (u6 _ _ (by simpa[o] using h));have wa:=hs.wok a ha;have wc:=hs.wok c hc;have cb:n3 tm fm o:=W2 d' wa.ws wc.ws pr.1;have c4:pr.1=pk P.length (fun j=>x2 (beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)):=(by cases d';{simpa only[pr,y5] using (s5 (a3 tm) (a3 fm) false a0 uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).1};{simpa only[pr,y5] using (s5 (a3 tm) (a3 fm) true a0 uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).1});set fgc:ℕ->ℕ:=fun j=>x2 (beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0);set d1v:=@rec (fun _=>ℕ) (xor c.f (land a.f c.f)) (xor c.tc (land a.tc c.tc)) d';set d2v:=@rec (fun _=>ℕ) (xor a.f (land a.f c.f)) (xor a.tc (land a.tc c.tc)) d'
  set ffm:ℕ->ℕ:=fun j =>
    let p:=P.getD j 0;let ptm:=a4 (a3 tm) p;let pfm:=a4 (a3 fm) p;let dm:=@rec (fun _=>ℕ) pfm ptm d'
    x2 (beq (land a0 ptm) 0||beq (land uf pfm) 0||(lor a.c c.c).testBit (4*j)||beq (land d1v dm) 0||beq (land d2v dm) 0)
  have f0:pr.2=pk P.length ffm:=(by cases d';{simpa only[pr,y5,ffm,d1v,d2v] using (s5 (a3 tm) (a3 fm) false a0 uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) P).2};{simpa only[pr,y5,ffm,d1v,d2v] using (s5 (a3 tm) (a3 fm) true a0 uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) P).2})
  have c1:∀ j,fgc j≤1:=fun j=>by dsimp only[fgc];cases beq _ 0<;>cases beq _ 0<;>simp[x2]
  have b0:∀ j,ffm j≤1:=fun j=>by dsimp only[ffm];cases (_||_||_||_||_)<;>simp[x2]
  have a1:∀ j<P.length,(beq (land a0 (a4 (a3 tm) (P.getD j 0))) 0||beq (land uf (a4 (a3 fm) (P.getD j 0))) 0)=true ->
      m7 tm fm (P.getD j 0) o.tt:=by
    intro j _ h;rw[AF] at h;rcases h with h1|h2;{rw[show a0=a4 (a3 tm) o.tt from cb.htc,n6 Xctx.htm_lt] at h1;exact lI h1};{rw[show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from cb.hf,t5 Xctx.hfm_lt] at h2;exact lR h2}
  have wo:ga tm fm P o:=(by refine ⟨cb,by rw[show o.c=pr.1 from rfl,c4];exact cu (fun j _=>c1 j),fun j m h=>?_⟩;rw[show o.c=pr.1 from rfl,c4,y8 m] at h;exact a1 j m h);have ef:∀ j<P.length,fl o j=fgc j:=fun j m=>(by unfold fl;rw[show o.c=pr.1 from rfl,c4,y8 m];unfold fgc;cases (_||_)<;>rfl)
  have cc:dn r S':=by
    refine d2.rep hs.rep ha hc ft gs fun x=>?_;obtain ⟨_,U,e1,e2,_⟩:=hb;rw[e2,CJ];constructor;{rintro (h|h);{exact lI h};{refine lR ⟨by rw[e1];simp[h],fun e=>by subst e;rw[fc,e2];simp[h],fun e=>by subst e;rw[fa,e2];simp[h]⟩}}
    · rintro (h|⟨h,f1,f2⟩);{exact lI h}
      · rw[e1] at h;rcases fI1 h with rfl|h
        · have:=f1 rfl;rw[fc,CL,e2,CJ] at this;exact this
        · rcases fI1 h with rfl|h
          · have:=f2 rfl;rw[fa,CL,e2,CJ] at this;exact this
          {exact lR h}
  have ey:∀ w∈r,w.tt&&&mz=w.tt:=fun w hw=>(by rcases d2.mem hw with rfl|h;{change op d' a.tt c.tt&&&mz=op d' a.tt c.tt;rw[G8,hs.sub a ha,hs.sub c hc]};{exact hs.sub w h});have e0:∀ w∈r,ga tm fm P w:=fun w hw=>(d2.mem hw).elim (fun e=>e▸wo) (hs.wok w)
  have b1:∀ j<P.length,ffm j=1->∃ u∈C (P.getD j 0) (Im (P.getD j 0) S),V0 (tm&&&P.getD j 0) (fm&&&P.getD j 0) u (op d' a.tt c.tt&&&P.getD j 0):=by
    intro j m h1;set n:=P.getD j 0;have hn:=(Xctx.hP j m).1;have ex:a.tt∈S:=hs.rep.mem.2 ⟨a,ha,rfl⟩;have ew:c.tt∈S:=hs.rep.mem.2 ⟨c,hc,rfl⟩;dsimp only[ffm] at h1
    have cs:(beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 ||
        beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=true:=by
      change x2 (beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0)=1 at h1;cases h:(beq (land a0 (a4 (a3 tm) n)) 0||beq (land uf (a4 (a3 fm) n)) 0 || (lor a.c c.c).testBit (4*j)||beq (land d1v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0 || beq (land d2v (@rec (fun _=>ℕ) (a4 (a3 fm) n) (a4 (a3 tm) n) d')) 0);{rw[h] at h1;exact Nat.noConfusion h1};{rfl}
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
  let b':ℕ->ℕ:=fun j=>b j-ffm j
  have fn:Cl P tm k b' S':=by
    intro j m q hq c0;simp only[b'] at hq;by_cases eq:ffm j=1;{obtain ⟨u,eb,cm⟩:=b1 j m eq;exact cx j m q (by omega) (hb.kill_dom Xctx.htm Xctx.hfm (Xctx.hP j m).1 eb cm c0)}
    · have ff:ffm j=0:=by have:=b0 j;omega
      rw[ff,AU] at hq;exact cx j m (q+1) (by omega) (hb.im c0)
  have f3:=hb.min hl hm.2
  have ch:∀ j<P.length,cnt r j+ffm j≤b j:=by
    intro j m;obtain ⟨p1,p2,p3⟩:=Xctx.hP j m
    have es:cnt r j≤(S'.filter (m7 tm fm (P.getD j 0))).card:=by
      have e:cnt r j=(r.filter (fun w=>w.c.testBit (4*j))).length:=by
        have aux:∀ r0:J WS,cnt r0 j=(r0.filter (fun w=>w.c.testBit (4*j))).length:=fun r0=>by
          induction r0 with
          | nil => rfl
          | cons w t ih => rw[r6,ih,CE,fl];cases h:w.c.testBit (4*j)<;>simp[h]<;>omega
        exact aux r
      rw[e,← List.length_map WS.tt,← List.toFinset_card_of_nodup (cc.1.sublist (filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[CW,BL,CD] at hx;obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx;exact Finset.mem_filter.2 ⟨cc.mem.2 ⟨w,h1,rfl⟩,(e0 w h1).cd j m h2⟩
    obtain ⟨q,hq,c0⟩:=f3.const_dom Xctx.htm Xctx.hfm p1 p2 p3;by_cases eq:ffm j=1;{obtain ⟨u,eb,cm⟩:=b1 j m eq;have g0:¬ q+b j<k+1:=fun h=>cx j m q h (hb.kill_dom Xctx.htm Xctx.hfm p1 eb cm c0);omega}
    · have ff:ffm j=0:=by have:=b0 j;omega
      have g0:¬ q+1+b j<k+1:=fun h=>cx j m (q+1) h (hb.im c0);omega
  have num:∀ j<P.length, ffm j≤8+b j-cnt v j+(fl a j+fl c j) /\ fgc j≤8+b j-cnt v j+(fl a j+fl c j)-ffm j /\ 8≤8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j /\ 8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j<16 /\
      8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=8+b' j-cnt r j:=by
    intro j m;have q1:=gc j m;have q2:=ch j m;have q3:=ez ha hc ft j;have q4:=fr j m;have q5:=d2.cnt j;rw[ef j m] at q5;have q6:=bm a j;have q7:=bm c j;have q8:=c1 j;have q9:=b0 j;simp only[b'];cases ka<;>cases kc<;>simp at q5 ⊢<;>omega
  have e1:z+(a.c+c.c)-pr.2-pr.1=pk P.length (fun j=>8+b j-cnt v j+(fl a j+fl c j)-ffm j-fgc j):=(by rw[hz,bk wa,bk wc,f0,c4,bz,bz,V8 (fun j m=>(num j m).1),V8 (fun j m=>(num j m).2.1)]);refine ⟨⟨cc,ey,e0,b',fun j m=>by have:=fr j m;simp only[b'];omega,fn,?_⟩,?_⟩
  · rw[e1];have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=(by cases ka;exact (ct _).symm;exact bk wa);have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=(by cases kc;exact (ct _).symm;exact bk wc);rw[ea,ec,V8,V8];{exact A2 fun j m=>(num j m).2.2.2.2};{intro j m;have:=(num j m).2.2.1;have:=bm a j;have:=bm c j;cases ka<;>cases kc<;>simp<;>omega}
    {intro j m;have:=(num j m).2.2.1;have:=bm a j;cases ka<;>simp<;>omega}
  {rw[nl,AT,e1,Xctx.hg,J8 (fun j m=>(num j m).2.2.2.1)];intro j m;exact (num j m).2.2.1}
lemma t8 {f:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (fc:∀ z v,e6 (f z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {ax cx:XS} {d':O} (hs:F3 mz tm fm P (k+1) z v S) (hm:H7 R mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (bh:xs.map XS.w=v) (d0:∀ a∈xs,Q3 tm fm S a) (jr:S'.card≤e) (hv:n=e->n=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) (f3:n<e->e=k+1) (hb:Bi R d' ax.w.tt cx.w.tt S S') (hl:k6 R mz tm k' S') (ha:ax.w∈v) (hc:cx.w∈v) (jq:Q3 tm fm S ax) (jp:Q3 tm fm S cx) {oa oc:O} (hq:ax.w.tt∉S'->oa=true) (hj:cx.w.tt∉S'->oc=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (a0:M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e n v1 v2 z v xs ax.w cx.w oa oc d' (op d' ax.w.tt cx.w.tt) cur ws ret=true) : ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
    ∀ w∈r,(w.tt=op d' ax.w.tt cx.w.tt/\w.r=0)\/w∈v:=by
 subst hn;set a:=ax.w;set c:=cx.w;have e2:=hb.min hl hm.2;have jf:=hb.fresh hl hm.2;have ef:∀ w∈v,w.tt≠op d' a.tt c.tt:=fun w hw e'=>jf (e'▸u6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ec:∀ x∈S,x&&&mz=x:=fun x hx=>by obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 hx;exact hs.sub w c5
 have jj:¬ V0 tm fm 0 (op d' a.tt c.tt):=fun hd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (by simp[C]) hd;have jh:¬ V0 tm fm mz (op d' a.tt c.tt):=fun hd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (by simp[C]) hd;have jg:∀ w∈v,¬ V0 tm fm w.tt (op d' a.tt c.tt):=fun w hw hd=>hb.no_dom Xctx.htm Xctx.hfm ec hl hm.2 (u6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩)) hd;set bs:=@rec (fun _=>ℕ) (land a.tc c.tc) (lor a.tc c.tc) d';set uf:=@rec (fun _=>ℕ) (lor a.f c.f) (land a.f c.f) d';set ut:=@rec (fun _=>ℕ) (land a.t c.t) (lor a.t c.t) d'
 set pr:=@rec (fun _=>ℕ×ℕ)
  (bv (land a.f c.f) fun ft=>d6 false bs uf (xor c.f ft) (xor a.f ft) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0)
  (bv (land a.tc c.tc) fun fr=>d6 true bs uf (xor c.tc fr) (xor a.tc fr) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) 0 0) d'
 set o:WS:=⟨op d' a.tt c.tt,bs,uf,ut,mul ut uf,pr.1,0⟩;have eq:n3 tm fm o:=W2 d' (hs.wok a ha).ws (hs.wok c hc).ws pr.1;have ey:beq bs 0=false:=(by refine y3 fun hz=>jj ⟨fun t ht j3=>?_,fun _ _ _=>Nat.zero_testBit _⟩;obtain ⟨r,hr,h8⟩:=mem_iff_getElem.1 ((b7 tm t).2 ⟨g2 Xctx.htm_lt ht,ht⟩);have h1:=congrArg (fun x=>x.testBit r) hz;rw[show bs=o.tc from rfl,eq.fs,dif_pos hr,h8,j3,AD] at h1;exact bN h1);have f2:beq uf 0=false:=(by refine y3 fun hz=>jh ⟨fun t ht _=>by rw[Xctx.htm,AA,AE] at ht;exact ht.2,fun f hf j4=>?_⟩;obtain ⟨ci,jk,j2⟩:=mem_iff_getElem.1 ((b7 fm f).2 ⟨g2 Xctx.hfm_lt hf,hf⟩);have h1:=congrArg (fun x=>x.testBit ci) hz;rw[show uf=o.f from rfl,eq.fu,dif_pos jk,j2,j4,AD] at h1;exact bN h1);have h7:r7 bs uf v=false:=(by rw[show bs=a4 (a3 tm) o.tt from eq.htc,show uf=a4 (a3 fm) (fm^^^(o.tt&&&fm)) from eq.hf];exact Q2 Xctx.hmz Xctx.htm Xctx.hfm (fun w hw=>(hs.wok w hw).ws) jg);obtain ⟨r0,jd,j1⟩:=de o v ef;obtain ⟨s1,s2,s3,s4⟩:=Z3 ef jd hs.rep.1 ha hc hb.1;have ch:∀ onDup h',J7 o.tt bs uf a c d' pr.1 v onDup h'=h' r0:=fun onDup h'=>(by unfold J7;simp only[b8];exact j1 onDup h')
 have fa:beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g=true:=by
  by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
  {exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2};{exact (T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2}
 unfold M4 at a0;simp only[b8] at a0;rw[y3 (ef a ha).symm,y3 (ef c hc).symm] at a0;change rec _ _ (beq uf 0)=true at a0;rw[f2] at a0;simp only[b8] at a0;change rec _ _ (beq bs 0)=true at a0;rw[ey] at a0;change rec _ _ (r7 bs uf v)=true at a0;rw[h7] at a0;simp only[b8] at a0
 have jm:∀ (cont:ℕ->ℕ->O), @rec (fun _=>O) (A8 bs uf (xor c.f (land a.f c.f)) (xor a.f (land a.f c.f)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) (D5 bs uf (xor c.tc (land a.tc c.tc)) (xor a.tc (land a.tc c.tc)) (lor a.c c.c) (a7 (a3 tm) (a3 fm) P 1) cont 0 0) d' =
    cont pr.1 pr.2:=fun cont=>by
  cases d'<;>simp only[pr,y5,K8,M5]
 change @rec (fun _=>O) _ _ d'=true at a0;rw[jm] at a0
 change @rec (fun _=>O) (ret cur ws)
  (Q8 f (fM tm fm) 2 g e v.length v1 v2 (z+(a.c+c.c)-pr.2-pr.1) a.c c.c a.tt c.tt oa oc xs (J7 o.tt bs uf a c d' pr.1 v) cur ws ret)
  (beq (land (z+(a.c+c.c)-pr.2-pr.1) g) g)=true at a0
 rw[fa] at a0;set z1:=z+(a.c+c.c)-pr.2-pr.1
 have dm:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map WS.tt:=(by rw[← bh,BZ];rfl)
  rw[this];exact hs.rep.1
 have b0:∀ u∈xs,u.w.tt∈S/\Q3 tm fm S u:=fun u hu=>⟨hs.rep.mem.2 ⟨u.w,bh▸mM hu,rfl⟩,d0 u hu⟩;have cs:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);have es:∀ onDup h',J7 o.tt bs uf a c d' pr.1 v onDup h'=true->onDup=true\/∃ r,h' r=true:=V6 _ _ _ a c d' pr.1 v;have cc:∃ c1 w1,k8 f (fM tm fm) 2 g e v.length v1 v2 z1 a.c c.c a.tt c.tt oa oc xs (J7 o.tt bs uf a c d' pr.1 v) ret c1 w1=true:=(by unfold Q8 L2 at a0;cases oa;{exact ⟨cur,ws,a0⟩};{cases oc;{exact ⟨cur,ws,a0⟩};{rcases es _ _ a0 with je|⟨r',hg⟩;{exact ⟨cur,ws,je⟩};{rw[Z4] at hg;exact fc _ _ cur ws _ hg}}});by_cases q1:a.tt∈S'<;>by_cases q2:c.tt∈S'
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).1;simp only[AH] at ca;have e3:=s4.len;simp at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=D2 fc _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ es c1 w1 _ h1;obtain ⟨c3,w3,h3⟩:=K6 fc _ _ g e v.length v1 v2 z1 c.c a.tt c.tt oa xs _ es c2 w2 _ h2;unfold P6 at h3;rw[bT (by omega)] at h3;simp only[b8] at h3;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub (Nat.sub z1 a.c) c.c) g) g=true at e4;rw[e4] at h3
  have q:∀ c4 w4,J7 o.tt bs uf a c d' pr.1 v (ret c4 w4) (fun v'=>f (z1-a.c-c.c) v' c4 w4 ret)=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun c4 w4 h4=>by
    rw[ch] at h4;exact ⟨z1-a.c-c.c,r0,c4,w4,ret,h4,ca,fun w hw=>(s4.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases e1:beq (Nat.succ v.length) e
  · simp only[e1] at h3;cases h5:beq (add v.length 2) e;{simp only[h5] at h3;exact q c3 w3 h3}
    · simp only[h5] at h3;have jn:v.length+2=e:=qE h5;have e0:=f3 (by omega);have a1:k'≤S.card+1:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=X4 (fun _ h=>h) cs hm hb hl a1 q1 q2;rw[v5] at h3;obtain ⟨j,cb,a2⟩:=G9 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c4,w4,h4⟩:=B4 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        have cd:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,rfl⟩}
        · exfalso;have:=a2 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,
        fun hp=>by have:=a2 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exfalso;rcases cb u b2 with h0|h0<;>exact d1 (by simp[h0])}
        · exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
  · simp only[e1] at h3;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:S.card=k':=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=X5 (fun _ h=>h) cs hm hb hl a1 q1 q2;cases ff:m4 a.tt c.tt xs [];{exfalso;obtain ⟨x,hx,y,hy,ew,gs,gk,gc,g0,hh⟩:=P4 a.tt c.tt xs [] (by simpa using dm) (by simp) ff;simp only[BR] at hx hy;exact P7 cm b0 hx hy ew gs gk gc g0 hh}
    · simp only[ff] at h3;rw[v5] at h3;obtain ⟨j,cb,a2⟩:=G9 a.tt c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c4,w4,h4⟩:=B5 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        have cd:x∈S:=(by rcases fI1 hx with rfl|hx;exact hb.sub.1;simp at hx;rw[hx];exact hb.sub.2.1);obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,rfl⟩}
        · exfalso;have:=a2 u h2';simp at hx;rcases hx with hx|hx<;>omega)
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,
        fun hp=>by have:=a2 e he;simp at hp;rcases hp with hp|hp<;>omega,
        (b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exfalso;rcases cb u b2 with h0|h0<;>exact d1 (by simp[h0])}
        · exact ⟨u,h2',rfl⟩) h3
      exact q c4 w4 h4
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).1;simp only[AH,AG,AU] at ca;have e3:=s2.len;simp only[AH,AG] at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;unfold L4 at h1;rw[hj q2] at h1;simp only[b8] at h1;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub z1 a.c) g) g=true at e4;rw[e4] at h1
  have q:∀ (onDup:O) (k':ℕ->J ℕ->O) c2 w2,J7 o.tt bs uf a c d' pr.1 v onDup (fun r=>Q7 c.tt r (fun v'=>f (z1-a.c) v' c2 w2 k'))=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun onDup k' c2 w2 h2=>by
    rw[ch,U7] at h2;exact ⟨z1-a.c,r0.filter (fun w=>!beq w.tt c.tt),c2,w2,k',h2,ca,fun w hw=>(s2.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases eb:beq v.length e
  · simp only[eb] at h1;cases e1:beq (Nat.succ v.length) e;{simp only[e1] at h1;exact q _ _ c1 w1 h1}
    · simp only[e1] at h1;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=L0 (fun _ h=>h) cs hm hb hl a1 q1 q2;rw[j5] at h1;obtain ⟨j,cb,a2⟩:=t6 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c2,w2,h2⟩:=B4 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸ha);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        · exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        · exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
  · simp only[eb] at h1;obtain ⟨e0,h6⟩:=hv (qE eb);have a1:S.card=k'+1:=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=x4 (fun _ h=>h) cs hm hb hl a1 q1 q2;cases ex:g1 v1 v2 a.tt;{exfalso;obtain ⟨x,hx,y,hy,ew,gs,gc,hh⟩:=h6 a.tt ex;exact p8 cm b0 hx hy ew gs gc hh}
    · simp only[ex] at h1;rw[j5] at h1;obtain ⟨j,cb,a2⟩:=t6 a.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c2,w2,h2⟩:=B5 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸ha);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        · exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        · exact ⟨u,h2',rfl⟩) h1
      exact q _ _ c2 w2 h2
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).1;simp only[AH,AG,AU] at ca;have e3:=s3.len;simp only[AH,AG] at e3;have f1:=ca.rep.card;obtain ⟨c1,w1,h1⟩:=cc;unfold k8 at h1;rw[bT (by omega)] at h1;obtain ⟨c2,w2,h2⟩:=D2 fc _ _ g e v.length v1 v2 z1 a.c a.tt c.tt oc xs _ es c1 w1 _ h1;unfold L3 at h2;rw[hq q1] at h2;simp only[b8] at h2;have e4:=X0 Xctx ca e2 hk;change beq (land (Nat.sub z1 c.c) g) g=true at e4;rw[e4] at h2
  have q:∀ (onDup:O) (k':ℕ->J ℕ->O) c3 w3,J7 o.tt bs uf a c d' pr.1 v onDup (fun r=>Q7 a.tt r (fun v'=>f (z1-c.c) v' c3 w3 k'))=true ->
      ∃ z' r c1 w1 k1,f z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S'/\∀ w∈r,(w.tt=op d' a.tt c.tt/\w.r=0)\/w∈v:=fun onDup k' c3 w3 h3=>by
    rw[ch,U7] at h3;exact ⟨z1-c.c,r0.filter (fun w=>!beq w.tt a.tt),c3,w3,k',h3,ca,fun w hw=>(s3.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
  cases eb:beq v.length e
  · simp only[eb] at h2;cases e1:beq (Nat.succ v.length) e;{simp only[e1] at h2;exact q _ _ c2 w2 h2}
    · simp only[e1] at h2;have fn:v.length+1=e:=qE e1;have e0:=f3 (by omega);have a1:k'≤S.card:=(by have:=hs.rep.card;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=L0 (fun _ h=>h) cs hm hb.symm hl a1 q2 q1;rw[j5] at h2;obtain ⟨j,cb,a2⟩:=t6 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c3,w3,h3⟩:=B4 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸hc);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        · exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        · exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
  · simp only[eb] at h2;obtain ⟨e0,h6⟩:=hv (qE eb);have a1:S.card=k'+1:=(by have:=hs.rep.card;have:=e2.size;omega);obtain ⟨f0,ea,c0,Pi0,cm⟩:=x4 (fun _ h=>h) cs hm hb.symm hl a1 q2 q1;cases ex:g1 v1 v2 c.tt;{exfalso;obtain ⟨x,hx,y,hy,ew,gk,g0,hh⟩:=h6 c.tt ex;exact p8 cm b0 hx hy ew gk g0 hh}
    · simp only[ex] at h2;rw[j5] at h2;obtain ⟨j,cb,a2⟩:=t6 c.tt xs;have m:=(j.map (fun u=>u.w.tt)).nodup_iff.2 dm;rw[CF,BT] at m
      obtain ⟨c3,w3,h3⟩:=B5 cm Xctx.fx Xctx.fy
       (fun e he=>(d0 e (j.subset (mL _ he))).1)
       (fun x hx=>by
        simp at hx;subst hx;obtain ⟨u,b1,d2⟩:=mP1 (bh.symm▸hc);rcases mA1 (j.symm.subset b1) with b2|h2';{exact ⟨u,b2,congrArg WS.tt d2⟩}
        · exact absurd (congrArg WS.tt d2) (a2 u h2'))
       m.2.1
       (fun e he=>⟨(b0 e (j.subset (mR _ he))).1,fun hp=>by simp at hp;exact a2 e he hp,(b0 e (j.subset (mR _ he))).2⟩)
       (fun x cd d1=>by
        obtain ⟨w,c5,rfl⟩:=hs.rep.mem.1 cd;obtain ⟨u,b1,rfl⟩:=mP1 (bh.symm▸c5);rcases mA1 (j.symm.subset b1) with b2|h2';{exact absurd (by simp[cb u b2]) d1}
        · exact ⟨u,h2',rfl⟩) h2
      exact q _ _ c3 w3 h3
 ·
  have ca:=(T4 Xctx hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).1;simp only[AG,AU] at ca;unfold Q8 L2 at a0;rw[hq q1,hj q2,ch,Z4] at a0;exact ⟨z1,r0.filter (fun w=>!(beq w.tt a.tt||beq w.tt c.tt)),cur,ws,_,a0,ca,fun w hw=>(s1.mem hw).imp (fun (he:w=o)=>⟨he▸rfl,he▸rfl⟩) id⟩
lemma M0 {e n:ℕ} {h:B0} (z:∀ a c r oc d tt,e6 (h a c r oc d tt)) {ax cx:XS} {d':O} {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (h0:¬ (n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (h1:¬ (n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (j:(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 h) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 h) (N2 h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃ q m k1,h ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) q m k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at h0 h1 j ⊢;cases b1:ble n e
 · simp only[b1] at j;obtain ⟨r,oc⟩:=h0 (fun v=>by rw[bT v] at b1;exact bN b1);unfold N4 v0 at j;dsimp only at j;cases d';{simp only[AG] at r oc ⊢;rw[r,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at r oc ⊢
     have h2:∃ q m,A4 h a c ya yc k q m=true:=by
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
       have h2:∃ q m,A3 h a c ya yc k q m=true:=by
         cases p1:beq (land xa c.tc) xa<;>simp only[p1] at j
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at j
           {exact ⟨cur,ws,j⟩};{exact z a c false true false _ cur ws _ j}
         {exact z a c true _ false _ cur ws _ j}
       obtain ⟨q,m,h2⟩:=h2;unfold A3 at h2;rcases t with r|oc;{rw[r] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨q,m,k,h2⟩};{exact ⟨q,m,k,h2⟩}
   {simp only[b2] at j;unfold N2 at j;dsimp only at j;cases d';{exact ⟨cur,ws,_,j⟩};{obtain ⟨q,m,h2⟩:=z a c _ _ false _ cur ws _ j;exact ⟨q,m,k,h2⟩}}
lemma H0 {lb H e n:ℕ} {h:x7} (hh:∀ nl a c oa oc d tt,e6 (h nl a c oa oc d tt)) {ax cx:XS} {d':O} {cur:ℕ} {ws:J ℕ} {k:ℕ->J ℕ->O} (c2:lb≤j8 ax.w.r cx.w.r d') (a0:hb H (j8 ax.w.r cx.w.r d')=true) (h0:¬ (n≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (h1:¬ (n+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) (j:(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H h) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H h) (C6 lb H h) (ble (Nat.succ n) e)) (ble n e)) ax cx cur ws k=true) : ∃ z q k1,h (j8 ax.w.r cx.w.r d'+1) ax.w cx.w (bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x) (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)
     d' (op d' ax.w.tt cx.w.tt) z q k1=true:=by
 rcases ax with ⟨a,xa,ya,_⟩;rcases cx with ⟨c,xc,yc,_⟩;dsimp only at c2 a0 h0 h1 j ⊢;have a1:=bT c2
 have a2:∀ (fn:ℕ->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀ gk,e6 (fn gk)) -> ∀ cur ws v,(st (r5 a.r c.r false) fun gk=>rec (v cur ws) (rec (v cur ws) (fn gk cur ws v) (hb H gk)) (ble lb gk))=true->∃ z q,v z q=true:=
   fun fn c3 c0 t v m=>by
     simp only[b8] at m;cases b:ble lb (r5 a.r c.r false)<;>simp only[b] at m
     {exact ⟨c0,t,m⟩};{cases bh:hb H (r5 a.r c.r false)<;>simp only[bh] at m;exact ⟨c0,t,m⟩;exact c3 _ c0 t v m}
 cases b1:ble n e
 · simp only[b1] at j;obtain ⟨oa,oc⟩:=h0 (fun bs=>by rw[bT bs] at b1;exact bN b1);unfold D0 K2 at j;dsimp only at j;cases d';{simp only[AG,b8,F0,a1,a0] at oa oc j ⊢;unfold v0 at j;rw[oa,oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
   · simp only[AH] at oa oc ⊢
     have h2:∃ z q,C9 lb H h a c ya yc k z q=true:=
       a2 (fun gk c0 t v=>v0 (h (Nat.succ gk)) a c xa xc v c0 t) (fun gk c0 t v m=>by
         unfold v0 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
         {exact ⟨c0,t,m⟩}
         · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
           {exact ⟨c0,t,m⟩}
           · exact hh _ a c true true false _ c0 t v m) cur ws _ j
     obtain ⟨z,q,h2⟩:=h2;unfold C9 A4 at h2;simp only[b8,F0,a1,a0] at h2;rw[oa,oc] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩
 · simp only[b1] at j;cases b2:ble (Nat.succ n) e
   · simp only[b2] at j;have b0:=h1 (fun bs=>by rw[bT bs] at b2;exact bN b2);unfold C8 K1 at j;dsimp only at j;cases d'
     · simp only[AG,b8,F0,a1,a0] at b0 j ⊢;unfold u9 at j;rcases b0 with oa|oc;{rw[oa] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩}
       · cases oa':beq (land xa c.tc) xa<;>rw[oa'] at j<;>dsimp only at j
         {rw[oc] at j ⊢;dsimp only at j;exact ⟨cur,ws,_,j⟩};{exact ⟨cur,ws,_,j⟩}
     · simp only[AH] at b0 ⊢
       have h2:∃ z q,C7 lb H h a c ya yc k z q=true:=
         a2 (fun gk c0 t v=>u9 (h (Nat.succ gk)) a c xa xc v c0 t) (fun gk c0 t v m=>by
           unfold u9 at m;cases p1:beq (land xa c.tc) xa<;>simp only[p1] at m
           · cases p2:beq (land xc a.tc) xc<;>simp only[p2] at m
             {exact ⟨c0,t,m⟩};{exact hh _ a c false true false _ c0 t v m}
           · exact hh _ a c true _ false _ c0 t v m) cur ws _ j
       obtain ⟨z,q,h2⟩:=h2;unfold C7 A3 at h2;simp only[b8,F0,a1,a0] at h2;rcases b0 with oa|oc;{rw[oa] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩}
       · cases oa':beq (land ya c.f) ya<;>rw[oa'] at h2<;>dsimp only at h2
         {rw[oc] at h2 ⊢;dsimp only at h2;exact ⟨z,q,k,h2⟩};{exact ⟨z,q,k,h2⟩}
   · simp only[b2] at j;unfold C6 K0 at j;dsimp only at j;cases d';{simp only[AG,b8,F0,a1,a0] at j ⊢;exact ⟨cur,ws,_,j⟩}
     · have h2:∃ z q,C5 lb H h a c ya yc k z q=true:=
         a2 (fun gk c0 t v=>h (Nat.succ gk) a c _ _ false _ c0 t v) (fun gk=>hh _ a c _ _ false _) cur ws _ j
       obtain ⟨z,q,h2⟩:=h2;unfold C5 W0 at h2;simp only[b8,F0,a1,a0] at h2;exact ⟨z,q,k,h2⟩
lemma t7 {S q:I ℕ} {ax cx:XS} {d':O} {k k' z e:ℕ} {v:J WS} (hs:F3 mz tm fm P (k+1) z v S) (hm:H7 Z0 mz tm (k'+1) S) (b0:q.card≤e) (hb:Bi Z0 d' ax.w.tt cx.w.tt S q) (hl:k6 Z0 mz tm k' q) (ha:ax.w∈v) (hc:cx.w∈v) (c0:Q3 tm fm S ax) (bh:Q3 tm fm S cx) : (ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true) /\ (cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) /\ (¬ (v.length≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true /\ (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true) /\ (¬ (v.length+1≤e)->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true \/
  (bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true):=by
 have fa:ax.w.tt∉q->(bif d' then beq (land ax.y cx.w.f) ax.y else beq (land ax.x cx.w.tc) ax.x)=true:=fun h=>(by cases d';exact Q0 Xctx.htm Xctx.hfm (hs.wok _ hc).ws c0 hb hl h;exact T3 Xctx.htm Xctx.hfm (hs.wok _ hc).ws c0 hb hl h);have fc:cx.w.tt∉q->(bif d' then beq (land cx.y ax.w.f) cx.y else beq (land cx.x ax.w.tc) cx.x)=true:=fun h=>(by cases d';exact Q0 Xctx.htm Xctx.hfm (hs.wok _ ha).ws bh hb.symm hl h;exact T3 Xctx.htm Xctx.hfm (hs.wok _ ha).ws bh hb.symm hl h);have a0:op d' ax.w.tt cx.w.tt∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));obtain ⟨c3,U,e1,e2,_⟩:=hb;have t:op d' ax.w.tt cx.w.tt∉U:=fun h=>a0 (by rw[e1];simp[h]);have b2:ax.w.tt≠op d' ax.w.tt cx.w.tt:=fun e=>a0 (by rw[← e,e1];simp);have b1:cx.w.tt≠op d' ax.w.tt cx.w.tt:=fun e=>a0 (by rw[← e,e1];simp);have j:=hs.rep.card;have c2:ax.w.tt∈q->v.length≤q.card:=fun c=>(by have a2:ax.w.tt∈U:=(by rw[e2,CJ] at c;exact c.resolve_left b2);have eS:S=insert cx.w.tt U:=(by rw[e1,insert_comm,insert_eq_of_mem a2]);have h1:=card_insert_le cx.w.tt U;rw[e2,card_insert_of_notMem t];rw[eS] at j;omega);have c1:cx.w.tt∈q->v.length≤q.card:=fun m=>(by have a1:cx.w.tt∈U:=(by rw[e2,CJ] at m;exact m.resolve_left b1);have eS:S=insert ax.w.tt U:=(by rw[e1,insert_eq_of_mem a1]);have h1:=card_insert_le ax.w.tt U;rw[e2,card_insert_of_notMem t];rw[eS] at j;omega);have bs:ax.w.tt∈q->cx.w.tt∈q->v.length+1≤q.card:=fun c m=>(by have a2:ax.w.tt∈U:=(by rw[e2,CJ] at c;exact c.resolve_left b2);have a1:cx.w.tt∈U:=(by rw[e2,CJ] at m;exact m.resolve_left b1);have eS:S=U:=(by rw[e1,insert_eq_of_mem a1,insert_eq_of_mem a2]);rw[e2,card_insert_of_notMem t,← eS,j]);refine ⟨fa,fc,fun r=>⟨fa (fun c=>r (lTr (c2 c) b0)),fc (fun m=>r (lTr (c1 m) b0))⟩,fun r=>?_⟩;by_cases c:ax.w.tt∈q;{exact lR (fc (fun m=>r (lTr (bs c m) b0)))};{exact lI (fa c)}
lemma C4 {k k' n y:ℕ} {S S1:I ℕ} {d:O} {a b:ℕ} {xs:J XS} (hn:S.card=n) (hm:H7 Z0 mz tm (k'+1) S) (hk:k'+1≤k) (hb:Bi Z0 d a b S S1) (hl:k6 Z0 mz tm k' S1) (q:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e) (hy:y=0\/(y=1/\n=k/\∀ u,∃ x∈xs,∃ z∈xs,x.w.tt≠z.w.tt/\x.w.tt≠u/\z.w.tt≠u/\v9 x z=true)) :
   S1.card≤k-y:=by
 have hs:=(hb.min hl hm.2).size;rcases hy with rfl|⟨rfl,rfl,r⟩;{omega}
 · by_cases cc:k'+1<S.card;{omega}
   · have bh:S.card=k'+1:=by omega
     have j:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);have a0:op d a b∉S:=fun h=>hb.fresh hl hm.2 (u6 _ _ (by simpa using h));obtain ⟨a2,U,e1,t,_⟩:=hb;have b2:op d a b∉U:=fun h=>a0 (by rw[e1];simp[h]);have cb:a≠op d a b:=fun e=>a0 (by rw[← e,e1];simp);have ca:b≠op d a b:=fun e=>a0 (by rw[← e,e1];simp)
     have c:a∉S1:=fun b0=>by
      by_cases m:b∈S1
      · have ax:a∈U:=by rw[t,CJ] at b0;exact b0.resolve_left cb
        have a1:b∈U:=(by rw[t,CJ] at m;exact m.resolve_left ca);have eS:S=U:=(by rw[e1,insert_eq_of_mem a1,insert_eq_of_mem ax]);rw[t,card_insert_of_notMem b2,← eS] at hs;omega
      {obtain ⟨f0,bs,c0,Pi0,b1⟩:=x4 (fun _ h=>h) j hm ⟨a2,U,e1,t,U5 _ _ _⟩ hl bh b0 m;obtain ⟨x,hx,z,hz,v,c5,c3,hh⟩:=r a;exact p8 b1 q hx hz v c5 c3 hh}
     have hb_out:b∉S1:=fun m=>by
      obtain ⟨f0,bs,c0,Pi0,b1⟩:=x4 (fun _ h=>h) j hm
        ⟨a2.symm,U,by rw[insert_comm];exact e1,by rw[r9];exact t,U5 _ _ _⟩ hl bh m c
      obtain ⟨x,hx,z,hz,v,c4,c2,hh⟩:=r b;exact p8 b1 q hx hz v c4 c2 hh
     have ax:a∉U:=fun h=>c (by rw[t];simp[h]);have a1:b∉U:=fun h=>hb_out (by rw[t];simp[h]);have c1:S.card=U.card+2:=(by rw[e1,card_insert_of_notMem (by simp[a2,ax]),card_insert_of_notMem a1]);rw[t,card_insert_of_notMem b2];omega
lemma Y8 {R:ℕ->ℕ} {ls0:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (cc:∀ s z v,e6 (f s z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {x y:ℕ} {d':O} (hs:F3 mz tm fm P (k+1) z v S) (hm:H7 Z0 mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (bs:xs.map XS.w=v) (m:∀ a∈xs,Q3 tm fm S a) (cd:S'.card≤e) (dm:n=e->n=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) (d2:n<e->e=k+1) (cb:Bi R d' x y S S') (hl:k6 Z0 mz tm k' S') (cm:jc R v) (ch:ls0=0\/x=ls0\/y=ls0\/ls0<op d' x y) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (hp:y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e n v1 v2 z v xs ret cur ws=true) : ∃ z' r c1 w1 k1,f (op d' x y) z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
     ∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 cb.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 cb.sub.2.1;obtain ⟨ax,a2,rfl⟩:=mP1 (bs.symm▸ha);obtain ⟨cx,a1,rfl⟩:=mP1 (bs.symm▸hc);have c0:Bi Z0 d' ax.w.tt cx.w.tt S S':=cb.rel fun _ _ _ _=>U5 _ _ _;have e1:ax.w.r=0\/cx.w.r=0:=(by obtain ⟨_,_,_,_,e3⟩:=cb;rcases e3 with h1|h1;{rcases cm ax.w ha with h2|h2;exact lI h2;exact lI (h2.trans h1)};{rcases cm cx.w hc with h2|h2;exact lR h2;exact lR (h2.trans h1)});have e2:ax≠cx:=fun e'=>cb.1 (congrArg (fun u:XS=>u.w.tt) e')
 set j:B0:=@rec (fun _=>B0)
   (W7 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) ls0 f g e v.length v1 v2 z v xs)
   (W6 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) f g e v.length v1 v2 z v xs)
   (beq ls0 0)
 have ca:∀ a' c' oa oc d tt,e6 (j a' c' oa oc d tt):=by
   cases c5:beq ls0 0<;>simp only[j,c5]
   {exact fun a' c' oa oc d tt=>S9 cc g e v.length v1 v2 z v xs a' c' oa oc d tt};{exact fun a' c' oa oc d tt=>S8 cc g e v.length v1 v2 z v xs a' c' oa oc d tt}
 have t:∀ {u1 u2:WS} {oa oc:O} {c1:ℕ} {w1:J ℕ} {k1:ℕ->J ℕ->O}, (ls0=0\/u1.tt=ls0\/u2.tt=ls0\/ls0<op d' u1.tt u2.tt) -> j u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true -> M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1)
      (f (op d' u1.tt u2.tt)) g e v.length v1 v2 z v xs u1 u2 oa oc d' (op d' u1.tt u2.tt) c1 w1 k1=true:=by
   intro u1 u2 oa oc c1 w1 k1 q a0;simp only[j] at a0;cases c5:beq ls0 0<;>simp only[c5] at a0
   {unfold W7 at a0;simp only[b8,bw q] at a0;exact a0};{unfold W6 at a0;simp only[b8] at a0;exact a0}
 have b0:∀ {fP:XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O},(∀ u1 u2,e6 (fP u1 u2)) -> E0 fP xs ret cur ws=true->(∃ c1 w1 k1,fP ax cx c1 w1 k1=true)\/(∃ c1 w1 k1,fP cx ax c1 w1 k1=true):=fun hC q=>ay hC q a2 a1 e2 e1
 have bh:(∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 j) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 j) (N2 j) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N4 j) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (N3 j) (N2 j) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   have q:C3 j e v.length xs ret cur ws=true:=(by unfold y9 at hp;cases c5:beq ls0 0<;>simp only[j,c5] at hp ⊢<;>exact hp)
   unfold C3 at q;cases b1:ble v.length e<;>simp only[b1] at q ⊢
   {exact b0 (S6 ca) q}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at q ⊢
     {exact b0 (S5 ca) q};{exact b0 (S4 ca) q}
 rcases bh with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,d0⟩:=t7 Xctx hs hm cd c0 hl ha hc (m ax a2) (m cx a1);obtain ⟨c2,w2,k2,h2⟩:=M0 Xctx ca h0 d0 h1;exact t8 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0 hl ha hc (m ax a2) (m cx a1) fa fc (t ch h2)}
 · have cs:ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0<op d' cx.w.tt ax.w.tt:=by
     rw[r9];rcases ch with h'|h'|h'|h';exacts [lI h',lR (lR (lI h')),lR (lI h'),lR (lR (lR h'))]
   obtain ⟨fc,fa,h0,d0⟩:=t7 Xctx hs hm cd c0.symm hl hc ha (m cx a1) (m ax a2);obtain ⟨c2,w2,k2,h2⟩:=M0 Xctx ca h0 d0 h1;obtain ⟨z',r,c3,w3,k3,e0,d1,c4⟩:=t8 Xctx (cc _) hs hm hk rfl bs m cd dm d2 c0.symm hl hc ha (m cx a1) (m ax a2) fc fa (t cs h2);rw[r9] at e0 c4;exact ⟨z',r,c3,w3,k3,e0,d1,c4⟩
lemma N5 {R:ℕ->ℕ} {lb H:ℕ} {f:ℕ->ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O} (cc:∀ nl z v,e6 (f nl z v)) {e n v1 v2 z k k':ℕ} {v:J WS} {xs:J XS} {S S':I ℕ} {x y:ℕ} {d':O} (hs:F3 mz tm fm P (k+1) z v S) (hm:H7 Z0 mz tm (k'+1) S) (hk:k'≤k) (hn:n=v.length) (b0:xs.map XS.w=v) (h:∀ a∈xs,Q3 tm fm S a) (c4:S'.card≤e) (d1:n=e->n=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) (d0:n<e->e=k+1) (a2:Bi Z0 d' x y S S') (hl:k6 Z0 mz tm k' S') (j:∀ w∈v,w.r=R w.tt) (e0:R x≠0) (dm:R y≠0) (e1:lb≤j8 (R x) (R y) d') (e2:hb H (j8 (R x) (R y) d')=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O} (hp:v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H f g e n v1 v2 z v xs ret cur ws=true) : ∃ z' r c1 w1 k1,f (j8 (R x) (R y) d'+1) z' r c1 w1 k1=true/\F3 mz tm fm P k z' r S' /\
     ∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 subst hn;obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 a2.sub.1;obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 a2.sub.2.1;obtain ⟨ax,t,rfl⟩:=mP1 (b0.symm▸ha);obtain ⟨cx,q,rfl⟩:=mP1 (b0.symm▸hc);have ch:ax.w.r≠0:=(by rw[j ax.w ha];exact e0);have cd:cx.w.r≠0:=(by rw[j cx.w hc];exact dm);have cb:ax≠cx:=fun e'=>a2.1 (congrArg (fun u:XS=>u.w.tt) e');have c5:lb≤j8 ax.w.r cx.w.r d':=(by rw[j ax.w ha,j cx.w hc];exact e1);have ca:hb H (j8 ax.w.r cx.w.r d')=true:=(by rw[j ax.w ha,j cx.w hc];exact e2);set m:x7:=fun nl=>M4 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) (f nl) g e v.length v1 v2 z v xs;have bs:∀ nl a' c' oa oc d tt,e6 (m nl a' c' oa oc d tt):=fun nl a' c' oa oc d tt=>G4 (cc nl) g e v.length v1 v2 z v xs a' c' oa oc d tt
 have a1:(∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H m) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H m) (C6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) ax cx c1 w1 k1=true) \/
     (∃ c1 w1 k1,(@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (D0 lb H m) (@rec (fun _=>XS->XS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (C8 lb H m) (C6 lb H m) (ble (Nat.succ v.length) e)) (ble v.length e)) cx ax c1 w1 k1=true):=by
   unfold v8 at hp;cases b1:ble v.length e<;>simp only[b1] at hp ⊢
   {exact J9 (M3 bs) hp t q cb ch cd}
   · cases b2:ble (Nat.succ v.length) e<;>simp only[b2] at hp ⊢
     {exact J9 (M2 bs) hp t q cb ch cd};{exact J9 (M1 bs) hp t q cb ch cd}
 rcases a1 with ⟨c1,w1,k1,h1⟩|⟨c1,w1,k1,h1⟩;{obtain ⟨fa,fc,h0,cm⟩:=t7 Xctx hs hm c4 a2 hl ha hc (h ax t) (h cx q);obtain ⟨c2,w2,k2,h2⟩:=H0 Xctx bs c5 ca h0 cm h1;obtain ⟨z',r,c3,w3,k3,c0,bh,a0⟩:=t8 Xctx (cc _) hs hm hk rfl b0 h c4 d1 d0 a2 hl ha hc (h ax t) (h cx q) fa fc h2;rw[j ax.w ha,j cx.w hc] at c0;exact ⟨z',r,c3,w3,k3,c0,bh,a0⟩}
 · have cs:lb≤j8 cx.w.r ax.w.r d':=by rw[L5];exact c5
   have d2:hb H (j8 cx.w.r ax.w.r d')=true:=(by rw[L5];exact ca);obtain ⟨fc,fa,h0,cm⟩:=t7 Xctx hs hm c4 a2.symm hl hc ha (h cx q) (h ax t);obtain ⟨c2,w2,k2,h2⟩:=H0 Xctx bs cs d2 h0 cm h1;obtain ⟨z',r,c3,w3,k3,c0,bh,a0⟩:=t8 Xctx (cc _) hs hm hk rfl b0 h c4 d1 d0 a2.symm hl hc ha (h cx q) (h ax t) fc fa h2;rw[L5,j ax.w ha,j cx.w hc] at c0;rw[r9] at a0;exact ⟨z',r,c3,w3,k3,c0,bh,a0⟩
theorem ba:∀ (a0:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  H3 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k ls0 z v cur ws ret=true ->
  F3 mz tm fm P k z v S->jc R v ->
  ∀ k'≤k,X7 mz tm R ls0 k' S->(∀ q<k',¬ x9 Z0 mz tm q (C mz S))->False:=by
 intro a0;induction a0 with
 | zero => intro _ _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ a0 ih =>
  intro R k ls0 z v S cur ws ret c h hs bs k' hk hc a2;have c3:H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (a0+1) k ls0 z v cur ws ret = st (E9 v) (fun n=>@rec (fun _=>O) (m8 c v cur ws ret fun xs=>B1 c 2 (Nat.succ k) n xs cur ws ret fun y v1 v2 c1 w1 => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => y9 c 2 (a7 (a3 tm) (a3 fm) P 1) ls0 (H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k1) g e n v1 v2 z v xs ret c1 w1) false (ble n 1)):=rfl;rw[c3,b8,P5] at h;cases h0:ble v.length 1
  · rw[h0] at h;have eb:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have cm:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f ca=>hc.live.cov ca.1 (c8 Xctx.htm (Xctx.hfm▸ca.2));obtain ⟨xs,d1,ax,bh⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) cm (cur:=cur) (ws:=ws) (ret:=ret);rw[d1] at h;have c5:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,d0,c0,Pi0,a1,hj⟩:=H7.ks (fun _ h=>h) c5 hc.live a2
    have cd:(xs.map (fun e=>e.w.tt)).Nodup:=by
     have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← ax,BZ];rfl)
     rw[this];exact hs.rep.1
    have b1:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,bh e he⟩;have b2:KS tm fm S (j+(k-k')) f0 d0 c0 Pi0:=⟨a1.own,a1.fk,a1.fp,a1.s1,a1.s2,a1.fq,a1.s3,fun x hx=>lTr (a1.lab x hx) (Nat.le_add_right _ _)⟩;refine C1 b2 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) cd (fun e he=>b9.of_XOk b2 (b1 e he).1 (b1 e he).2) (fun x hx=>by obtain ⟨w,d2,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,e3,rfl⟩:=mP1 (ax.symm▸d2);exact ⟨e,e3,rfl⟩) (fun y v1 v2 c1 w1 hy dm hF=>?_) h;simp only[b8] at hF
    cases hc with
    | stop hcard1 _ => have:=hs.rep.card;omega
    | @bi ls0' k0 d a b S S1 cs cc hc1 =>
     obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have b0:Bi Z0 d a b S S1:=cs.rel fun _ _ _ _=>U5 _ _ _;have ea:=C4 (y:=y) Xctx hs.rep.card ⟨b0.live hc1.live,a2⟩ hk b0 hc1.live b1 (by rcases hy with rfl|⟨rfl,ch,cx⟩;exact lI rfl;exact lR ⟨rfl,by omega,cx⟩);have e1:v.length=k+1-y->v.length=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun e4=>(by rcases hy with rfl|⟨rfl,ch,_⟩;exact ⟨by omega,dm⟩;omega)
     have e0:v.length<k+1-y->k+1-y=k+1:=fun e4=>by rcases hy with rfl|⟨rfl,ch,_⟩<;>omega
     obtain ⟨z',r,c2,w2,k2,e2,cb,c4⟩:=Y8 Xctx (G5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g a0 k) hs ⟨b0.live hc1.live,a2⟩ (by omega) rfl ax bh ea e1 e0 cs hc1.live bs cc hF;exact ih R k (op d a b) z' r S1 c2 w2 k2 e2 cb (fun w hw=>(c4 w hw).elim (fun e=>lI e.2) (bs w)) k0 (by omega) hc1 (b0.min hc1.live a2).2
  {rw[h0] at h;exact bN h}
lemma E8 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:J WS} {t:J XS} {S:I ℕ} (hs:F3 mz tm fm P k z v S) (ax:∀ w∈v,w.r=R w.tt) (d0:2≤v.length) (a2:t.map XS.w=v) (a1:∀ a∈t,Q3 tm fm S a) {k':ℕ} (hk:k'≤k) (d1:k'≤K) (cc:k6 R mz tm k' S) (cb:∀ q<k',¬ x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))) (hy:y=0\/(y=1/\v.length+1=k+1/\∀ u,∃ a∈t,∃ b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) (c4:∀ u,g1 v1 v2 u=false->∃ a∈t,∃ b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) {cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
  (ca:let c3:=fM tm fm
   y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0
    (H3 c3 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v t ret cur ws=true):False:=by
 have c:∀ q<k',¬ x9 Z0 mz tm q (C mz S):=fun q hq c5=>cb q hq (c5.mono le_rfl (R7 Set.subset_union_right));have a0:=Z7 k' R 0 S ⟨cc,c⟩ (gm R mz tm k' S);have b1:∀ e∈t,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a2▸mM he,rfl⟩,a1 e he⟩
 cases a0 with
 | stop hcard1 _ => have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 c0 bh hc1 =>
  obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have j:Bi Z0 d a b S S1:=c0.rel fun _ _ _ _=>U5 _ _ _;have cx:=C4 (y:=y) Xctx hs.rep.card ⟨j.live hc1.live,c⟩ hk j hc1.live b1 (by rcases hy with rfl|⟨rfl,bs,c1⟩;exact lI rfl;exact lR ⟨rfl,by omega,c1⟩);have ch:v.length=k+1-y->v.length=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈t,∃ b∈t,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun cs=>(by rcases hy with rfl|⟨rfl,bs,_⟩;exact ⟨by omega,c4⟩;omega)
  have cd:v.length<k+1-y->k+1-y=k+1:=fun cs=>by rcases hy with rfl|⟨rfl,bs,_⟩<;>omega
  obtain ⟨z',r,c2,w2,k2,cm,b2,b0⟩:=Y8 Xctx (G5 (fM tm fm) (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K k) hs ⟨j.live hc1.live,c⟩ (by omega) rfl a2 a1 cx ch cd c0 hc1.live (fun w hw=>lR (ax w hw)) bh ca;exact ba Xctx K R k (op d a b) z' r S1 c2 w2 k2 cm b2 (fun w hw=>(b0 w hw).elim (fun e=>lI e.2) (fun h=>lR (ax w h))) k0 (by omega) hc1 (j.min hc1.live c).2
theorem Z8 {R:ℕ->ℕ} (fx:∀ x,R x≤MAXR) (e4:MAXR≤15) (c3:∀ x y,R x≠0->R x=R y->x=y) {K:ℕ} : ∀ (a0 k lb z:ℕ) (v:J WS) (S:I ℕ) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O),
  let c:=fM tm fm
  K5 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k lb z v cur ws ret=true ->
  F3 mz tm fm P k z v S->(∀ w∈v,w.r=R w.tt) ->
  ∀ k'≤k,k'≤K->B7 R lb mz tm k' S ->
  (∀ q<k',¬ x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 have cc:∀ x,R x≤15:=fun x=>lTr (fx x) e4
 intro a0;induction a0 with
 | zero => intro _ _ _ _ _ _ _ _ _ h;exact bN h
 | succ a0 ih =>
  intro k lb z v S cur ws ret c h hs bh k' hk ex hl b2;have cd:K5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K (a0+1) k lb z v cur ws ret = st (E9 v) (fun n=>@rec (fun _=>O) (m8 c v cur ws ret fun xs=>B1 c 2 (Nat.succ k) n xs cur ws ret fun y v1 v2 c1 w1 => st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e => v8 c 2 (a7 (a3 tm) (a3 fm) P 1) lb FF (K5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k1) g e n v1 v2 z v xs (y9 c 2 (a7 (a3 tm) (a3 fm) P 1) 0 (H3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K k1) g e n v1 v2 z v xs ret) c1 w1) false (ble n 1)):=rfl;rw[cd,b8,P5] at h;cases h0:ble v.length 1
  · rw[h0] at h;have dm:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have b1:H7 Z0 mz tm k' S:=⟨hl.toZ0,fun q hq ef=>b2 q hq (ef.mono le_rfl (R7 Set.subset_union_right))⟩;have e0:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f cx=>hl.toZ0.cov cx.1 (c8 Xctx.htm (Xctx.hfm▸cx.2));obtain ⟨xs,eb,a1,b0⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) e0 (cur:=cur) (ws:=ws) (ret:=ret);rw[eb] at h;have cm:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,ea,c0,Pi0,a2,hj⟩:=H7.ks (fun _ h=>h) cm hl.toZ0 b1.2
    have d1:(xs.map (fun e=>e.w.tt)).Nodup:=by
      have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← a1,BZ];rfl)
      rw[this];exact hs.rep.1
    have ax:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,a1▸mM he,rfl⟩,b0 e he⟩;have c4:KS tm fm S (j+(k-k')) f0 ea c0 Pi0:=⟨a2.own,a2.fk,a2.fp,a2.s1,a2.s2,a2.fq,a2.s3,fun x hx=>lTr (a2.lab x hx) (Nat.le_add_right _ _)⟩;refine C1 c4 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) d1 (fun e he=>b9.of_XOk c4 (ax e he).1 (ax e he).2) (fun x hx=>by obtain ⟨w,ec,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,fa,rfl⟩:=mP1 (a1.symm▸ec);exact ⟨e,fa,rfl⟩) (fun y v1 v2 c1 w1 hy cs hF=>?_) h;simp only[b8] at hF;rcases dg cc c3 hl b2 with hlR|⟨k0,d,a,b,S1,rfl,ha,ff,ew,bs,ca⟩;{obtain ⟨c2,w2,eq⟩:=v7 (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 (k-1)) g (k-y) v.length v1 v2 z v xs c1 w1 _ hF;exact E8 Xctx hs bh dm a1 b0 hk ex hlR b2 hy cs eq}
    · obtain ⟨k,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;have fn:=C4 (y:=y) Xctx hs.rep.card b1 hk bs ca.toZ0 ax (by rcases hy with rfl|⟨rfl,d2,e3⟩;exact lI rfl;exact lR ⟨rfl,by omega,e3⟩);have f1:v.length=k+1-y->v.length=k+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun fc=>(by rcases hy with rfl|⟨rfl,d2,_⟩;exact ⟨by omega,cs⟩;omega)
      have ey:v.length<k+1-y->k+1-y=k+1:=fun fc=>by rcases hy with rfl|⟨rfl,d2,_⟩<;>omega
      have c5:R a≠R b:=fun e=>bs.1 (c3 a b ha e);have cb:hb FF (j8 (R a) (R b) d)=true:=du _ (z5 (by omega) (fx a) (by omega) (fx b) c5);obtain ⟨z',r,c2,w2,k2,f3,d0,ch⟩:=N5 Xctx (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g K a0 k) hs b1 (by omega) rfl a1 b0 fn f1 ey bs ca.toZ0 bh ha ff ew cb hF;have f2:R (op d a b)=0:=(by by_contra es;refine b2 k0 (by omega) (ca.toZ0.sol.mono le_rfl fun x hx=>?_);have hx':=bs.sub.2.2 hx;rcases fI1 hx' with rfl|hx';exact lI (lI es);exact lI (lR hx'));exact ih k (j8 (R a) (R b) d+1) z' r S1 c2 w2 k2 f3 d0 (fun w hw=>(ch w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,f2]) (bh w)) k0 (by omega) (by omega) ca (W9 bs b2)
  {rw[h0] at h;exact bN h}
lemma L7 {K H2 ph2 k lb z:ℕ} {v:J WS} {S:I ℕ} {k' cur:ℕ} {ws:J ℕ} {ret:ℕ->J ℕ->O}
   (c:let q:=fM tm fm
    M9 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K H2 ph2 k lb z v cur ws ret=true)
   (hs:F3 mz tm fm P k z v S) (hk:k'≤k) (a0:H7 Z0 mz tm k' S) :
   let q:=fM tm fm
   ∃ xs y v1 v2 c1 w1,2≤v.length/\xs.map XS.w=v/\(∀ a∈xs,Q3 tm fm S a) /\
    (y=0\/(y=1/\v.length+1=k+1/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) /\
    (∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\
    v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) lb H2
     (K5 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K K (k-1)) g (k-y) v.length v1 v2 z v xs
     (@rec (fun _=>ℕ->J ℕ->O) ret (y9 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 (H3 q (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K (k-1)) g (k-y) v.length v1 v2 z v xs ret) (beq ph2 1))
     c1 w1=true:=by
 intro q;unfold M9 at c;dsimp only at c;rw[b8,P5] at c;cases h0:ble v.length 1
 · rw[h0] at c;have bh:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have bs:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f b1=>a0.1.cov b1.1 (c8 Xctx.htm (Xctx.hfm▸b1.2));obtain ⟨xs,c3,r,ax⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) bs (cur:=cur) (ws:=ws) (ret:=ret);rw[c3] at c;have b0:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,c2,c0,Pi0,m,hj⟩:=H7.ks (fun _ h=>h) b0 a0.1 a0.2
   have b2:(xs.map (fun e=>e.w.tt)).Nodup:=by
    have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← r,BZ];rfl)
    rw[this];exact hs.rep.1
   have a2:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,r▸mM he,rfl⟩,ax e he⟩;have a1:KS tm fm S (j+(k-k')) f0 c2 c0 Pi0:=⟨m.own,m.fk,m.fp,m.s1,m.s2,m.fq,m.s3,fun x hx=>lTr (m.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact C1 a1 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) b2 (fun e he=>b9.of_XOk a1 (a2 e he).1 (a2 e he).2) (fun x hx=>by obtain ⟨w,c4,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,ca,rfl⟩:=mP1 (r.symm▸c4);exact ⟨e,ca,rfl⟩) (fun y v1 v2 c1 w1 hy c5 hF=>by simp only[b8] at hF;exact hno ⟨xs,y,v1,v2,c1,w1,bh,r,ax,hy,c5,hF⟩) c
 {rw[h0] at c;exact bN c}
lemma X9 {R:ℕ->ℕ} (fx:∀ x,R x≤MAXR) (gk:MAXR≤15) (b0:∀ x y,R x≠0->R x=R y->x=y) {K z:ℕ} {v:J WS} {S G:I ℕ} {M:J Shard} (hv:M≠[]) (ff:∀ k1∈p9,(∃ hG:G.Nonempty,k1=G.min' hG)->∃ p∈M,hb p.h1 k1=true/\beq p.ph2 1=true) (hz:∀ k1∈p9,∀ k2∈p9,k1<k2 -> (∃ hG:G.Nonempty,k1=G.min' hG/\∃ j1:(G.erase k1).Nonempty,k2=(G.erase k1).min' j1) -> ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true) (h:∀ p∈M,∃ cur ws ret,
     let c:=fM tm fm
     R9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h1 p.h2 p.ph2 z v cur ws ret=true)
   (hs:F3 mz tm fm P K z v S) (gc:∀ w∈v,w.r=R w.tt) (f1:∀ x∈S,R x≠0)
   {k':ℕ} (hk:k'≤K) (hr:B8 R mz tm k' S G)
   (fa:∀ q<k',¬ x9 Z0 mz tm q (C mz ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 set c:=fM tm fm;have ec:∀ x,R x≤15:=fun x=>lTr (fx x) gk;have hl:k6 Z0 mz tm k' S:=hr.toZ0;have ew:H7 Z0 mz tm k' S:=⟨hl,fun q hq h7=>fa q hq (h7.mono le_rfl (R7 Set.subset_union_right))⟩
 have un:∀ p∈M,∃ xs y v1 v2 c1 w1 ret,2≤v.length/\xs.map XS.w=v/\(∀ a∈xs,Q3 tm fm S a) /\ (y=0\/(y=1/\v.length+1=K+1/\∀ u,∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true)) /\ (∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true) /\ v8 (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) 0 p.h1
      (M9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g K p.h2 p.ph2 (K-1)) g (K-y) v.length v1 v2 z v xs ret c1 w1=true:=by
   intro p hp;obtain ⟨cur,ws,ret,cm⟩:=h p hp;unfold R9 at cm;dsimp only at cm;rw[b8,P5] at cm;cases h0:ble v.length 1
   · rw[h0] at cm;have g0:2≤v.length:=(by by_contra hc';rw[bT (by omega)] at h0;simp at h0);have jn:∀ t f,TF tm fm t f->∃ w∈S,x6 w t f:=fun t f j2=>hl.cov j2.1 (c8 Xctx.htm (Xctx.hfm▸j2.2));obtain ⟨xs,ju,ax,cd⟩:=v4 Xctx.hmz Xctx.htm Xctx.hfm Xctx.fx Xctx.fy hs.rep (fun w hw=>(hs.wok w hw).ws) jn (cur:=cur) (ws:=ws) (ret:=ret);rw[ju] at cm;have ht:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>c8 Xctx.htm (Xctx.hfm▸hf);obtain ⟨j,f0,jt,c0,Pi0,e3,hj⟩:=H7.ks (fun _ h=>h) ht hl ew.2
     have je:(xs.map (fun e=>e.w.tt)).Nodup:=by
      have:xs.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← ax,BZ];rfl)
      rw[this];exact hs.rep.1
     have ea:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,cd e he⟩;have f3:KS tm fm S (j+(K-k')) f0 jt c0 Pi0:=⟨e3.own,e3.fk,e3.fp,e3.s1,e3.s2,e3.fq,e3.s3,fun x hx=>lTr (e3.lab x hx) (Nat.le_add_right _ _)⟩;by_contra hno;exact C1 f3 Xctx.fx Xctx.fy (by have:=hs.rep.card;omega) je (fun e he=>b9.of_XOk f3 (ea e he).1 (ea e he).2) (fun x hx=>by obtain ⟨w,jv,rfl⟩:=hs.rep.mem.1 hx;obtain ⟨e,kc,rfl⟩:=mP1 (ax.symm▸jv);exact ⟨e,kc,rfl⟩) (fun y v1 v2 c1 w1 hy h6 hF=>by simp only[b8] at hF;exact hno ⟨xs,y,v1,v2,c1,w1,ret,g0,ax,cd,hy,h6,hF⟩) cm
   {rw[h0] at cm;exact bN cm}
 by_cases js:G=∅
 · cases hr.toR js with
   | stop =>
     have ⟨p0,jw⟩:∃ p,p∈M:=(by cases M with|nil=>exact absurd rfl hv|cons p _=>exact ⟨p,by simp⟩);obtain ⟨_,_,_,_,_,_,_,g0,_,_,_,_,_⟩:=un p0 jw;have h1:({tm}:I ℕ).card=1:=(by simp)
     have:=hs.rep.card;omega
   | @bi k0 d a b U _ kf _ => rcases kf with ha0|hb0;exact f1 a (by simp) ha0;exact f1 b (by simp) hb0
 · have hG:G.Nonempty:=Finset.nonempty_iff_ne_empty.2 js;obtain ⟨k0,d1,a1,b1,S1,rfl,jq,ke,fc,e0,bh⟩:=T2 ec b0 hr fa hG;obtain ⟨K,rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have jd:R a1≠R b1:=fun e=>e0.1 (b0 a1 b1 jq e);have cx:j8 (R a1) (R b1) d1∈p9:=z5 (by omega) (fx a1) (by omega) (fx b1) jd;have jm:R (op d1 a1 b1)=0:=(by by_contra hd;refine fa k0 (by omega) (bh.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (e0.sub.2.2 hx) with rfl|hx';exact lI (lI hd);exact lI (lR hx'));have cs:=W9 e0 fa;have c5:H7 Z0 mz tm k0 S1:=⟨bh.toZ0,fun q hq h7=>cs q hq (h7.mono le_rfl (R7 Set.subset_union_right))⟩
   have step1:∀ p∈M,hb p.h1 (j8 (R a1) (R b1) d1)=true -> ∃ z1 r1 c1 w1 ret1,M9 c (fM tm fm) 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K (j8 (R a1) (R b1) d1+1) z1 r1 c1 w1 ret1=true /\
       F3 mz tm fm P K z1 r1 S1/\∀ w∈r1,w.r=R w.tt:=by
     intro p hp d0;obtain ⟨xs,y,v1,v2,c1,w1,ret,_,ax,cd,h4,h6,ha⟩:=un p hp;have ea:∀ e∈xs,e.w.tt∈S/\Q3 tm fm S e:=fun e he=>⟨hs.rep.mem.2 ⟨e.w,ax▸mM he,rfl⟩,cd e he⟩;have kg:=C4 (y:=y) Xctx hs.rep.card ew hk e0 bh.toZ0 ea (by rcases h4 with rfl|⟨rfl,es,f2⟩;exact lI rfl;exact lR ⟨rfl,by omega,f2⟩);have jy:v.length=K+1-y->v.length=K+1/\∀ u,g1 v1 v2 u=false->∃ a∈xs,∃ b∈xs,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun hu=>(by rcases h4 with rfl|⟨rfl,es,_⟩;exact ⟨by omega,h6⟩;omega)
     have jx:v.length<K+1-y->K+1-y=K+1:=fun hu=>by rcases h4 with rfl|⟨rfl,es,_⟩<;>omega
     obtain ⟨z1,r1,c2,w2,k2,kb,a0,hm⟩:=N5 Xctx (S3 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) p.h2 p.ph2 K) hs ew (by omega) rfl ax cd kg jy jx e0 bh.toZ0 gc jq ke (Nat.zero_le _) d0 ha;exact ⟨z1,r1,c2,w2,k2,kb,a0,fun w hw=>(hm w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,jm]) (gc w)⟩
   by_cases gs:G.erase (G.min' hG)=∅;{obtain ⟨p,h8,d0,ey⟩:=ff _ cx ⟨hG,fc⟩;obtain ⟨z1,r1,c1,w1,ret1,eq,a0,cb⟩:=step1 p h8 d0;obtain ⟨xs1,y1,v1',v2',c2,w2,hn,ca,bs,cc,ef,c4⟩:=L7 Xctx eq a0 (by omega) c5;obtain ⟨c3,w3,fr⟩:=v7 (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K+1) (K+1) (K-1)) g (K-y1) r1.length v1' v2' z1 r1 xs1 c2 w2 _ c4;rw[ey] at fr;exact E8 Xctx a0 cb hn ca bs (by omega) (by omega) (bh.toR gs) cs cc ef fr}
   · have fn:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 gs;obtain ⟨k1,d2,a2,b2,S2,rfl,jp,kd,jz,dm,eb⟩:=T2 ec b0 bh cs fn;have e4:j8 (R a1) (R b1) d1<j8 (R a2) (R b2) d2:=(by have ft:=Finset.min'_mem _ fn;rw[CK] at ft;have:=min'_le G _ ft.2;omega);have j4:R a2≠R b2:=fun e=>dm.1 (b0 a2 b2 jp e);have ex:j8 (R a2) (R b2) d2∈p9:=z5 (by omega) (fx a2) (by omega) (fx b2) j4;obtain ⟨K',rfl⟩:∃ m,K=m+1:=⟨K-1,by omega⟩;have jk:R (op d2 a2 b2)=0:=(by by_contra hd;refine cs k1 (by omega) (eb.toZ0.sol.mono le_rfl fun x hx=>?_);rcases fI1 (dm.sub.2.2 hx) with rfl|hx';exact lI (lI hd);exact lI (lR hx'));have jf:=W9 dm cs;have jg:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' fn),j8 (R a2) (R b2) d2+1≤g:=fun g hg=>(by rw[CK] at hg;have:=min'_le _ g hg.2;omega);have ch:∃ hG:G.Nonempty,j8 (R a1) (R b1) d1=G.min' hG /\ ∃ j1:(G.erase (j8 (R a1) (R b1) d1)).Nonempty,j8 (R a2) (R b2) d2=(G.erase (j8 (R a1) (R b1) d1)).min' j1:=⟨hG,fc,fc▸fn,by rw[jz];congr 1;exact congrArg G.erase fc.symm⟩;obtain ⟨p,h8,d0,ey⟩:=hz _ cx _ ex e4 ch;obtain ⟨z1,r1,c1,w1,ret1,eq,a0,cb⟩:=step1 p h8 d0;obtain ⟨xs1,y1,v1',v2',c2,w2,_,ca,bs,cc,ef,c4⟩:=L7 Xctx eq a0 (by omega) c5;have h5:∀ e∈xs1,e.w.tt∈S1/\Q3 tm fm S1 e:=fun e he=>⟨a0.rep.mem.2 ⟨e.w,ca▸mM he,rfl⟩,bs e he⟩;have jr:=C4 (k:=K'+1) (y:=y1) Xctx a0.rep.card c5 (by omega) dm eb.toZ0 h5 (by rcases cc with rfl|⟨rfl,es,f2⟩;exact lI rfl;exact lR ⟨rfl,by omega,f2⟩);have jj:r1.length=K'+1-y1->r1.length=K'+1/\∀ u,g1 v1' v2' u=false->∃ a∈xs1,∃ b∈xs1,a.w.tt≠b.w.tt/\a.w.tt≠u/\b.w.tt≠u/\v9 a b=true:=fun hu=>(by rcases cc with rfl|⟨rfl,es,_⟩;exact ⟨by omega,ef⟩;omega)
     have jh:r1.length<K'+1-y1->K'+1-y1=K'+1:=fun hu=>by rcases cc with rfl|⟨rfl,es,_⟩<;>omega
     obtain ⟨z2,r2,c3,w3,k3,ka,j3,hh⟩:=N5 Xctx (A5 c c 2 (a7 (a3 tm) (a3 fm) P 1) g (K'+2) (K'+2) K') a0 c5 (by omega) rfl ca bs jr jj jh dm eb.toZ0 cb jp kd (by omega) ey c4;exact Z8 Xctx fx gk b0 (K'+2) K' (j8 (R a2) (R b2) d2+1) z2 r2 S2 c3 w3 k3 ka j3 (fun w hw=>(hh w hw).elim (fun ⟨e1,e2⟩=>by rw[e1,e2,jk]) (cb w)) k1 (by omega) (by omega) (eb.toLiveL jg) jf
end SoundSearch
lemma E5 (L:J ℕ) (m s k:ℕ):m3 L m s k=0\/(k≤m3 L m s k/\m3 L m s k<k+L.length):=by
 induction L generalizing k with
 | nil => simp[m3]
 | cons w ws ih => unfold m3;cases beq (land w m) s;{simp only[AG,CC];rcases ih (k+1) with h|⟨h1,h2⟩;{exact lI h};{exact lR ⟨by omega,by omega⟩}};{simp only[AH,CC];exact lR ⟨le_rfl,by omega⟩}
lemma aw (L:J ℕ) (m:ℕ):∀ {s s' k:ℕ},1≤k->m3 L m s k≠0->m3 L m s k=m3 L m s' k->s=s':=by
 induction L with
 | nil => intro s s' k _ h1;simp[m3] at h1
 | cons w ws ih =>
  intro s s' k q h1 c;unfold m3 at h1 c;cases j:beq (land w m) s<;>cases h:beq (land w m) s'<;>simp only[j,h,AH,AG] at h1 c
  {exact ih (by omega) h1 c};{rcases E5 ws m s (k+1) with e|⟨hb,_⟩;exact absurd e h1;omega};{rcases E5 ws m s' (k+1) with e|⟨hb,_⟩;rw[c] at h1;exact absurd e h1;omega};{exact (qE j).symm.trans (qE h)}
lemma au (L:J ℕ) (m s:ℕ):∀ {k:ℕ},1≤k->(∃ w∈L,w&&&m=s)->m3 L m s k≠0:=by
 induction L with
 | nil => rintro k _ ⟨w,h,_⟩;simp at h
 | cons w ws ih => intro k hk ⟨w',hw',c⟩;unfold m3;cases e:beq (land w m) s;{simp only[AG];refine ih (by omega) ⟨w',?_,c⟩;rcases mC1 hw' with rfl|hw';{rw[nl,c,AS] at e;simp at e};{exact hw'}};{simp only[AH];omega}
lemma av (L:J ℕ) (m s:ℕ):∀ {k:ℕ},m3 L m s k≠0->∃ w∈L,w&&&m=s:=by
 induction L with
 | nil => intro k h;simp[m3] at h
 | cons w ws ih =>
  intro k h;unfold m3 at h;cases e:beq (land w m) s<;>simp only[e,AH,AG] at h
  {obtain ⟨w',c,j⟩:=ih h;exact ⟨w',by simp[c],j⟩};{exact ⟨w,by simp,qE e⟩}
lemma db:rankP.length=MAXR:=by decide
lemma Y7:∀ x,x∈rankP ↔ x∈rawP:=by have h1:∀ x∈rankP,x∈rawP:=(by decide);have h2:∀ x∈rawP,x∈rankP:=(by decide);exact fun x=>⟨h1 x,h2 x⟩
lemma eh (m s:ℕ):T6 m s≤MAXR:=by rcases E5 rankP m s 1 with h|⟨_,h⟩;{change T6 m s=0 at h;omega};{have c:rankP.length=MAXR:=db;change T6 m s<1+rankP.length at h;omega}
lemma dq (m x y:ℕ) (c:T6 m x≠0) (e:T6 m x=T6 m y):x=y:=aw rankP m (by omega) c e
lemma ar (m s:ℕ):T6 m s≠0 ↔ ∃ w∈rawP,w&&&m=s:=by constructor;{intro h;obtain ⟨w,c,e⟩:=av rankP m s h;exact ⟨w,(Y7 w).1 c,e⟩};{rintro ⟨w,c,e⟩;exact au rankP m s (by omega) ⟨w,(Y7 w).2 c,e⟩}
lemma em {tm fm:ℕ} (c:tm<2^NCELLS) (e:fm<2^NCELLS) (P:J ℕ) (mz s:ℕ) :
   ga tm fm P (dc (a3 tm) (a3 fm) (a7 (a3 tm) (a3 fm) P 1) mz fm s):=by
 refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
 · change er P.length (n5 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1));rw[H4]
   exact cu fun j _=>by cases (_||_)<;>simp[x2]
 {intro j m h;change (n5 (a4 (a3 tm) s) (a4 (a3 fm) (xor fm (land s fm))) (a7 (a3 tm) (a3 fm) P 1)).testBit (4*j)=true at h;rw[H4,y8 m,AF] at h;rcases h with h1|h2;{rw[n6 c] at h1;exact lI h1};{change beq (land (a4 (a3 fm) (fm^^^(s&&&fm))) (a4 (a3 fm) (P.getD j 0))) 0=true at h2;rw[t5 e] at h2;exact lR h2}}
lemma cn (o w:WS) (t:J WS) :
  H6 o (w :: t)=bif ble w.tt o.tt then (bif beq o.tt w.tt then w :: t else o :: w :: t) else w :: H6 o t:=by
 change @rec (fun _=>J WS) (w :: H6 o t) (@rec (fun _=>J WS) (o :: w :: t) (w :: t) (beq o.tt w.tt)) (ble w.tt o.tt)=_;cases ble w.tt o.tt<;>cases beq o.tt w.tt<;>rfl
def gw (v:J WS):Prop:=v.Pairwise (fun a b=>b.tt<a.tt)
lemma ck {o:WS} {v:J WS} (c:gw v):gw (H6 o v)/\(∀ w∈H6 o v,w=o\/w∈v) /\
  (∃ w∈H6 o v,w.tt=o.tt)/\∀ w∈v,w∈H6 o v:=by
 induction v with
 | nil => exact ⟨List.pairwise_singleton _ _,by simp[H6],⟨o,by simp[H6],rfl⟩,by simp⟩
 | cons x t ih =>
  have j:=List.pairwise_cons.1 c;obtain ⟨i1,i2,i3,i4⟩:=ih j.2;rw[cn]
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
lemma dk (c j:J ℕ) (Pc:J J0) (mz tm fm:ℕ) (L:J ℕ) : gw (X6 c j Pc mz tm fm L) /\ (∀ w∈X6 c j Pc mz tm fm L,∃ x∈L,w=dc c j Pc mz fm (x&&&mz)) /\
  ∀ x∈L,(x&&&mz)&&&tm≠0->(x&&&mz)&&&fm≠fm->∃ w∈X6 c j Pc mz tm fm L,w.tt=x&&&mz:=by
 induction L with
 | nil => exact ⟨List.Pairwise.nil,by simp[X6],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:X6 c j Pc mz tm fm (y :: L) = bif beq (land (land y mz) tm) 0 then X6 c j Pc mz tm fm L else bif beq (land (land y mz) fm) fm then X6 c j Pc mz tm fm L
    else H6 (dc c j Pc mz fm (land y mz)) (X6 c j Pc mz tm fm L):=by
   change @rec (fun _=>J WS)
    (@rec (fun _=>J WS) (H6 _ _) _ (beq (land (land y mz) fm) fm))
    _ (beq (land (land y mz) tm) 0)=_
   cases beq (land (land y mz) tm) 0<;>cases beq (land (land y mz) fm) fm<;>rfl
  have old:∀ w∈X6 c j Pc mz tm fm L,∃ x∈y :: L,w=dc c j Pc mz fm (x&&&mz):=fun w m=>(by obtain ⟨x,hx,e'⟩:=i2 w m;exact ⟨x,by simp[hx],e'⟩);rw[e]
  cases h1:beq (land (land y mz) tm) 0 with
  | true => refine ⟨i1,old,fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE h1) h2};{exact i3 x hx h2 h3}
  | false =>
   cases q:beq (land (land y mz) fm) fm with
   | true => refine ⟨i1,old,fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact absurd (qE q) h3};{exact i3 x hx h2 h3}
   | false => obtain ⟨t,r,j3,j4⟩:=ck (o:=dc c j Pc mz fm (land y mz)) i1;refine ⟨t,fun w m=>(r w m).elim (fun h=>⟨y,by simp,h⟩) (old w),fun x hx h2 h3=>?_⟩;rcases mC1 hx with rfl|hx;{exact j3};{obtain ⟨w,m,e'⟩:=i3 x hx h2 h3;exact ⟨w,j4 w m,e'⟩}
lemma H7.no_domCst_self {mz tm fm:ℕ} (m:tm=T&&&mz) (q:fm=mz^^^tm) (fz:tm≠0) (b0:tm≠mz) : ∀ {k:ℕ} {S:I ℕ},(∀ y∈S,y&&&mz=y)->H7 Z0 mz tm k S ->
   ∀ x∈S,x&&&tm≠0/\x&&&fm≠fm:=by
 have e:tm&&&mz=tm:=(by rw[m,AQ,AR]);have j:fm&&&mz=fm:=(by apply tE;intro i;rw[q,m,AA,AC,AA];cases mz.testBit i<;>cases T.testBit i<;>rfl)
 intro k S c ⟨hl,hm⟩
 induction hl with
 | stop =>
  intro x hx;rw[Finset.mem_singleton] at hx;rw[hx];refine ⟨by rwa[AR],fun h1=>b0 ?_⟩;have a1:tm&&&fm=0:=(by apply tE;intro i;rw[q,m,AA,AA,AC,AA,AD];cases mz.testBit i<;>cases T.testBit i<;>rfl)
  rw[a1] at h1;apply tE;intro i;have h0:=congrArg (fun v=>v.testBit i) h1.symm;rw[q,m,AC,AA,AD] at h0;rw[m,AA];revert h0;cases mz.testBit i<;>cases T.testBit i<;>decide
 | @bi k d a b U ax a2 hl ih => have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨ax,U,rfl,rfl,a2⟩;have a0:∀ y∈insert (op d a b) U,y&&&mz=y:=fun y hy=>(by rcases fI1 hy with rfl|hy;{rw[G8,c a (by simp),c b (by simp)]};{exact c y (by simp[hy])});have h:∀ z,(z=a\/z=b)->¬ m7 tm fm mz z:=(by intro z hz t;have r:∃ u∈C mz ((insert a (insert b U):I ℕ):Set ℕ),V0 tm fm u (op d a b):=(by have w:C mz (Im mz (insert a (insert b U))) ⊆ C mz ((insert a (insert b U):I ℕ):Set ℕ):=(by rintro u (⟨y,hy,rfl⟩|hu);{refine lI ?_;rw[mem_coe] at hy ⊢;change y&&&mz∈insert a (insert b U);rw[c y hy];exact hy};{exact lR hu});rcases hz with hza|hzb;{rw[hza] at t;obtain ⟨u,hu,hd⟩:=k5 (S:=insert a (insert b U)) (b:=b) d m q (Nat.and_self mz) t (by simp);rw[e,j,G8,c a (by simp),c b (by simp)] at hd;exact ⟨u,w hu,hd⟩};{rw[hzb] at t;obtain ⟨u,hu,hd⟩:=k5 (S:=insert a (insert b U)) (b:=a) d m q (Nat.and_self mz) t (by simp);rw[r9,e,j,G8,c a (by simp),c b (by simp)] at hd;exact ⟨u,w hu,hd⟩});obtain ⟨u,hu,hd⟩:=r;exact hb.no_dom m q c hl hm hu hd);intro x hx;rcases fI1 hx with hxa|hx;{rw[hxa];exact ⟨fun h0=>h a (lI rfl) (lI (e.symm▸h0)),fun h1=>h a (lI rfl) (lR (j.symm▸h1))⟩};{rcases fI1 hx with hxb|hx;{rw[hxb];exact ⟨fun h0=>h b (lR rfl) (lI (e.symm▸h0)),fun h1=>h b (lR rfl) (lR (j.symm▸h1))⟩};{exact ih a0 (hb.min hl hm).2 x (by simp[hx])}}
lemma ad {L:J ℕ} {mz tm:ℕ} (h:E6 L mz tm=false):∀ w∈L,w&&&mz≠tm:=by
 induction L with
 | nil => simp
 | cons a t ih => change (@rec (fun _=>O) (E6 t mz tm) true (beq (land a mz) tm))=false at h;rw[bR] at h;intro w hw;rcases mC1 hw with rfl|hw;{intro c;rw[nl,c,AS] at h;simp at h};{refine ih ?_ w hw;revert h;cases beq (land a mz) tm<;>simp}
lemma bp {L:J ℕ} {mz tm:ℕ} (h:E6 L mz tm=true):∃ w∈L,w&&&mz=tm:=by
 induction L with
 | nil => simp[E6] at h
 | cons a t ih => change (@rec (fun _=>O) (E6 t mz tm) true (beq (land a mz) tm))=true at h;rw[bR] at h;cases c:beq (land a mz) tm;{rw[c,AG] at h;obtain ⟨w,e,j⟩:=ih h;exact ⟨w,by simp[e],j⟩};{exact ⟨a,by simp,qE c⟩}
def WZ (m:ℕ):Set ℕ:=(fun w=>w&&&m) '' {w|w∈rawP}
def Imp (T:ℕ) (m L:ℕ):Prop:=T&&&m≠0/\T&&&m≠m/\∀ q<L,¬ x9 Z0 m (T&&&m) q (C m (WZ m))
lemma x9.project {m n tg q:ℕ} {S:Set ℕ} (c:n&&&m=n) (h:x9 Z0 m tg q (C m S)) :
  x9 Z0 n (tg&&&n) q (C n ((fun x=>x&&&n) '' S)):=by
 have sub_C_img:∀ {A:Set ℕ} {x:ℕ},x∈C m A->x&&&n∈C n ((fun y=>y&&&n) '' A):=(by intro A x hx;rcases hx with hx|(rfl|rfl);{exact lI ⟨x,hx,rfl⟩};{simp[C]};{rw[Nat.and_comm,c];simp[C]})
 have aux:∀ {q:ℕ} {U:Set ℕ},x9 Z0 m tg q U->x9 Z0 n (tg&&&n) q ((fun x=>x&&&n) '' U):=by
  intro q U e;induction e with
  | done h => exact .done ⟨tg,h,rfl⟩
  | @bi q U d a b j hb _ _ ih => refine .bi (d:=d) ⟨a,j,rfl⟩ ⟨b,hb,rfl⟩ (U5 _ _ _) (ih.mono le_rfl ?_);rintro y ⟨x,hx,rfl⟩;rcases Set.mem_insert_iff.1 hx with rfl|hx;{dsimp only;rw[G8];exact lI rfl};{exact lR ⟨x,hx,rfl⟩}
 exact (aux h).mono le_rfl (by rintro y ⟨x,hx,rfl⟩;exact sub_C_img hx)
lemma imp_inherit {m m' L:ℕ} (c:m'&&&m=m') (h0:T&&&m≠0) (h1:T&&&m≠m) (t:Imp T m' L):Imp T m L:=by refine ⟨h0,h1,fun q r j=>?_⟩;have h:=j.project c;have z:(T&&&m)&&&m'=T&&&m':=(by rw[AQ,Nat.and_comm m m',c]);have v:(fun x=>x&&&m') '' WZ m=WZ m':=(by ext y;simp only[Set.mem_image,WZ,Set.mem_ofPred_eq];constructor;{rintro ⟨_,⟨w,e,rfl⟩,rfl⟩;exact ⟨w,e,by rw[AQ,Nat.and_comm m m',c]⟩};{rintro ⟨w,e,rfl⟩;exact ⟨w&&&m,⟨w,e,rfl⟩,by rw[AQ,Nat.and_comm m m',c]⟩});rw[z,v] at h;exact t.2.2 q r h
lemma U4 (g K:ℕ) (xs:J XS) : ∀ n z (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O),(∀ v a0,e6 (h v a0)) ->
    e6 (g7 g K xs n z h):=by
 induction xs with
 | nil =>
  intro n z h hh cur ws ret j;change @rec (fun _=>O) (ret cur ws) (h z [] cur ws ret) (ble 2 n)=true at j;cases hb:ble 2 n<;>simp only[hb] at j
  {exact ⟨cur,ws,j⟩};{exact hh z [] cur ws ret j}
 | cons e t ih =>
  intro n z h hh cur ws ret j
  have q:∀ c w,(@rec (fun _=>O) (ret c w) (g7 g K t n z h c w ret) (beq e.x 0))=true->∃ c' w',ret c' w'=true:=fun c w h1=>by
    cases hx:beq e.x 0<;>simp only[hx] at h1
    {exact ⟨c,w,h1⟩};{exact ih n z h hh c w ret h1}
  have m:g7 g K (e :: t) n z h cur ws ret = x5 e g K n z (g7 g K t) h (fun c w=>@rec (fun _=>O) (ret c w) (g7 g K t n z h c w ret) (beq e.x 0)) cur ws:=rfl;rw[m] at j;unfold x5 at j;cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at j
  {exact q cur ws j}
  · cases h2:beq (land (Nat.sub z e.w.c) g) g<;>simp only[h2] at j
    {exact q cur ws j};{obtain ⟨c1,w1,h3⟩:=ih (Nat.succ n) _ (fun v r=>h v (e.w :: r)) (fun v r=>hh v (e.w :: r)) cur ws _ j;exact q c1 w1 h3}
lemma R4 {tm fm g K:ℕ} {P:J ℕ} (hg:g=pk P.length (fun _=>8)) : ∀ (xs:J XS) (n:ℕ) (b:ℕ->ℕ) (m:J WS) (h:ℕ->J WS->ℕ->J ℕ->(ℕ->J ℕ->O)->O) (_:∀ z0 m,e6 (h z0 m)) (cur:ℕ) (ws:J ℕ) (ret:ℕ->J ℕ->O), (∀ e∈xs,ga tm fm P e.w)->(∀ j<P.length,b j≤7) -> g7 g K xs n (pk P.length (fun j=>8+b j-cnt m j)) h cur ws ret=true -> ∀ r:J WS,r.Sublist (xs.map XS.w)->(∀ e∈xs,e.x≠0->e.w∈r) -> (xs.map (fun e=>e.w.tt)).Nodup->2≤n+r.length->n+r.length≤K+1 -> (∀ j<P.length,cnt m j+cnt r j≤b j) ->
   ∃ c1 z k1,h (pk P.length (fun j=>8+b j-(cnt m j+cnt r j))) r c1 z k1=true:=by
 intro xs;induction xs with
 | nil => intro n b m h _ cur ws ret _ _ v r hr _ _ h2 _ _;rcases List.sublist_nil.1 hr with rfl;change @rec (fun _=>O) (ret cur ws) (h _ [] cur ws ret) (ble 2 n)=true at v;rw[bT (by simpa using h2)] at v;exact ⟨cur,ws,ret,by simpa[cnt] using v⟩
 | cons e t ih =>
  intro n b m h c2 cur ws ret b1 hb v r hr a2 a1 h2 hK q;rw[BM,BU] at a1;have cc:=b1 e (by simp);have c5:∀ u∈t,ga tm fm P u.w:=fun u hu=>b1 u (by simp[hu]);have bs:g7 g K (e :: t) n (pk P.length (fun j=>8+b j-cnt m j)) h cur ws ret = x5 e g K n (pk P.length (fun j=>8+b j-cnt m j)) (g7 g K t) h (fun c w=>@rec (fun _=>O) (ret c w) (g7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c w ret) (beq e.x 0)) cur ws:=rfl;rw[bs] at v;unfold x5 at v
  cases hr with
  | cons _ hr' =>
   have a0:e.w∉r:=fun hm=>(by obtain ⟨u,hu,cm⟩:=mP1 (hr'.subset hm);exact a1.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt cm⟩));have ca:e.x=0:=(by by_contra cd;exact a0 (a2 e (by simp) cd))
   have c0:∃ c1 z,g7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c1 z ret=true:=by
    have c3:∀ c w,(@rec (fun _=>O) (ret c w) (g7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c w ret) (beq e.x 0))=true->∃ c1 z,g7 g K t n (pk P.length (fun j=>8+b j-cnt m j)) h c1 z ret=true:=fun c w h1=>by rw[ca] at h1;exact ⟨c,w,h1⟩
    cases h1:ble (Nat.succ n) (Nat.succ K)<;>simp only[h1,b8] at v
    {exact c3 cur ws v}
    · cases cx:beq (land (Nat.sub (pk P.length (fun j=>8+b j-cnt m j)) e.w.c) g) g<;>simp only[cx] at v
      {exact c3 cur ws v};{obtain ⟨c1,z,h3⟩:=U4 g K t (Nat.succ n) _ (fun z0 r=>h z0 (e.w :: r)) (fun z0 r=>c2 z0 (e.w :: r)) cur ws _ v;exact c3 c1 z h3}
   obtain ⟨c1,z,b0⟩:=c0;exact ih n b m h c2 c1 z ret c5 hb b0 r hr' (fun u hu bh=>a2 u (by simp[hu]) bh) a1.2 h2 hK q
  | cons_cons _ hr' =>
   rename_i r';rw[bT (by simp at hK;omega),b8] at v
   have ax:Nat.sub (pk P.length (fun j=>8+b j-cnt m j)) e.w.c=pk P.length (fun j=>8+b j-cnt (e.w :: m) j):=by
    change pk P.length (fun j=>8+b j-cnt m j)-e.w.c=_;rw[bk cc,V8 (fun j hj=>by have hc:=q j hj;simp only[r6] at hc;omega)]
    exact A2 fun j hj=>by have hc:=q j hj;simp only[r6] at hc ⊢;omega
   have ch:beq (land (pk P.length (fun j=>8+b j-cnt (e.w :: m) j)) g) g=true:=(by rw[nl,AT,hg,J8 (fun j hj=>by have:=hb j hj;omega)];intro j hj;have hc:=q j hj;simp only[r6] at hc ⊢;omega);rw[ax,ch] at v;have c4:∀ u∈t,u.x≠0->u.w∈r':=fun u hu bh=>(by rcases mC1 (a2 u (by simp[hu]) bh) with cs|hm;{exfalso;exact a1.1 (List.mem_map.2 ⟨u,hu,congrArg WS.tt cs⟩)};{exact hm})
   obtain ⟨c1,z,k1,b2⟩:=ih (Nat.succ n) b (e.w :: m) (fun z0 r=>h z0 (e.w :: r)) (fun z0 r=>c2 z0 (e.w :: r)) cur ws _ c5 hb v r' hr' c4 a1.2
    (by simp at h2;omega) (by simp at hK;omega) (fun j hj=>by have hc:=q j hj;simp only[r6] at hc ⊢;omega)
   have cb:pk P.length (fun j=>8+b j-(cnt (e.w :: m) j+cnt r' j))=pk P.length (fun j=>8+b j-(cnt m j+cnt (e.w :: r') j)):=A2 fun j _=>by simp only[r6];omega
   rw[cb] at b2;exact ⟨c1,z,k1,b2⟩
lemma G6 (x k:ℕ):hb x k=x.testBit k:=by
 unfold hb;change ((x>>>k)&&&1==1)=x.testBit k;rw[AZ,AX,AY]
 cases h:(x/2^k) %2 with
 | zero => rfl
 | succ m => have e:(x/2^k) %2<2:=mod_lt _ (by decide);have c:m=0:=(by omega);rw[c];rfl
lemma dt {c e:ℕ}:∀ {M:J Shard},hb (Y9 c M) e=true ->
  ∃ p∈M,hb p.h1 c=true/\hb p.h2 e=true:=by
 intro M;induction M with
 | nil => intro h;rw[Y9,G6,AD] at h;simp at h
 | cons p ps ih =>
  intro h;change hb (@rec (fun _=>ℕ) (Y9 c ps) (lor p.h2 (Y9 c ps)) (hb p.h1 c)) e=true at h
  cases h1:hb p.h1 c with
  | false => rw[h1] at h;obtain ⟨q,m,j⟩:=ih h;exact ⟨q,by simp[m],j⟩
  | true => rw[h1] at h;rw[G6] at h;change (p.h2|||Y9 c ps).testBit e=true at h;rw[AB,AF,← G6,← G6] at h;rcases h with r|hps;exact ⟨p,by simp,h1,r⟩;obtain ⟨q,m,j⟩:=ih hps;exact ⟨q,by simp[m],j⟩
theorem imp_of_chk {Q:J (ℕ×ℕ)} {mz K:ℕ} {M:J Shard} (hmz:mz<2^NCELLS) (_hK31:K≤31) (fx:(a5 (T&&&mz)).length≤24) (fy:(a5 (mz^^^(T&&&mz))).length≤GC) (cm:∀ e∈Q,e.1&&&mz=e.1/\K-e.2≤7) (eq:∀ e∈Q,Imp T e.1 e.2) (hM:mFull M=true) (ft:∀ p∈M,chk T Q mz K p.h1 p.h2 p.ph2 p.orc=true) :
  Imp T mz (K+1):=by
 classical
 have es:M≠[]:=(by rintro rfl;exact absurd hM (by decide));have ⟨p0,jv⟩:∃ p,p∈M:=(by cases M with|nil=>exact absurd rfl es|cons p _=>exact ⟨p,by simp⟩);set tm:=T&&&mz;set fm:=mz^^^tm;have a0:=ft p0 jv;unfold chk chkK at a0;simp only[bR] at a0;have fz:tm≠0:=(by intro e;change T&&&mz=0 at e;rw[nl,e,AS] at a0;simp at a0);have dm:tm≠mz:=(by intro e;change T&&&mz=mz at e;rw[nl,y3 fz,AG,e,AS] at a0;simp at a0);have fr:∀ w∈rawP,w&&&mz≠tm:=(by rw[nl,y3 fz,y3 dm,AG,AG] at a0;refine ad ?_;revert a0;cases E6 rawP mz (T&&&mz)<;>simp)
 refine ⟨fz,dm,fun q hq j2=>?_⟩;obtain ⟨k',kc,jm,b1,cc⟩:=j2.live;have je:k'≤K:=(by omega);have d0:∃ r,x9 Z0 mz tm r (C mz (WZ mz)):=⟨k',cc.sol.mono le_rfl b1⟩;obtain ⟨k0,cs,ec,ax⟩:∃ k0≤K,x9 Z0 mz tm k0 (C mz (WZ mz))/\∀ r<k0,¬ x9 Z0 mz tm r (C mz (WZ mz)):=⟨Nat.find d0,lTr (Nat.find_min' d0 (cc.sol.mono le_rfl b1)) je,Nat.find_spec d0,fun r hr=>Nat.find_min d0 hr⟩;obtain ⟨k1,ff,S0,bs,c0⟩:=ec.live;have fc:k0=k1:=(by by_contra h5;exact ax k1 (by omega) (c0.sol.mono le_rfl bs));subst fc
 have b0:∀ r<k0,¬ x9 Z0 mz tm r (C mz S0):=fun r hr gs =>
  ax r hr (gs.mono le_rfl (by rintro x (hx|hx);exact bs hx;exact lR hx))
 have b2:∀ x∈S0,x&&&mz=x:=fun x hx=>(by rcases bs hx with ⟨w,_,rfl⟩|(rfl|rfl);rw[AQ,AR];simp;rw[AR]);have hh:tm&&&mz=tm:=(by change (T&&&mz)&&&mz=T&&&mz;rw[AQ,AR]);have ea:=H7.proper hh fz dm b2 ⟨c0,b0⟩;have a1:(S0:Set ℕ) ⊆ WZ mz:=fun x hx=>(by rcases bs hx with hw|(rfl|rfl);exact hw;exact absurd hx ea.1;exact absurd hx ea.2);obtain ⟨G0,j4⟩:=c0.toG (R:=T6 mz);simp only[mFull,b8,AE,AF,List.all_eq_true,List.any_eq_true] at hM;have fn:∀ k1∈p9,(∃ hG:G0.Nonempty,k1=G0.min' hG)->∃ p∈M,hb p.h1 k1=true/\beq p.ph2 1=true:=(by rintro k1 ff _;rcases hM _ ff with ⟨p,eb,⟨h1,_⟩,h2⟩|⟨⟨p,eb,h1,h2⟩,_⟩;{exact ⟨p,eb,h1,h2⟩};{exact ⟨p,eb,h1,h2⟩})
 have hn:∀ k1∈p9,∀ k2∈p9,k1<k2 -> (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ k3:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' k3) ->
    ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true:=by
  rintro k1 ff k2 jd jx _;rcases hM _ ff with ⟨p,eb,⟨h1,h2⟩,_⟩|⟨_,h2⟩;{exact ⟨p,eb,h1,by rw[qE h2];exact du _ jd⟩}
  · rcases h2 _ jd with hble|hu2
    · have:=bL hble;omega
    {exact dt hu2}
 have e0:=H7.no_domCst_self rfl rfl fz dm b2 ⟨c0,b0⟩
 have hm:2≤S0.card:=by
  by_contra hc;have ka:0<S0.card:=(by cases c0<;>simp)
  obtain ⟨x,e2⟩:=Finset.card_eq_one.1 (by omega:S0.card=1)
  have gk:x9 Z0 mz tm 0 (C mz (WZ mz)):=by
    cases c0 with
    | stop => exact .done (u6 _ _ (a1 (by simp)))
    | @bi k2 d a b U jz _ _ => have ha:a∈({x}:I ℕ):=(by rw[← e2];simp);have hb:b∈({x}:I ℕ):=(by rw[← e2];simp);simp at ha hb;exact absurd (ha.trans hb.symm) jz
  have d2:k0=0:=(by by_contra h5;exact ax 0 (by omega) gk);subst d2
  cases c0 with
  | stop => obtain ⟨w,hw,he⟩:=a1 (by simp:tm∈({tm}:I ℕ));exact fr w hw he
 set P:=Q.map fst;set Pc:=a7 (a3 tm) (a3 fm) P 1;set g:=pL (Q.map fun _=>8);set v:=X6 (a3 tm) (a3 fm) Pc mz tm fm rawP
 have c:gh T mz tm fm g P:=by
  refine ⟨hmz,rfl,rfl,fz,dm,fx,fy,?_,?_⟩;{intro j hj;rw[BY] at hj;have jg:P.getD j 0=(Q[j]).1:=(by rw[CG,CH,List.getElem?_eq_getElem hj];rfl);rw[jg];have cb:Q[j]∈Q:=gM hj;have ca:=(cm _ cb).1;have cx:=eq _ cb;have ef:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,ca]);rw[ef];exact ⟨ca,cx.1,cx.2.1⟩}
  · change pL (Q.map fun _=>8)=_;rw[gd,BY,BY]
    exact A2 fun j hj=>by rw[CG,CH,List.getElem?_eq_getElem hj];rfl
 obtain ⟨f0,c4,f1⟩:=dk (a3 tm) (a3 fm) Pc mz tm fm rawP
 have c3:(v.map WS.tt).Nodup:=by
  change (v.map WS.tt).Pairwise (·≠·);rw[List.pairwise_map];exact f0.imp fun h=>ne_of_gt h
 let r:=v.filter (fun w=>decide (w.tt∈S0));have m:r.Sublist v:=filter_sublist;have a2:dn r S0:=(by refine ⟨c3.sublist (m.map _),Finset.ext fun x=>?_⟩;simp only[r,CW,BL,CD,CL];constructor;{rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS};{intro hx;obtain ⟨w0,jq,rfl⟩:=a1 hx;obtain ⟨h1,h2⟩:=e0 _ hx;obtain ⟨w,jn,hy⟩:=f1 w0 jq h1 h2;exact ⟨w,⟨jn,hy.symm▸hx⟩,hy⟩});let b:ℕ->ℕ:=fun j=>K-(Q.getD j (0,0)).2;have jj:∀ j<P.length,b j≤7:=fun j hj=>(by rw[BY] at hj;have ch:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CG,List.getElem?_eq_getElem hj];rfl);simp only[b,ch];exact (cm _ (gM hj)).2);have jh:Cl P tm K b S0:=(by intro j hj q hq hsol';rw[BY] at hj;have h6:P.getD j 0=(Q[j]).1:=(by rw[CG,CH,List.getElem?_eq_getElem hj];rfl);have ch:(Q.getD j (0,0)).2=(Q[j]).2:=(by rw[CG,List.getElem?_eq_getElem hj];rfl);rw[h6] at hsol';simp only[b,ch] at hq;have cb:Q[j]∈Q:=gM hj;have ca:=(cm _ cb).1;have cx:=eq _ cb;have ef:tm&&&(Q[j]).1=T&&&(Q[j]).1:=(by change (T&&&mz)&&&(Q[j]).1=_;rw[AQ,Nat.and_comm mz,ca]);have ew:Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1:=(by rintro y ⟨x,hx,rfl⟩;obtain ⟨w,hw,rfl⟩:=a1 hx;exact ⟨w,hw,by dsimp only;rw[AQ,Nat.and_comm mz,ca]⟩);rw[ef] at hsol';exact cx.2.2 q (by omega) (hsol'.mono le_rfl (R7 ew)));have bh:∀ w∈v,ga tm fm P w:=fun w hw=>(by obtain ⟨x,_,rfl⟩:=c4 w hw;exact em c.htm_lt c.hfm_lt P mz (x&&&mz));have fa:∀ j<P.length,cnt r j≤b j:=cj c a2 (fun w hw=>bh w (m.subset hw)) jh ⟨c0,b0⟩ cs;have jk:r.length=S0.card:=a2.card.symm;have h0:F3 mz tm fm P K (pk P.length (fun j=>8+b j-cnt r j)) r S0:=(by refine ⟨a2,fun w hw=>?_,fun w hw=>bh w (m.subset hw),b,jj,jh,rfl⟩;obtain ⟨x,_,rfl⟩:=c4 w (m.subset hw);change (x&&&mz)&&&mz=x&&&mz;rw[AQ,AR])
 have f3:∀ w∈r,w.r=T6 mz w.tt:=fun w hw=>by obtain ⟨x,_,rfl⟩:=c4 w (m.subset hw);rfl
 have hd:∀ x∈S0,T6 mz x≠0:=fun x hx=>(ar mz x).2 (a1 hx)
 have jw:∀ r'<k0,¬ x9 Z0 mz tm r' (C mz ({x|T6 mz x≠0} ∪ (S0:Set ℕ))):=fun r' ju gs =>
  ax r' ju (gs.mono le_rfl (R7 (by rintro x (hx|hx);exact (ar mz x).1 hx;exact a1 hx)))
 have hu:pL (Q.map fun e=>8+(K-e.2))=pk P.length (fun j=>8+b j-cnt [] j):=(by rw[gd,BY,BY];refine A2 fun j hj=>?_;rw[CG,CH,List.getElem?_eq_getElem hj];simp only[b,cnt,BN,List.sum_nil,AU];rw[CG,List.getElem?_eq_getElem hj];rfl);have c2:S0 ⊆ (v.map WS.tt).toFinset:=fun x hx=>(by obtain ⟨w,ey,rfl⟩:=a2.mem.1 hx;exact List.mem_toFinset.2 (mM (m.subset ey)));have d1:∀ t f,TF tm fm t f->∃ w∈(v.map WS.tt).toFinset,x6 w t f:=fun t f j1=>(by obtain ⟨u,f2,e4⟩:=c0.cov j1.1 (c8 c.htm (c.hfm▸j1.2));exact ⟨u,c2 f2,e4⟩);have e3:dn v (v.map WS.tt).toFinset:=⟨c3,rfl⟩
 have hz:∀ p∈M,∃ cur ws ret,
    let cd:=fM tm fm
    R9 cd (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 (pk P.length (fun j=>8+b j-cnt r j)) r cur ws ret=true:=by
  intro p hp;have hc:=ft p hp;unfold chk chkK at hc;have jf:E6 rawP mz tm=false:=(by cases h':E6 rawP mz tm;rfl;exfalso;obtain ⟨w,hw,he⟩:=bp h';exact fr w hw he);change @rec (fun _=>O) (@rec (fun _=>O) (@rec (fun _=>O) (cz v fun v=>eu Pc fun Pc=>st _ fun cd=>st g fun g=>st (pL (Q.map fun e=>8+(K-e.2))) fun B => m8 cd v 1 (unpackOrc p.orc) (fun _ _=>true) fun xs => g7 g K xs 0 B (fun z ex=>R9 cd cd 2 Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (fun _ _=>true)) false (E6 rawP mz tm)) false (beq tm mz)) false (beq tm 0)=true at hc;rw[bR,bR,bR,y3 fz,y3 dm,jf,AG,AG,AG, dw,et,b8,b8,b8,hu] at hc;obtain ⟨xsV,hv,c5,gc⟩:=v4 c.hmz c.htm c.hfm c.fx c.fy e3 (fun w hw=>(bh w hw).ws) d1 (cur:=1) (ws:=unpackOrc p.orc) (ret:=fun _ _=>true)
  change m8 (fM tm fm) v 1 (unpackOrc p.orc) (fun _ _=>true)
    (fun xs=>g7 g K xs 0 (pk P.length (fun j=>8+b j-cnt [] j)) (fun z ex=>R9 (fM tm fm) (fM tm fm) 2 Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (fun _ _=>true))=true at hc
  rw[hv] at hc
  have e1:(xsV.map (fun e=>e.w.tt)).Nodup:=by
    have:xsV.map (fun e=>e.w.tt)=v.map WS.tt:=(by rw[← c5,BZ];rfl)
    rw[this];exact c3
  have h7:∀ e∈xsV,e.x≠0->e.w∈r:=fun e he jy=>(by obtain ⟨ri,jt⟩:∃ ri,e.x.testBit ri=true:=(by by_contra g0;push Not at g0;exact jy (tE fun ri=>by rw[AD];cases h':e.x.testBit ri;rfl;exact absurd h' (g0 ri)));obtain ⟨h4,ci,h8,jr⟩:=((gc e he).2.2.1 ri).1 jt;have ht:=((b7 tm _).1 (gM h4)).2;have hf:=((b7 fm _).1 (gM h8)).2;obtain ⟨u,f2,e4⟩:=c0.cov ht (c8 c.htm (by rwa[← c.hfm]));have js:u=e.w.tt:=(by by_contra h5;exact jr.2 u (c2 f2) h5 e4);obtain ⟨w,ey,jp⟩:=a2.mem.1 (js▸f2);exact (Y2 c3 w (m.subset ey) e.w (c5▸mM he) jp)▸ey);have kb:=H7.size ⟨c0,b0⟩
  obtain ⟨c1,w1,k1,j3⟩:=R4 c.hg xsV 0 b [] _ (fun z ex=>bu _ _ _ Pc g K p.h1 p.h2 p.ph2 z ex) 1 (unpackOrc p.orc) (fun _ _=>true)
    (fun e he=>bh e.w (c5▸mM he)) jj hc r
    (c5.symm▸m) h7 e1 (by omega) (by omega) (fun j hj=>by simpa[cnt] using fa j hj)
  exact ⟨c1,w1,k1,by simpa[cnt] using j3⟩
 exact X9 c (eh mz) (by decide) (dq mz) es fn hn hz h0 f3 hd cs j4 jw
end Soundness
end QChk

namespace QI
open QChk
lemma mF1:mFull [⟨FF,FF,1,[]⟩]=true:=by decide +kernel
lemma m0 {T:ℕ}:∀ e∈([]:J (ℕ×ℕ)),Imp T e.1 e.2:=fun _ h => absurd h List.not_mem_nil
lemma mC {T a b:ℕ} {Q:J (ℕ×ℕ)} (h:Imp T a b) (t:∀ e∈Q,Imp T e.1 e.2):∀ e∈(a,b) :: Q,Imp T e.1 e.2:=fun e he => (List.mem_cons.mp he).elim (fun h1 => h1 ▸ h) (t e)
lemma mS {T mz K:ℕ} (hc:chk T [] mz K FF FF 1 []=true) (h1:mz < 2^NCELLS:=by decide) (h2:K ≤ 31:=by decide) (h3:(a5 (T&&&mz)).length ≤ 24:=by decide) (h4:(a5 (mz^^^(T&&&mz))).length ≤ GC:=by decide):Imp T mz (K+1) :=
  imp_of_chk h1 h2 h3 h4 (fun _ h => absurd h List.not_mem_nil) m0 mF1 (fun p hp => by simp at hp; subst hp; exact hc)
lemma mQ {T mz K:ℕ} {Q:J (ℕ×ℕ)} (h6:∀ e∈Q,Imp T e.1 e.2) (hc:chk T Q mz K FF FF 1 []=true) (h1:mz < 2^NCELLS:=by decide) (h2:K ≤ 31:=by decide) (h3:(a5 (T&&&mz)).length ≤ 24:=by decide) (h4:(a5 (mz^^^(T&&&mz))).length ≤ GC:=by decide) (h5:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7:=by decide +kernel):Imp T mz (K+1) :=
  imp_of_chk h1 h2 h3 h4 h5 h6 mF1 (fun p hp => by simp at hp; subst hp; exact hc)
lemma s0_0:Imp 7020933376 32277168374 8:=mS (by decide +kernel)
lemma s0_1:Imp 7020933376 22061482174 8:=mS (by decide +kernel)
lemma s0_2:Imp 7020933376 7304408797 9:=mS (by decide +kernel)
lemma s0_3:Imp 7020933376 21522471863 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_4:Imp 7020933376 859432911 10:=mS (by decide +kernel)
lemma s0_5:Imp 7020933376 17762211759 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_0:Imp 7020933376 33084637438 10:=mQ (mC s0_0 (mC s0_1 m0)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_1:Imp 7020933376 33082605309 10:=mQ (mC s0_2 m0) (by decide +kernel)
lemma i0_2:Imp 7020933376 33019624955 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_3:Imp 7020933376 26637891567 11:=mQ (mC s0_4 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_4:Imp 7020933376 7306211295 11:=mQ (mC s0_4 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_5:Imp 7020933376 22061506495 11:=mQ (mC s0_1 (mC s0_3 (mC s0_5 m0))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i0_6:Imp 7020933376 11038343039 10:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma imp_m0:Imp 7020933376 33084669951 13:=mQ (mC i0_0 (mC i0_1 (mC i0_2 (mC i0_3 (mC i0_4 (mC i0_5 (mC i0_6 m0))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s1_0:Imp 7023029504 7306182878 9:=mS (by decide +kernel)
lemma s1_1:Imp 7023029504 22013238715 8:=mS (by decide +kernel)
lemma s1_2:Imp 7023029504 11006852475 8:=mS (by decide +kernel)
lemma s1_3:Imp 7023029504 21522471863 9:=mS (by decide +kernel)
lemma s1_4:Imp 7023029504 10767743863 9:=mS (by decide +kernel)
lemma s1_5:Imp 7023029504 17762211759 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_0:Imp 7023029504 33084637438 10:=mQ (mC s1_0 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_1:Imp 7023029504 33082605309 10:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_2:Imp 7023029504 33019624955 10:=mQ (mC s1_1 (mC s1_2 m0)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_3:Imp 7023029504 32277199863 11:=mQ (mC s1_3 (mC s1_4 m0)) (by decide +kernel)
lemma i1_4:Imp 7023029504 26637891567 10:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_5:Imp 7023029504 22061506495 11:=mQ (mC s1_1 (mC s1_3 (mC s1_5 m0))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i1_6:Imp 7023029504 11038343039 10:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma imp_m1:Imp 7023029504 33084669951 13:=mQ (mC i1_0 (mC i1_1 (mC i1_2 (mC i1_3 (mC i1_4 (mC i1_5 (mC i1_6 m0))))))) (by decide +kernel)
lemma s2_0:Imp 5945351424 8457748730 8:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_1:Imp 5945351424 6089572542 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_2:Imp 5945351424 941454827 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_3:Imp 5945351424 7249554907 9:=mS (by decide +kernel)
lemma s2_4:Imp 5945351424 6041329083 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_5:Imp 5945351424 3624877435 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_6:Imp 5945351424 5416344503 10:=mS (by decide +kernel)
lemma s2_7:Imp 5945351424 716560303 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_8:Imp 5945351424 4872982431 10:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s2_9:Imp 5945351424 1223139135 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_0:Imp 5945351424 8522793214 10:=mQ (mC s2_1 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_1:Imp 5945351424 8520761085 9:=mS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_2:Imp 5945351424 8457780731 11:=mQ (mC s2_0 (mC s2_2 (mC s2_3 (mC s2_4 (mC s2_5 m0))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_3:Imp 5945351424 7581137911 11:=mQ (mC s2_6 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_4:Imp 5945351424 1002305519 10:=mQ (mC s2_7 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_5:Imp 5945351424 7306211295 11:=mQ (mC s2_8 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_6:Imp 5945351424 6089596863 11:=mQ (mC s2_8 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma i2_7:Imp 5945351424 3656367999 10:=mQ (mC s2_9 m0) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma imp_m2:Imp 5945351424 8522825727 13:=mQ (mC i2_0 (mC i2_1 (mC i2_2 (mC i2_3 (mC i2_4 (mC i2_5 (mC i2_6 (mC i2_7 m0)))))))) (by decide +kernel)
end QI

namespace G4F
open Finset
open Relation
open scoped BigOperators
structure OC (N:Nat) where
  input:Finset (Fin N)
  prs:Fin N->Finset (Fin N)
  isOr:Fin N->Bool
  inP:∀ w∈input,prs w=∅
  pCd:∀ w∉input,(prs w).card=2
  erl:∀ {w v},v∈prs w->v<w
  value:Finset (Fin N)->Fin N->Bool
  inV:∀ P w,w∈input->value P w=decide (w∈P)
  gtV:∀ P w,w∉input->value P w =
    if isOr w then decide (∃ v∈prs w,value P v=true)
    else decide (∀ v∈prs w,value P v=true)
namespace OC
variable {N:Nat} (D:OC N)
def users (x:Fin N):Finset (Fin N) :=
  univ.filter fun w=>x∈D.prs w
def outdeg (x:Fin N):Nat:=(D.users x).card
lemma mUs {v w:Fin N}:w∈D.users v↔v∈D.prs w:=by
  simp[users]
def oS (v w:Fin N):Prop :=
  D.users v={w}/\D.isOr w=true
abbrev oP:=ReflTransGen D.oS
def OrEnd (v w:Fin N):Prop :=
  D.oP v w/\¬ ∃ z,D.oS w z
lemma uUs {v w z:Fin N} (hx:D.users v={w}) (hz:v∈D.prs z) : z=w:=by
  have h:=(D.mUs).mpr hz
  rwa[hx,mem_singleton] at h
lemma sPr {v w:Fin N} (h:D.oS v w):v∈D.prs w :=
  (D.mUs).mp (by rw[h.1];exact mem_singleton_self _)
lemma successor_lt {v w:Fin N} (h:D.oS v w):v<w :=
  D.erl (D.sPr h)
lemma successor_eq {v w z:Fin N} (hw:D.oS v w) (hz:D.oS v z):z=w :=
  D.uUs hw.1 (D.sPr hz)
lemma find_end (v:Fin N):∃ w,D.OrEnd v w:=by
  induction v using (measure (fun w:Fin N=>N - w.val)).wf.induction with
  | h v ih =>
    by_cases next:∃ z,D.oS v z
    · obtain ⟨z,hz⟩:=next
      have lt:=D.successor_lt hz
      have hlt:N - z.val<N - v.val:=by
        have hzN:=z.isLt;change v.val<z.val at lt;omega
      obtain ⟨w,hp,hf⟩:=ih z hlt;exact ⟨w,hp.head hz,hf⟩
    · exact ⟨v,.refl,next⟩
lemma eOF {v w:Fin N} (h:D.OrEnd v w) : ∀ a,D.oP v a->a=w\/∃ b,D.oS a b:=by
  obtain ⟨p,stop⟩:=h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa;rcases pa.cases_head with h|⟨b,wb,_⟩
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b,wb⟩)
  | head hst _ ih =>
    intro a pa;rcases pa.cases_head with rfl|⟨b,hb,ba⟩
    · exact Or.inr ⟨_,hst⟩
    · rw[D.successor_eq hst hb] at ba
      exact ih a ba
lemma sTE {v w:Fin N} (h:D.OrEnd v w) : ∀ a,D.oP v a->D.oP a w:=by
  obtain ⟨p,stop⟩:=h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa;rcases pa.cases_head with h|⟨b,wb,_⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b,wb⟩)
  | head hst htail ih =>
    intro a pa;rcases pa.cases_head with rfl|⟨b,hb,ba⟩
    · exact htail.head hst
    · rw[D.successor_eq hst hb] at ba
      exact ih a ba
lemma gate_congr {P Q:Finset (Fin N)} {w:Fin N} (hw:w∉D.input) (h:∀ v∈D.prs w,D.value P v=D.value Q v) : D.value P w=D.value Q w:=by
  rw[D.gtV P w hw,D.gtV Q w hw]
  split_ifs
  · congr 1
    apply propext;exact exists_congr (fun x=>and_congr_right fun hx=>by rw[h x hx])
  · congr 1
    apply propext;exact forall_congr' (fun x=>imp_congr_right fun hx=>by rw[h x hx])
lemma gate_true {P:Finset (Fin N)} {w:Fin N} (hw:w∉D.input) (ha:∃ v∈D.prs w,D.value P v=true) (hall:D.isOr w=false->∀ v∈D.prs w,D.value P v=true) : D.value P w=true:=by
  rw[D.gtV P w hw]
  cases hwop:D.isOr w
  · simpa[hwop] using hall hwop
  · simpa[hwop] using ha
lemma vMn {P Q:Finset (Fin N)} (h:P⊆Q) (w:Fin N) : D.value P w=true->D.value Q w=true:=by
  induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw:w∈D.input
    · simp only[D.inV _ _ hw,decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw[D.gtV P w hw] at yes
      rw[D.gtV Q w hw]
      cases form:D.isOr w
      · simp[form] at yes ⊢
        exact fun v hv=>ih v (D.erl hv) (yes v hv)
      · simp[form] at yes ⊢
        obtain ⟨v,hv,hv'⟩:=yes;exact ⟨v,hv,ih v (D.erl hv) hv'⟩
lemma value_zero (w:Fin N):D.value ∅ w=false:=by
  induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
  | h w ih =>
    by_cases hw:w∈D.input
    · simp[D.inV _ _ hw]
    · rw[D.gtV ∅ w hw]
      obtain ⟨a,ah⟩:=card_pos.mp (by rw[D.pCd w hw];decide:0<(D.prs w).card)
      cases form:D.isOr w
      · simp only[Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
        exact fun h=>Bool.false_ne_true ((ih _ (D.erl ah)).symm.trans (h _ ah))
      · simp only[ite_true,decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩=>Bool.false_ne_true ((ih _ (D.erl hv)).symm.trans ht)
lemma gOP {P:Finset (Fin N)} {v w:Fin N} (h:D.oP v w) (yes:D.value P v=true):D.value P w=true:=by
  induction h with
  | refl=>exact yes
  | @tail j k hp hs ih =>
    have hm:=D.sPr hs;have nw:k∉D.input:=fun hmem=>by simp[D.inP _ hmem] at hm
    rw[D.gtV P _ nw,if_pos hs.2];exact decide_eq_true ⟨_,hm,ih⟩
lemma stable_outside {P Q:Finset (Fin N)} {x e:Fin N} (h:D.OrEnd x e) (differ:∀ z∈D.input,z≠x->(z∈P↔z∈Q)) (stop:D.value P e=D.value Q e) : ∀ w,¬ D.oP x w->D.value P w=D.value Q w:=by
  intro w
  induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source:w∈D.input
    · rw[D.inV P _ source,D.inV Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach:D.oP x a
      · rcases D.eOF h a reach with rfl|⟨b,hab⟩
        · exact stop
        · have hb:=D.uUs hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.erl ha) reach
lemma sOE {P Q:Finset (Fin N)} {x e w:Fin N} (h:D.OrEnd x e) (differ:∀ z∈D.input,z≠x->(z∈P↔z∈Q)) (stop:D.value P e=D.value Q e) (hw:¬ D.oP x w) : D.value P w=D.value Q w:=D.stable_outside h differ stop w hw
end OC
namespace OC
variable {N:Nat} (D:OC N)
noncomputable def eW (x:Fin N):Fin N :=
  Classical.choose (D.find_end x)
lemma eSp (x:Fin N):D.OrEnd x (D.eW x) :=
  Classical.choose_spec (D.find_end x)
lemma pJE {x y w:Fin N} (hx:D.oP x w) (hy:D.oP y w) : D.eW x=D.eW y:=by
  have hyToX:=hy.trans (D.sTE (D.eSp x) w hx);rcases D.eOF (D.eSp y) _ hyToX with endEq|next
  · exact endEq
  · exact False.elim ((D.eSp x).2 next)
structure Spr where
  output:Fin N
  outputNoUsers:D.users output=∅
  eWU:∀ w,w≠output->0<D.outdeg w
  sF:∀ x∈D.input,D.value {x} output=false
namespace Spr
variable {D} (S:D.Spr)
def Adj (x y:Fin N):Prop:=D.value {x,y} S.output=true
lemma aSy {x y} (h:S.Adj x y):S.Adj y x:=by
  simpa[Adj,Finset.pair_comm] using h
lemma not_loop {x} (hx:x∈D.input):¬ S.Adj x x:=by
  simp[Adj,S.sF _ hx]
lemma oEn (_S:D.Spr) {x} (hx:x∈D.input):D.value {x} (D.eW x)=true :=
  D.gOP (D.eSp x).1 (by rw[D.inV _ _ hx];simp)
lemma nOP {x} (hx:x∈D.input):¬ D.oP x S.output:=by
  intro ht;have yes:=D.gOP (P:={x}) ht (by rw[D.inV _ _ hx];simp);rw[S.sF _ hx] at yes
  contradiction
lemma sDm {x y} (hx:x∈D.input) (signal:D.value {y} (D.eW x)=true) : ∀ z,S.Adj x z->S.Adj y z:=by
  intro z h;let P:Finset (Fin N):={y,z};let Q:Finset (Fin N):=insert x P
  have hboth:D.value P (D.eW x)=D.value Q (D.eW x) :=
    (D.vMn (P:={y}) (Q:=P) (by simp[P]) _ signal).trans
      (D.vMn (P:={y}) (Q:=Q) (by simp[P,Q]) _ signal).symm
  have e:=D.sOE (D.eSp x)
    (P:=P) (Q:=Q) (fun v _ hv=>by simp[P,Q,hv]) hboth (S.nOP hx)
  have psG:D.value Q S.output=true :=
    D.vMn (P:={x,z}) (Q:=Q) (by simp[P,Q,insert_subset_iff]) _ h
  exact e.trans psG
lemma sNA {x y} (hx:x∈D.input) (hy:y∈D.input) (signal:D.value {y} (D.eW x)=true):¬ S.Adj x y :=
  fun edge=>S.not_loop hy (S.sDm hx signal _ edge)
lemma sET {x y} (hx:x∈D.input) (hy:y∈D.input) (eq:D.eW x=D.eW y):∀ z,S.Adj x z↔S.Adj y z:=by
  intro z
  constructor
  · apply S.sDm hx
    rw[eq];exact S.oEn hy
  · apply S.sDm hy
    rw[← eq];exact S.oEn hx
lemma pDE {x y} (hx:x∈D.input) (hy:y∈D.input) (h:S.Adj x y) : D.eW x≠D.eW y :=
  fun eq=>S.not_loop hy ((S.sET hx hy eq y).mp h)
def Branch (_S:D.Spr) (x:Fin N):Prop:=2≤D.outdeg (D.eW x)
end Spr
def AEx (x g:Fin N):Prop :=
  D.users (D.eW x)={g}/\D.isOr g=false
lemma ePr {x g} (h:D.AEx x g):D.eW x∈D.prs g :=
  (D.mUs).mp (by rw[h.1];exact mem_singleton_self _)
lemma eNI {x g} (h:D.AEx x g):g∉D.input:=by
  intro hn;have hp:=D.ePr h;simp[D.inP _ hn] at hp
lemma oPr {x g} (h:D.AEx x g) : ∃ z∈D.prs g,z≠D.eW x:=by
  have H:=card_erase_of_mem (D.ePr h);rw[D.pCd _ (D.eNI h)] at H;obtain ⟨z,hz⟩:=card_pos.mp (by omega:0<((D.prs g).erase (D.eW x)).card);exact ⟨z,mem_of_mem_erase hz,ne_of_mem_erase hz⟩
lemma nPP {x g z} (h:D.AEx x g) (hz:z∈D.prs g) (hne:z≠D.eW x):¬ D.oP x z:=by
  intro path;rcases D.eOF (D.eSp x) z path with he|⟨w,hw⟩
  · exact hne he
  · have hg:=D.uUs hw.1 hz
    have eq:D.isOr g=true:=hg.symm ▸ hw.2;rw[h.2] at eq
    contradiction
lemma sAA {x g:Fin N} (h:D.AEx x g) {P Q:Finset (Fin N)} (diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q)) (region:Fin N->Prop) (earlierRegion:∀ {w v},region w->v∈D.prs w->region v) (gateEqual:region g->D.value P g=D.value Q g) : ∀ w,region w->¬ D.oP x w->D.value P w=D.value Q w:=by
  intro w
  induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi:w∈D.input
    · rw[D.inV P _ wi,D.inV Q _ wi,decide_eq_decide]
      exact diff w wi (fun e=>hpath (e ▸ .refl))
    · by_cases he:w=g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach:D.oP x a
        · rcases D.eOF (D.eSp x) a reach with e|⟨b,hb⟩
          · subst a
            exact False.elim (he (D.uUs h.1 ha))
          · have eb:=D.uUs hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.erl ha) (earlierRegion hw ha) reach
lemma sBA {x g z} (h:D.AEx x g) {P Q:Finset (Fin N)} (diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q)) (erl:z<g) (hpath:¬ D.oP x z) : D.value P z=D.value Q z :=
  D.sAA h diff (·<g) (fun hr hp=>(D.erl hp).trans hr)
    (fun impossible=>(lt_irrefl g impossible).elim) z erl hpath
lemma uSg {x g} (hx:x∈D.input) (h:D.AEx x g) (w:Fin N) : D.value {x} w=true↔D.oP x w:=by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩:=D.oPr h
    have diff:∀ a∈D.input,a≠x->(a∈({x}:Finset (Fin N)) ↔
        a∈(∅:Finset (Fin N))):=by
      intro a _ ha;simp[ha]
    have hzoff:D.value {x} z=false:=(D.sBA h diff (D.erl hz)
      (D.nPP h hz hne)).trans (D.value_zero z)
    have hgoff:D.value {x} g=false:=by
      rw[D.gtV {x} g (D.eNI h),if_neg (by simp[h.2])];exact decide_eq_false_iff_not.mpr (fun yes=>Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame:D.value {x} w=D.value ∅ w :=
      D.sAA h diff (fun _=>True) (fun _ _=>trivial)
        (fun _=>hgoff.trans (D.value_zero g).symm) w trivial hn
    rw[D.value_zero,ht] at hsame
    contradiction
  · intro path
    exact D.gOP path (by rw[D.inV _ _ hx];simp)
namespace Spr
variable {D} (S:D.Spr)
lemma fAE {x y} (hx:x∈D.input) (hb:¬ S.Branch x) (hy:y∈D.input) (adj:S.Adj x y) : ∃ g,D.AEx x g:=by
  have pos:0<D.outdeg (D.eW x):=by
    by_contra! dead
    have empty:D.users (D.eW x)=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w:Fin N):¬ D.oP x w->D.value {x,y} w=D.value {y} w:=by
      induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw:w∈D.input
        · have ne:w≠x:=fun e=>off (e ▸ .refl)
          simp[D.inV _ _ hw,ne]
        · apply D.gate_congr hw
          intro a ha;apply ih a (D.erl ha);intro path;rcases D.eOF (D.eSp x) a path with eq|⟨b,step⟩
          · have mem:=D.mUs.mpr ha
            rw[eq,empty] at mem;exact Finset.notMem_empty _ mem
          · exact off (path.tail ((D.uUs step.1 ha) ▸ step))
    exact Bool.false_ne_true (((S.sF _ hy).symm.trans (stable _ (S.nOP hx)).symm).trans adj)
  have one:(D.users (D.eW x)).card=1:=by
    unfold Branch outdeg at hb;unfold outdeg at pos;omega
  obtain ⟨g,hg⟩:=card_eq_one.mp one
  have hop:D.isOr g=false:=by
    cases e:D.isOr g
    · rfl
    · exact False.elim ((D.eSp x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩
lemma eGd {x y g z} (hx:x∈D.input) (hy:y∈D.input) (adj:S.Adj x y) (he:D.AEx x g) (hz:z∈D.prs g) (hne:z≠D.eW x) : D.value {y} z=true:=by
  by_contra! no
  let P:Finset (Fin N):={y};let Q:Finset (Fin N):={x,y}
  have diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q):=by
    intro a _ ha;simp[P,Q,ha]
  have hzP:D.value P z=false:=Bool.eq_false_iff.mpr no
  have hzQ:D.value Q z=false :=
    (D.sBA he diff (D.erl hz) (D.nPP he hz hne)).symm.trans hzP
  have off (R:Finset (Fin N)) (bad:D.value R z=false):D.value R g=false:=by
    rw[D.gtV R g (D.eNI he),if_neg (by simp[he.2])];exact decide_eq_false_iff_not.mpr (fun yes=>Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e:=D.sAA he diff (fun _=>True) (fun _ _=>trivial)
      (fun _=>(off P hzP).trans (off Q hzQ).symm) S.output trivial (S.nOP hx)
  change D.value {y} S.output=D.value {x,y} S.output at e;rw[S.sF _ hy,adj] at e
  contradiction
lemma mEx4 {x y g h} (hx:x∈D.input) (hy:y∈D.input) (adj:S.Adj x y) (ex:D.AEx x g) (ey:D.AEx y h):g=h:=by
  obtain ⟨z,hz,hne⟩:=D.oPr ex;have ht:=S.eGd hx hy adj ex hz hne;have walk:=(D.uSg hy ey z).mp ht;rcases D.eOF (D.eSp y) z walk with same|⟨b,step⟩
  · subst z
    exact D.uUs ey.1 hz
  · have same:=D.uUs step.1 hz
    have e:D.isOr g=true:=same ▸ step.2;rw[ex.2] at e
    contradiction
lemma q133 {x y g:Fin N} (ex:D.AEx x g) (ey:D.AEx y g) (diff:D.eW x≠D.eW y) : D.prs g={D.eW x,D.eW y}:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only[mem_insert,mem_singleton] at ha;rcases ha with rfl|rfl
    · exact D.ePr ex
    · exact D.ePr ey
  · rw[D.pCd g (D.eNI ex)]
    simp[diff]
lemma uNS {x y z gx gy gz} (hx:x∈D.input) (hy:y∈D.input) (hz:z∈D.input) (hxy:S.Adj x y) (hxz:S.Adj x z) (xx:D.AEx x gx) (yy:D.AEx y gy) (zz:D.AEx z gz) : D.eW y=D.eW z:=by
  have gxy:=S.mEx4 hx hy hxy xx yy;have gxz:=S.mEx4 hx hz hxz xx zz;subst gy;subst gz;have p:=q133 (D:=D) xx zz (S.pDE hx hz hxz);have em:=D.ePr yy;rw[p,mem_insert,mem_singleton] at em;exact em.resolve_left (S.pDE hx hy hxy).symm
lemma uNC {x y gx gy:Fin N} (hx:x∈D.input) (hy:y∈D.input) (hxy:S.Adj x y) (xx:D.AEx x gx) (yy:D.AEx y gy) : ∀ {a b},a∈D.input->b∈D.input->S.Adj x a->S.Adj y b->S.Adj a b:=by
  intro a b ha _ hxa hyb;have same:=S.mEx4 hx hy hxy xx yy;subst gy;have hyPartner:=D.ePr yy;have yes:=S.eGd hx ha hxa xx hyPartner (S.pDE hx hy hxy).symm;exact S.sDm hy yes b hyb
lemma single_exit_boundary {x y g} (hx:x∈D.input) (hy:y∈D.input) (adj:S.Adj x y) (ex:D.AEx x g) : D.value {y} g=false/\∃ z∈D.prs g,D.value {y} z=true:=by
  obtain ⟨z,hz,hd⟩:=D.oPr ex
  have no:D.value {y} (D.eW x)=false:=by
    cases e:D.value {y} (D.eW x)
    · rfl
    · exact False.elim (S.sNA hx hy e adj)
  refine ⟨?_,z,hz,S.eGd hx hy adj ex hz hd⟩;rw[D.gtV _ _ (D.eNI ex),if_neg (by simp[ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.ePr ex))))
lemma sEI {a x y g} (ha:a∈D.input) (hx:x∈D.input) (hy:y∈D.input) (hax:S.Adj a x) (hay:S.Adj a y) (ex:D.AEx x g) (ey:D.AEx y g):D.eW x=D.eW y:=by
  by_contra distinct
  have px:=D.ePr ex;have py:=D.ePr ey;have yes:=S.eGd hx ha (S.aSy hax) ex py (fun eq=>distinct eq.symm);exact S.sNA hy ha yes (S.aSy hay)
lemma first_meet {x y:Fin N} (hx:x∈D.input) (hy:y∈D.input) (h:S.Adj x y) : ∃ g,D.isOr g=false/\D.value {x} g=false/\D.value {y} g=false ∧ ∃ a∈D.prs g,∃ b∈D.prs g,a≠b ∧ D.value {x} a=true/\D.value {y} a=false ∧ D.value {x} b=false/\D.value {y} b=true:=by
  classical
  let interesting:=univ.filter fun w =>
    D.value {x,y} w=true/\D.value {x} w=false/\D.value {y} w=false
  have hmem:∀ (w:Fin N),w∈interesting ↔
      D.value {x,y} w=true/\D.value {x} w=false/\D.value {y} w=false:=by
    simp[interesting]
  have nonempty:interesting.Nonempty :=
    ⟨S.output,(hmem _).mpr ⟨h,S.sF _ hx,S.sF _ hy⟩⟩
  let g:=interesting.min' nonempty;obtain ⟨gxy,gx,gy⟩:=(hmem g).mp (Finset.min'_mem _ nonempty)
  have input:g∉D.input:=by
    intro hg;rw[D.inV _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy;rcases gxy with ex|ey
    · rw[ex,D.inV _ _ hx] at gx
      simp at gx
    · rw[ey,D.inV _ _ hy] at gy
      simp at gy
  have parent_on:∀ a∈D.prs g,D.value {x,y} a=true →
      D.value {x} a=true\/D.value {y} a=true:=by
    intro a ha hpair
    by_contra! hn
    have amem:=(hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩;exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.erl ha)
  have andGate:D.isOr g=false:=by
    cases f:D.isOr g
    · rfl
    · change D.value {x,y} g=true at gxy
      rw[D.gtV _ _ input,if_pos f,decide_eq_true_eq] at gxy;obtain ⟨a,ha,hp⟩:=gxy;rcases parent_on a ha hp with tx|ty
      · rw[D.gtV _ _ input,if_pos f,decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw[D.gtV _ _ input,if_pos f,decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop:¬ D.isOr g=true:=by simp[andGate]
  rw[D.gtV _ _ input,if_neg aop,decide_eq_true_eq] at gxy
  have some_fails (P:Finset (Fin N)) (hfalse:D.value P g=false) :
      ∃ a∈D.prs g,D.value P a=false:=by
    rw[D.gtV _ _ input,if_neg aop,decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv=>by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩:=some_fails {y} gy;obtain ⟨b,bh,bx⟩:=some_fails {x} gx;have atx:=(parent_on a ah (gxy a ah)).resolve_right (by simp[ay]);have bty:=(parent_on b bh (gxy b bh)).resolve_left (by simp[bx])
  have ab:a≠b:=by
    rintro rfl
    rw[atx] at bx
    contradiction
  exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩
end Spr
end OC
end G4F
namespace G4F.OBr
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset
def run (gs:List Gate) (x:List Bool):List Bool :=
  gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) x
lemma q169 (gs:List Gate) (g:Gate) (x:List Bool) : run (gs++[g]) x=run gs x++[g.op.eval (g.inputs.map fun i=>(run gs x).getD i false)]:=by
  simp[run,List.foldl_append]
lemma q168 (gs:List Gate) (x:List Bool):(run gs x).length=x.length+gs.length:=by
  induction gs using List.reverseRecOn with
  | nil=>simp[run]
  | append_singleton gs g ih=>rw[q169];simp[ih];omega
lemma q85 {α:Type} (z:α) (l:List α) (b:α) (t:ℕ) (h:t<l.length) : (l++[b]).getD t z=l.getD t z:=by
  simp[List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma getD_at' {α:Type} (z:α) (l:List α) (b:α):(l++[b]).getD l.length z=b:=by
  simp[List.getD_eq_getElem?_getD]
lemma q166 (gs hs:List Gate) (x:List Bool) (i:ℕ) (hi:i<x.length+gs.length) : (run (gs++hs) x).getD i false=(run gs x).getD i false:=by
  induction hs using List.reverseRecOn with
  | nil=>simp
  | append_singleton hs g ih =>
    rw[← List.append_assoc,q169,q85 false _ _ _ (by
      rw[q168,List.length_append];omega),ih]
lemma q167 (gs:List Gate) (x:List Bool) (i:ℕ) (hi:i<x.length) : (run gs x).getD i false=x.getD i false:=by
  have:=q166 [] gs x i (by simpa using hi)
  simpa[run] using this
lemma q165 (gs:List Gate) (x:List Bool):∀ (j:ℕ) (hj:j<gs.length), (run gs x).getD (x.length+j) false=gs[j].op.eval (gs[j].inputs.map fun i=>if i<x.length+j then (run gs x).getD i false else false):=by
  induction gs using List.reverseRecOn with
  | nil=>intro j hj;simp at hj
  | append_singleton gs g ih =>
    intro j hj;have hlen:(run gs x).length=x.length+gs.length:=q168 gs x
    have same:∀ (k:ℕ),k≤gs.length->∀ l:List ℕ,
        (l.map fun i=>if i<x.length+k then (run (gs++[g]) x).getD i false else false) =
        l.map fun i=>if i<x.length+k then (run gs x).getD i false else false:=by
      intro k hk l;refine List.map_congr_left fun i _=>?_
      split_ifs with h
      · exact q166 gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h|h
    · rw[List.getElem_append_left h,same j (by omega),q166 gs [g] x _ (by omega)]
      exact ih j h
    · have hjj:j=gs.length:=by simp at hj;omega
      subst hjj;have hg:(gs++[g])[gs.length]=g:=by simp
      rw[hg,same _ le_rfl,q169,← hlen,getD_at']
      congr 1
      refine List.map_congr_left fun i _=>?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)
abbrev Wire (n:Nat) (C:Circuit):=Fin (n+C.size)
abbrev eBn (n:Nat) (C:Circuit) :=
  ∀ j<C.gates.length,∃ a b,(gateAt C j).inputs=[a,b] ∧
    a<n+j/\b<n+j/\a≠b
def raw (n:Nat) (C:Circuit):Finset (Wire n C) :=
  univ.filter fun w=>w.val<n
def q2 (n:Nat) (C:Circuit) (w:Wire n C):Gate :=
  gateAt C (w.val - n)
def prs (n:Nat) (C:Circuit) (w:Wire n C):Finset (Wire n C) :=
  if w.val<n then ∅ else
    univ.filter fun v=>v.val∈(q2 n C w).inputs
def isOr (n:Nat) (C:Circuit) (w:Wire n C):Bool :=
  match (q2 n C w).op with
  | .or=>true
  | _=>false
def q75 (n:Nat) (C:Circuit) (P:Finset (Wire n C)):List Bool :=
  List.ofFn fun i:Fin n=>decide (Fin.castAdd C.size i∈P)
def q31 (n:Nat) (C:Circuit) (P:Finset (Wire n C)) (w:Wire n C) : Bool :=
  (C.wires (q75 n C P)).getD w.val false
lemma rIf {n C} {w:Wire n C}:w∈raw n C↔w.val<n:=by
  simp[raw]
lemma q81 {n C} (w:Wire n C) (hw':n≤w.val) : w.val - n<C.gates.length:=by
  have hw:w.val<n+C.gates.length:=w.isLt;omega
lemma q190 {n C} (sh:eBn n C) {w:Wire n C} (hw:n≤w.val) : ∃ a b:Wire n C,(q2 n C w).inputs=[a.val,b.val] ∧ a<w/\b<w/\a≠b/\prs n C w={a,b}:=by
  obtain ⟨x,y,hxy,hx,hy,hne⟩:=sh (w.val-n) (q81 w hw);have hxw:x<w.val:=by omega
  have hyw:y<w.val:=by omega
  let a:Wire n C:=⟨x,hxw.trans w.isLt⟩;let b:Wire n C:=⟨y,hyw.trans w.isLt⟩;refine ⟨a,b,hxy,hxw,hyw,(fun e=>hne (congrArg Fin.val e)),?_⟩
  ext v
  simp[prs,q2,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
lemma q197 {n C} (P:Finset (Wire n C)) (w:Wire n C) (hw:w∈raw n C):q31 n C P w=decide (w∈P):=by
  have small:=rIf.mp hw;have xlen:(q75 n C P).length=n:=by simp[q75]
  unfold q31;change (run C.gates (q75 n C P)).getD w.val false=_;rw[q167 _ _ _ (by simpa[xlen] using small)];rw[List.getD_eq_getElem _ _ (by simpa[xlen] using small)];simp only[q75,List.getElem_ofFn];change decide (Fin.castAdd C.size ⟨w.val,small⟩∈P)=_;have eq:Fin.castAdd C.size ⟨w.val,small⟩=w:=Fin.ext rfl;rw[eq]
lemma q196 {n C} (P:Finset (Wire n C)) {w a b:Wire n C} (hw:n≤w.val) (ha:a<w) (hb:b<w) (inp:(q2 n C w).inputs=[a.val,b.val]) : q31 n C P w = (q2 n C w).op.eval [q31 n C P a,q31 n C P b]:=by
  let j:=w.val - n;have hj:j<C.gates.length:=q81 w hw;have hwj:w.val=n+j:=by dsimp[j];omega
  have hlen:(q75 n C P).length=n:=by simp[q75]
  have hg:C.gates[j]'hj=q2 n C w:=by
    unfold q2 gateAt;exact (List.getD_eq_getElem _ _ hj).symm
  unfold q31
  change (run C.gates (q75 n C P)).getD w.val false =
    (q2 n C w).op.eval
      [(run C.gates (q75 n C P)).getD a.val false,
        (run C.gates (q75 n C P)).getD b.val false]
  have ix:w.val=(q75 n C P).length+j :=
    hwj.trans (congrArg (·+j) hlen.symm)
  rw[ix,q165 _ _ j hj,hg,inp];simp[← ix,show a.val<w.val from ha,show b.val<w.val from hb]
def tOr (n:Nat) (C:Circuit) (hmono:Monotone2 C) (sh:eBn n C) : OC (n+C.size) where
  input:=raw n C
  prs:=prs n C
  isOr:=isOr n C
  inP:=by
    intro w hw;simp[prs,rIf.mp hw]
  pCd:=by
    intro w hw;have after:n≤w.val:=Nat.le_of_not_lt (fun lt=>hw (rIf.mpr lt));obtain ⟨a,b,_,_,_,hne,he⟩:=q190 sh after;simp[he,hne]
  erl:=by
    intro w v hv
    by_cases less:w.val<n
    · simp[prs,less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩:=q190 sh (Nat.le_of_not_lt less)
      rw[he,mem_insert,mem_singleton] at hv;exact hv.elim (fun e=>e ▸ ha) (fun e=>e ▸ hb)
  value:=q31 n C
  inV:=q197
  gtV:=by
    intro P w hw;have after:n≤w.val:=Nat.le_of_not_lt (fun lt=>hw (rIf.mpr lt));obtain ⟨a,b,inp,ha,hb,hne,he⟩:=q190 sh after
    have hgc:q2 n C w∈C.gates:=by
      unfold q2 gateAt;rw[List.getD_eq_getElem _ _ (q81 w after)];exact List.getElem_mem (q81 w after)
    have hop:=(hmono (q2 n C w) hgc).1;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hop;rw[q196 P after ha hb inp,he];rcases hop with hop|hop <;> simp[isOr,hop,GateOp.eval]
def iLf {n:Nat} (C:Circuit) (i:Fin n):Wire n C:=Fin.castAdd C.size i
def rLf (C:Circuit) (r:Fin 6):Wire 12 C:=iLf C (Fin.castAdd 6 r)
def cLf (C:Circuit) (r:Fin 6):Wire 12 C:=iLf C (Fin.natAdd 6 r)
lemma q170 (C:Circuit) (i j:Fin 6) : q75 12 C {rLf C i,cLf C j}=oneEach i j:=by
  unfold q75 oneEach;rw[List.ofFn_add (n:=6) (m:=6)]
  congr 1
  · congr 1
    funext a
    have hn:(a:Nat)≠j.val+6:=by omega
    simp[rLf,cLf,iLf,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn:(a.val+6)≠i.val:=by omega
    simp[rLf,cLf,iLf,Fin.ext_iff,hn]
lemma oOP {C:Circuit} (hm:Monotone2 C) (hs:eBn 12 C) (ho:C.output<12+C.size) (r c:Fin 6) : (tOr 12 C hm hs).value {rLf C r,cLf C c} ⟨C.output,ho⟩ = C.eval (oneEach r c):=by
  change (C.wires (q75 12 C {rLf C r,cLf C c})).getD C.output false=_;rw[q170,Circuit.eval]
lemma q126 {A:Fin 6->Fin 6->Bool} {C:Circuit} (hm:Monotone2 C) (hs:eBn 12 C) (ho:C.output<12+C.size) (rep:Represents A C) (nfullRow:∀ r,∃ c,A r c=false) (nfullCol:∀ c,∃ r,A r c=false) : ∀ v∈(tOr 12 C hm hs).input, (tOr 12 C hm hs).value {v} ⟨C.output,ho⟩=false:=by
  let D:=tOr 12 C hm hs;intro v hv;have hv12:=rIf.mp hv
  by_contra bad
  have on:D.value {v} ⟨C.output,ho⟩=true:=by
    cases e:D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h:v.val<6
  · let r:Fin 6:=⟨v.val,h⟩
    obtain ⟨c,hc⟩:=nfullRow r;have eq:v=rLf C r:=Fin.ext rfl
    have onPair:=D.vMn (P:={v}) (Q:={rLf C r,cLf C c})
      (singleton_subset_iff.mpr (by simp[eq])) _ on
    have e:=oOP hm hs ho r c;rw[rep,hc] at e;exact Bool.false_ne_true (e.symm.trans onPair)
  · let c:Fin 6:=⟨v.val-6,by omega⟩
    obtain ⟨r,hr⟩:=nfullCol c;have eq:v=cLf C c:=Fin.ext (by simp[c,cLf,iLf];omega)
    have onPair:=D.vMn (P:={v}) (Q:={rLf C r,cLf C c})
      (singleton_subset_iff.mpr (by simp[eq])) _ on
    have e:=oOP hm hs ho r c;rw[rep,hr] at e;exact Bool.false_ne_true (e.symm.trans onPair)
def tSp {A:Fin 6->Fin 6->Bool} {C:Circuit} (hm:Monotone2 C) (hs:eBn 12 C) (last:C.output+1=12+C.size) (used:∀ w<12+C.size,w≠C.output → ∃ j<C.gates.length,w∈(gateAt C j).inputs) (rep:Represents A C) (nfullRow:∀ r,∃ c,A r c=false) (nfullCol:∀ c,∃ r,A r c=false) : (tOr 12 C hm hs).Spr where
  output:=⟨C.output,by omega⟩
  outputNoUsers:=by
    apply eq_empty_of_forall_notMem;intro v hp;have p:=(OC.mUs _).mp hp;have q:=(tOr 12 C hm hs).erl p;change C.output<v.val at q;have w:=v.isLt;omega
  eWU:=by
    intro v h;have hne:v.val≠C.output:=fun eq=>h (Fin.ext eq);obtain ⟨j,hj,hread⟩:=used v.val v.isLt hne;let t:Wire 12 C:=⟨12+j,by simp[Circuit.size];omega⟩;apply card_pos.mpr;refine ⟨t,(OC.mUs _).mpr ?_⟩;change v∈prs 12 C t;simp[prs,q2,t,hread]
  sF:=q126 hm hs (by omega) rep nfullRow nfullCol
end G4F.OBr
namespace G4S
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open G4F.OBr
variable {width:Nat}
def q122:(BitVec width):=BitVec.allOnes width
def q79 (p:List (BitVec width)) (g:Gate):(BitVec width) :=
  let values:=g.inputs.map (fun w=>p.getD w 0)
  match g.op,values with
  | .and,[]=>q122
  | .and,[a]=>a
  | .and,a :: b :: _=>a&&&b
  | .or,[]=>0
  | .or,[a]=>a
  | .or,a :: b :: _=>a|||b
  | .not,_=>0
  | .mod _,_=>0
  | .maj,_=>0
def q201 (gates:List Gate) (p:List (BitVec width)):List (BitVec width) :=
  gates.foldl (fun ws g=>ws++[q79 ws g]) p
def rBt (k:Nat) (w:(BitVec width)):Bool:=w.getLsbD k
lemma q146 (k:Nat) (p:List (BitVec width)) (w:Nat) : rBt k (p.getD w 0)=(p.map (rBt k)).getD w false:=by
  by_cases inside:w<p.length
  · simp[inside]
  · rw[List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp[rBt]
lemma q78 {g:Gate} (k:Fin width) (ws:List (BitVec width)) (hg:g.op∈({GateOp.and,GateOp.or}:Set GateOp)/\g.inputs.length≤2) : rBt k.val (q79 ws g) = g.op.eval (g.inputs.map fun w=>(ws.map (rBt k.val)).getD w false):=by
  obtain ⟨op,l⟩:=g;have h₁:=hg.1;have h₂:=hg.2;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at h₁;obtain rfl|rfl:=h₁
  all_goals
    rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
    · simp[q79,GateOp.eval,rBt,q122,k.isLt]
    · simpa[q79,GateOp.eval] using (q146 k.val ws a)
    · simp only[q79,GateOp.eval,List.map_cons,List.map_nil]
      simp only[rBt,BitVec.getLsbD_and,BitVec.getLsbD_or];rw[← q146,← q146];simp[rBt]
    · simp at h₂
lemma q202 (gs:List Gate) (k:Fin width) (roots:List (BitVec width)) (valid:Monotone2 ⟨gs,0⟩) : (q201 gs roots).map (rBt k.val)=run gs (roots.map (rBt k.val)):=by
  induction gs generalizing roots with
  | nil=>rfl
  | cons g gs ih =>
    have step:=q78 k roots (valid g (by simp));have rmd:Monotone2 ⟨gs,0⟩:=fun g' hg=>valid g' (List.mem_cons_of_mem _ hg)
    change (q201 gs (roots++[q79 roots g])).map (rBt k.val) =
      run gs (roots.map (rBt k.val)++[g.op.eval (g.inputs.map
        (fun w=>(roots.map (rBt k.val)).getD w false))])
    rw[ih _ rmd];simp only[List.map_append,List.map_singleton,step]
def q0 (ws:List (BitVec width)) (x:(BitVec width)):Prop :=
  x=0\/x=q122\/x∈ws
inductive BSt (ws:List (BitVec width)):(BitVec width)->Prop
  | conj {a b}:a∈ws->b∈ws->BSt ws (a&&&b)
  | disj {a b}:a∈ws->b∈ws->BSt ws (a|||b)
inductive Built (roots:List (BitVec width)):Nat->List (BitVec width)->Prop
  | base:Built roots 0 roots
  | add {n ws w}:Built roots n ws->BSt ws w->¬q0 ws w →
      Built roots (n+1) (ws++[w])
lemma q21 {p ws:List (BitVec width)} (h:∀ w∈p,q0 ws w) (i:Nat) : q0 ws (p.getD i 0):=by
  by_cases hi:i<p.length
  · rw[List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw[List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl
lemma q19 {ws:List (BitVec width)} {a b:(BitVec width)} (ha:q0 ws a) (hb:q0 ws b) : q0 ws (a&&&b)\/BSt ws (a&&&b):=by
  rcases ha with rfl|rfl|ha
  · rw[show (0:(BitVec width))&&&b=0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw[show q122&&&b=b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl|rfl|hb
    · rw[show a&&&(0:(BitVec width))=0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw[show a&&&q122=a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)
lemma q22 {ws:List (BitVec width)} {a b:(BitVec width)} (ha:q0 ws a) (hb:q0 ws b) : q0 ws (a|||b)\/BSt ws (a|||b):=by
  rcases ha with rfl|rfl|ha
  · rw[show (0:(BitVec width))|||b=b from BitVec.zero_or]
    exact Or.inl hb
  · rw[show q122|||b=q122 from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl|rfl|hb
    · rw[show a|||(0:(BitVec width))=a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw[show a|||q122=q122 from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)
lemma q80 {p ws:List (BitVec width)} (h:∀ w∈p,q0 ws w) (g:Gate) : q0 ws (q79 p g)\/BSt ws (q79 p g):=by
  have hi (i:Nat):=q21 h i;obtain ⟨o,l⟩:=g
  cases o
  · rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact q19 (hi a) (hi b)
  · rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact q22 (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
lemma q20 {ws:List (BitVec width)} {x w:(BitVec width)} (h:q0 ws x) : q0 (ws++[w]) x:=by
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))
lemma q203 (gs:List Gate) (p ws:List (BitVec width)) (n:Nat) (hb:Built roots n ws) (h:∀ w∈p,q0 ws w) : ∃ (k:Nat) (ys:List (BitVec width)),k≤n+gs.length/\Built roots k ys ∧ ∀ w∈q201 gs p,q0 ys w:=by
  induction gs generalizing p ws n with
  | nil=>exact ⟨n,ws,by simp,hb,h⟩
  | cons g gs ih =>
    have finish {k:Nat} {ys:List (BitVec width)} (hn:k≤n+1) (hy:Built roots k ys)
        (hay:∀ w∈p++[q79 p g],q0 ys w) :
        ∃ (t:Nat) (zs:List (BitVec width)),t≤n+(g :: gs).length/\Built roots t zs ∧
          ∀ w∈q201 (g :: gs) p,q0 zs w:=by
      obtain ⟨t,zs,ht,hz,hzmem⟩:=ih _ _ _ hy hay;exact ⟨t,zs,by simp[List.length_cons] at *;omega,hz,hzmem⟩
    by_cases ha:q0 ws (q79 p g)
    · apply finish (k:=n) (ys:=ws) (by omega) hb
      intro w hw;rcases List.mem_append.mp hw with hw|hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs:=(q80 h g).resolve_left ha
      apply finish (k:=n+1) (ys:=ws++[q79 p g]) (by omega) (.add hb hs ha);intro w hw;rcases List.mem_append.mp hw with hw|hw
      · exact q20 (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))
lemma q169 (gs:List Gate) (g:Gate) (roots:List (BitVec width)) : q201 (gs++[g]) roots=q201 gs roots++[q79 (q201 gs roots) g]:=by
  simp[q201,List.foldl_append]
lemma q26 {k:Nat} {ws:List (BitVec width)} (b:Built roots k ws):ws.length=roots.length+k:=by
  induction b with
  | base=>rfl
  | add _ _ _ ih=>simp[ih,Nat.add_assoc]
lemma q180 {ws:List (BitVec width)} {w:(BitVec width)} (step:BSt ws w) : ∃ (a b:(BitVec width)) (isOr:Bool),a∈ws/\b∈ws ∧ w=if isOr then a|||b else a&&&b:=by
  cases step with
  | conj ha hb=>exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb=>exact ⟨_,_,true,ha,hb,rfl⟩
lemma q14 {n:Nat} {C:Circuit} (old:eBn n C) {a b:Nat} {op:GateOp} (aOld:a<n+C.gates.length) (bOld:b<n+C.gates.length) (ne:a≠b) : eBn n ⟨C.gates++[⟨op,[a,b]⟩],0⟩:=by
  intro i hi
  by_cases before:i<C.gates.length
  · have same:gateAt ⟨C.gates++[⟨op,[a,b]⟩],0⟩ i=gateAt C i:=by
      unfold gateAt;simp only[List.getD_eq_getElem?_getD];rw[List.getElem?_append_left before]
    rw[same];exact old i before
  · have eq:i=C.gates.length:=by simp only[List.length_append,List.length_singleton] at hi;omega
    subst i;exact ⟨a,b,by simp[gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
lemma q148 {k:Nat} {ws:List (BitVec width)} (build:Built roots k ws) : ∃ C:Circuit,C.gates.length=k/\q201 C.gates roots=ws ∧ Monotone2 C/\eBn roots.length C:=by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp[Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩:=ih;obtain ⟨a,b,mode,am,bm,equation⟩:=q180 step;obtain ⟨i,hi,v_i⟩:=List.getElem_of_mem am;obtain ⟨j,hj,v_j⟩:=List.getElem_of_mem bm;have oldLength:=q26 prior
    have different:i≠j:=by
      intro same;subst j;have swap:a=b:=v_i.symm.trans v_j
      have eqW:w=a:=by
        rw[← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op:GateOp:=if mode then .or else .and;let g:Gate:=⟨op,[i,j]⟩;let grown:Circuit:=⟨C.gates++[g],0⟩
    have evaluated:q79 ws g=w:=by
      have argI:ws.getD i 0=a:=by
        rw[List.getD_eq_getElem _ _ hi];exact v_i
      have argJ:ws.getD j 0=b:=by
        rw[List.getD_eq_getElem _ _ hj];exact v_j
      rw[equation]
      cases mode <;> simp only[g,op,q79,List.map_cons,List.map_nil,Bool.false_eq_true,
        if_false,if_true,argI,argJ]
    refine ⟨grown,by simp[grown,length],?_,?_,?_⟩
    · change q201 (C.gates++[g]) roots=ws++[w]
      rw[q169,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner|appended
      · exact mono q inner
      · obtain rfl:=List.mem_singleton.mp appended
        cases mode <;> simp[g,op]
    · exact q14 binary (by omega) (by omega) different
lemma q90 {k:Nat} {ws:List (BitVec width)} (program:Built roots k ws) {target:(BitVec width)} (hits:target∈ws) (fresh:target∉roots) (minimal:∀ j<k,¬∃ ys,Built roots j ys/\target∈ys) : 0<k/\ws.getD (roots.length+k-1) 0=target:=by
  cases program with
  | base=>exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen:=q26 run
    have onlyLast:target=w:=by
      rcases List.mem_append.mp hits with older|new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega,?_⟩;have ix:roots.length+(k+1)-1=starting.length:=by omega
    rw[ix,getD_at'];exact onlyLast.symm
def rps {n:Nat} (input:Fin width->Fin n->Bool) (target:(BitVec width)) (C:Circuit):Prop :=
  ∀ p:Fin width,C.eval (List.ofFn (input p))=rBt p.val target
lemma nSm {n:Nat} (input:Fin width->Fin n->Bool) (roots:List (BitVec width)) (length:roots.length=n) (real:∀ p:Fin width,roots.map (rBt p.val)=List.ofFn (input p)) (target:(BitVec width)) (proper:target≠0/\target≠q122/\target∉roots) {C:Circuit} (mono:Monotone2 C) (correct:rps input target C) : ∃ D:Circuit,Monotone2 D/\rps input target D/\D.size≤C.size ∧ eBn n D/\D.output+1=n+D.size ∧ ∀ E:Circuit,Monotone2 E->rps input target E->D.size≤E.size:=by
  classical
  have reaches (F:Circuit) (ok:Monotone2 F) (samples:rps input target F) :
      ∃ k≤F.size,∃ ys,Built roots k ys/\target∈ys:=by
    have output:(q201 F.gates roots).getD F.output 0=target:=by
      apply BitVec.eq_of_getLsbD_eq;intro p hp;let i:Fin width:=⟨p,hp⟩;change rBt p ((q201 F.gates roots).getD F.output 0)=rBt p target;rw[q146,q202 F.gates i roots ok,real i];exact samples i
    obtain ⟨k,ys,upper,run,h⟩:=q203 F.gates roots roots 0
      (Built.base:Built roots 0 roots) (fun _ mem=>Or.inr (Or.inr mem))
    have avail:=q21 h F.output;rw[output] at avail
    exact ⟨k,by simpa[Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩:=reaches C mono correct;let good (k:Nat):=∃ ys,Built roots k ys/\target∈ys;have goodSome:∃ k,good k:=⟨k,ys,run,hit⟩;let k₀:=Nat.find goodSome;have kCap:k₀≤C.size:=(Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap;obtain ⟨ys,run,hit⟩:=Nat.find_spec goodSome;have last:=q90 run hit proper.2.2 (fun _ small=>Nat.find_min goodSome small);obtain ⟨A,len,tab,mono,binary⟩:=q148 run;let D:Circuit:=⟨A.gates,n+k₀-1⟩;have dlen:D.size=k₀:=len;have kpos:0<k₀:=last.1
  have dOut:D.output+1=n+D.size:=by
    change n+k₀-1+1=_;omega
  have same (i:Fin width):D.eval (List.ofFn (input i))=rBt i.val target:=by
    have eq:=q202 A.gates i roots mono;rw[tab,real i] at eq;have value:=congrArg (fun ls:List Bool=>ls.getD (n+k₀-1) false) eq;have hitLast:ys.getD (n+k₀-1) 0=target:=by simpa only [length] using last.2
    rw[← q146,hitLast] at value;exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw[dlen];exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩:=binary j hj;exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩:=reaches E allows answer;have smaller:k₀≤q:=Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩);rw[dlen];exact smaller.trans upper
end G4S
namespace PEqualNP.CMv
open PEqualNP.CircuitLowerBounds
def q67 (n m p i:ℕ):ℕ :=
  if i=n+m then p else if n+m < i then i - 1 else i
def q66 (n:ℕ) (C:Circuit) (m p:ℕ):Circuit :=
  if m<C.gates.length then
    { gates:=C.gates.take m ++
        (C.gates.drop (m+1)).map (fun g=>⟨g.op,g.inputs.map (q67 n m p)⟩)
      output:=q67 n m p C.output }
  else C
end PEqualNP.CMv
namespace G4F.NDW
open PEqualNP.CircuitLowerBounds PEqualNP.CMv
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OBr Finset
def q149 (n m:ℕ) (g:Gate):Gate :=
  ⟨g.op,g.inputs.map (q67 n m 0)⟩
lemma q53 (n m:ℕ) (C:Circuit) (hm:m<C.gates.length) : (q66 n C m 0).gates = C.gates.take m++(C.gates.drop (m+1)).map (q149 n m):=by
  unfold q66;rw[ite_eq_left hm];rfl
lemma q55 (n m:ℕ) (C:Circuit) (hm:m<C.gates.length) : (q66 n C m 0).size+1=C.size:=by
  simp only[Circuit.size,q53 n m C hm,List.length_append,List.length_take,
    List.length_map,List.length_drop]
  omega
lemma q54 (n m:ℕ) (C:Circuit) (hm:m<C.gates.length) (hc:Monotone2 C):Monotone2 (q66 n C m 0):=by
  intro g hg;rw[q53 n m C hm,List.mem_append,List.mem_map] at hg;rcases hg with l|⟨u,hu,rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h:=hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1,by simpa[q149] using h.2⟩
lemma q145 (w:List Bool) (b:Bool) (i:ℕ) : (w++[b]).getD i false = if i<w.length then w.getD i false else if i=w.length then b else false:=by
  simp only[List.getD_eq_getElem?_getD,List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have:1 ≤ i - w.length:=by omega
    rw[List.getElem?_eq_none (by simpa using this)];rfl
lemma q192 (n m:ℕ) (gs:List Gate) (no:∀ g∈gs,n+m∉g.inputs) (before after:List Bool) (lengths:before.length=after.length+1) (loc:n+m≤after.length) (agree:∀ i,i≠n+m->before.getD i false = after.getD (q67 n m 0 i) false) : ∀ i,i≠n+m->(run gs before).getD i false = (run (gs.map (q149 n m)) after).getD (q67 n m 0 i) false:=by
  induction gs generalizing before after with
  | nil=>exact agree
  | cons g gs ih =>
    let b:=g.op.eval (g.inputs.map fun j=>before.getD j false);let c:=(q149 n m g).op.eval ((q149 n m g).inputs.map fun j=>after.getD j false)
    change ∀ i,i≠n+m->(run gs (before++[b])).getD i false =
      (run (gs.map (q149 n m)) (after++[c])).getD (q67 n m 0 i) false
    apply ih (fun g hg=>no g (List.mem_cons_of_mem _ hg)) _ _ (by simp[lengths])
      (by simp;omega)
    have bc:b=c:=by
      simp only[b,c,q149,List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h=>no g List.mem_cons_self (h ▸ hj))
    intro i hi;have he:=agree i hi
    have er:q67 n m 0 i=(if n+m < i then i - 1 else i):=by
      simp[q67,hi]
    rw[q145,q145]
    by_cases early:i<before.length
    · have ee:q67 n m 0 i<after.length:=by
        rw[er]
        split_ifs <;> omega
      simpa only [ite_eq_left early,ite_eq_left ee] using he
    · by_cases here:i=before.length
      · have ee:q67 n m 0 i=after.length:=by
          rw[er]
          split_ifs <;> omega
        rw[ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee];exact bc
      · have ee:after.length<q67 n m 0 i:=by
          rw[er]
          split_ifs <;> omega
        rw[ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
lemma q77 {C:Circuit} {j:ℕ} (hj:j<C.gates.length) : gateAt C j=C.gates[j] :=
  List.getD_eq_getElem _ _ hj
lemma q52 (n m:ℕ) (C:Circuit) (hm:m<C.gates.length) (ho:C.output≠n+m) (no:∀ j<C.gates.length,n+m∉(gateAt C j).inputs) (xs:List Bool) (len:xs.length=n) : C.eval xs=(q66 n C m 0).eval xs:=by
  let pre:=C.gates.take m;let gs:=C.gates.drop (m+1);let a:=run pre xs;let b:=C.gates[m].op.eval (C.gates[m].inputs.map fun i=>a.getD i false)
  have alen:a.length=n+m:=by
    simp[a,pre,q168,len,Nat.min_eq_left hm.le]
  have gc:C.gates=(pre++[C.gates[m]])++gs:=by
    simp[pre,gs]
  have old:run C.gates xs=run gs (a++[b]):=by
    rw[gc]
    have happ (l r:List Gate):run (l++r) xs=run r (run l xs):=by
      simp[run,List.foldl_append]
    rw[happ,q169]
  have new:run (q66 n C m 0).gates xs=run (gs.map (q149 n m)) a:=by
    simp[q53 n m C hm,run,List.foldl_append,gs,a,pre]
  have out:(q66 n C m 0).output=q67 n m 0 C.output:=by
    simp[q66,hm]
  have noSuffix:∀ g∈gs,n+m∉g.inputs:=by
    intro g hg;obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hg
    have small:m+1+j<C.gates.length:=by
      change j<(C.gates.drop (m+1)).length at hj;rw[List.length_drop] at hj;omega
    have no':=no (m+1+j) small;rw[q77 small] at no';simpa only [gs,List.getElem_drop] using no'
  have inputAgree:∀ i,i≠n+m->(a++[b]).getD i false =
      a.getD (q67 n m 0 i) false:=by
    intro i hi;rw[q145,alen]
    by_cases h:i<n+m
    · simp[h,hi,q67,show ¬n+m < i by omega]
    · rw[ite_eq_right h,ite_eq_right hi,q67,ite_eq_right hi,ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (q66 n C m 0).gates xs).getD (q66 n C m 0).output false
  rw[old,new,out];exact q192 n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
lemma q51 (n m:ℕ) (C:Circuit) (hm:m<C.gates.length) (shape:eBn n C) (no:∀ j<C.gates.length,n+m∉(gateAt C j).inputs) : eBn n (q66 n C m 0):=by
  let D:=q66 n C m 0;have len:D.gates.length+1=C.gates.length:=q55 n m C hm
  have gs:D.gates=C.gates.take m++(C.gates.drop (m+1)).map (q149 n m) :=
    q53 n m C hm
  intro j hj;change j<D.gates.length at hj
  by_cases pre:j<m
  · have old:j<C.gates.length:=by omega
    have eq:gateAt D j=gateAt C j:=by
      have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (q149 n m)).length:=by
        rwa[← gs]
      change D.gates.getD j ⟨.or,[]⟩=gateAt C j
      rw[gs,List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa[List.length_take,Nat.min_eq_left hm.le] using pre),
        List.getElem_take,q77 old]
    rw[eq];exact shape j old
  · have old:j+1<C.gates.length:=by omega
    have eq:gateAt D j=q149 n m (gateAt C (j+1)):=by
      have after:(C.gates.take m).length≤j:=by simp[List.length_take];omega
      have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (q149 n m)).length:=by
        rwa[← gs]
      change D.gates.getD j ⟨.or,[]⟩=q149 n m (gateAt C (j+1))
      rw[gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
        List.getElem_map,List.getElem_drop,q77 old]
      congr 2
      simp only[List.length_take,Nat.min_eq_left hm.le];omega
    obtain ⟨a,b,hp,ha,hb,hab⟩:=shape (j+1) old;have an:a≠n+m:=fun e=>no _ old (by simp[hp,← e]);have bn:b≠n+m:=fun e=>no _ old (by simp[hp,← e]);refine ⟨q67 n m 0 a,q67 n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs=_
      rw[eq];change ((gateAt C (j+1)).inputs.map _)=_;rw[hp];rfl
    · unfold q67
      split_ifs <;> omega
    · unfold q67
      split_ifs <;> omega
    · unfold q67
      split_ifs <;> omega
lemma q68 {n:ℕ} {C:Circuit} (hm:Monotone2 C) (hs:eBn n C) (last:C.output+1=n+C.size) (m:ℕ) (bound:m<C.gates.length) (notOutput:C.output≠n+m) (unused:∀ j<C.gates.length,n+m∉(gateAt C j).inputs) : ∃ D:Circuit,D.size+1=C.size/\Monotone2 D/\eBn n D ∧ D.output+1=n+D.size/\∀ xs:List Bool,xs.length=n->C.eval xs=D.eval xs:=by
  let D:=q66 n C m 0;have sizes:D.size+1=C.size:=q55 n m C bound
  have above:n+m<C.output:=by
    change m<C.size at bound;omega
  refine ⟨D,sizes,q54 n m C bound hm,q51 n m C bound hs unused,?_,?_⟩
  · have output:D.output=C.output - 1:=by
      simp[D,q66,bound,q67,notOutput,above]
    omega
  · exact q52 n m C bound notOutput unused
lemma aUM {n:ℕ} {C:Circuit} {P:Circuit->Prop} (hm:Monotone2 C) (hs:eBn n C) (last:C.output+1=n+C.size) (inUse:∀ w<n,w≠C.output->∃ j<C.gates.length,w∈(gateAt C j).inputs) (preserve:∀ D:Circuit,(∀ xs:List Bool,xs.length=n->C.eval xs=D.eval xs)->P D) (minimal:∀ D:Circuit,Monotone2 D->eBn n D → D.output+1=n+D.size->P D->C.size≤D.size) : ∀ w<n+C.size,w≠C.output->∃ j<C.gates.length,w∈(gateAt C j).inputs:=by
  intro w hw hne
  by_cases h:w<n
  · exact inUse w h hne
  · by_contra! no
    let m:=w-n;have eq:n+m=w:=by dsimp[m];omega
    have small:m<C.gates.length:=by change m<C.size;omega
    obtain ⟨D,ds,dm,db,dl,same⟩ :=
      q68 hm hs last m small (by omega) (by simpa[eq] using no)
    have mc:=minimal D dm db dl (preserve D same);omega
lemma q195 {N:ℕ} (D:OC N) {v:Fin N} (no:∀ t,v∉D.prs t) {P Q:Finset (Fin N)} (same:∀ w,w≠v->(w∈P↔w∈Q)) : ∀ w,w≠v->D.value P w=D.value Q w:=by
  intro w
  induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h:w∈D.input
    · rw[D.inV _ _ h,D.inV _ _ h,decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu;exact ih u (D.erl hu) (fun e=>no w (e ▸ hu))
lemma q144 {C:Circuit} {hm:Monotone2 C} {hs:eBn 12 C} (w:Wire 12 C) (small:w.val<12):w∈(tOr 12 C hm hs).input:=by
  change w∈Finset.univ.filter (fun t:Wire 12 C=>t.val<12);simp[small]
lemma q136 {C:Circuit} {hm:Monotone2 C} {hs:eBn 12 C} {w t:Wire 12 C} (h:w∈(tOr 12 C hm hs).prs t) : w.val∈(gateAt C (t.val - 12)).inputs:=by
  change w∈(if t.val<12 then ∅
    else Finset.univ.filter (fun v:Wire 12 C=>v.val∈(gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h
lemma eIn {A:Fin 6->Fin 6->Bool} {C:Circuit} (hm:Monotone2 C) (hs:eBn 12 C) (ho:C.output<12+C.size) (rep:Represents A C) (rowOff:∀ r,∃ c,A r c=false) (colOff:∀ c,∃ r,A r c=false) (rowOn:∀ r,∃ c,A r c=true) (colOn:∀ c,∃ r,A r c=true) (w:ℕ) (small:w<12) (wo:w≠C.output) : ∃ j<C.gates.length,w∈(gateAt C j).inputs:=by
  let D:=tOr 12 C hm hs;let v:Wire 12 C:=⟨w,by omega⟩;let o:Wire 12 C:=⟨C.output,ho⟩;have ne:o≠v:=fun e=>wo (congrArg Fin.val e).symm;have one:=q126 hm hs ho rep rowOff colOff
  by_contra! hn
  have no:∀ t,v∉D.prs t:=by
    intro t hit
    have ht:¬ t.val<12:=by
      intro h;rw[D.inP _ (q144 t h)] at hit;simp at hit
    have hit':=q136 (hm:=hm) (hs:=hs) hit;have lim:=t.isLt;change t.val<12+C.gates.length at lim;exact hn _ (by omega) hit'
  have compare (a b:Wire 12 C) (h1:v=a) :
      D.value {a,b} o=D.value {b} o:=by
    apply q195 D no _ o ne;intro u hu;have ux:u≠a:=fun eq=>hu (eq.trans h1.symm);simp[ux]
  by_cases r:w<6
  · let i:Fin 6:=⟨w,r⟩
    obtain ⟨j,yes⟩:=rowOn i;have val:=oOP hm hs ho i j;rw[rep,yes] at val;have sing:=one (cLf C j) (q144 _ (by simp[cLf,iLf];omega));have same:=compare (rLf C i) (cLf C j) (Fin.ext rfl);exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j:Fin 6:=⟨w-6,by omega⟩
    obtain ⟨i,yes⟩:=colOn j;have val:=oOP hm hs ho i j;rw[rep,yes] at val;have sing:=one (rLf C i) (q144 _ (by simp[rLf,iLf];omega));have e:v=cLf C j:=Fin.ext (by simp[v,cLf,iLf,j];omega);have same:=compare (cLf C j) (rLf C i) e
    have perm:({cLf C j,rLf C i}:Finset (Wire 12 C)) =
        {rLf C i,cLf C j}:=by rw[Finset.pair_comm]
    rw[perm] at same;exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
end G4F.NDW
namespace G4F
open Finset
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
def uses (pred:V->Finset V) (v:V):Finset V :=
  univ.filter fun w=>v∈pred w
def q91 (pred:V->Finset V) (wires:Finset V):Finset V :=
  univ.filter fun w=>w∉wires/\∃ v∈wires,v∈pred w
lemma q181 (pred:V->Finset V) (wires:Finset V) : (∑ v∈wires,(uses pred v).card) = ∑ w:V,(pred w∩wires).card:=by
  classical
  calc
    _=∑ v∈wires,∑ w:V,if v∈pred w then 1 else 0:=by
      simp[uses,sum_boole]
    _=∑ w:V,∑ v∈wires,if v∈pred w then 1 else 0:=Finset.sum_comm
    _=_:=by
      apply sum_congr rfl;intro w _;rw[sum_boole];apply congrArg Finset.card
      ext v
      simp[and_comm]
lemma q92 (pred:V->Finset V) (wires:Finset V) {source:V} (hs:source∈wires) (reachable:∀ v∈wires,v≠source->(pred v∩wires).Nonempty) : (q91 pred wires).card≤1+∑ v∈wires,((uses pred v).card - 1):=by
  classical
  let boundary:=q91 pred wires
  have dis:Disjoint wires boundary:=by
    rw[Finset.disjoint_left];intro w hw hb;exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard:boundary.card≤∑ v∈boundary,(pred v∩wires).card:=by
    have h:=sum_le_sum (s:=boundary) (f:=fun _=>1) (g:=fun v=>(pred v∩wires).card)
      (fun a ha=>by
        obtain ⟨a',ha',hpred⟩:=(Finset.mem_filter.mp ha).2.2;exact card_pos.mpr ⟨a',mem_inter.mpr ⟨hpred,ha'⟩⟩)
    simpa using h
  have wiresCard:wires.card - 1≤∑ v∈wires,(pred v∩wires).card:=by
    have h:=sum_le_sum (s:=wires.erase source) (f:=fun _=>1)
      (g:=fun v=>(pred v∩wires).card)
      (fun v hv=>card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k:=sum_le_sum_of_subset (f:=fun v=>(pred v∩wires).card) (erase_subset source wires);simpa[card_erase_of_mem hs] using h.trans k
  have both:=sum_le_sum_of_subset (f:=fun v=>(pred v∩wires).card)
    (subset_univ (wires∪boundary))
  rw[sum_union dis,← q181 pred wires] at both
  have outSum:(∑ v∈wires,(uses pred v).card) ≤
      (∑ v∈wires,((uses pred v).card - 1))+wires.card:=by
    rw[card_eq_sum_ones wires,← sum_add_distrib];exact sum_le_sum (fun w _=>by omega)
  have:(q91 pred wires).card=boundary.card:=rfl
  have psG:0<wires.card:=card_pos.mpr ⟨source,hs⟩;omega
end G4F
namespace G4F
open Finset
open scoped BigOperators
lemma q110 {V:Type} [Fintype V] [DecidableEq V] {pred:V->Finset V} {A:Finset V} {w:V} : w∈q91 pred A↔w∉A/\∃ v∈A,v∈pred w:=by
  simp[q91]
namespace OC
variable {N:Nat} {D:OC N}
lemma pPC {g a b:Fin N} (ha:a∈D.prs g) (hb:b∈D.prs g) (hne:a≠b) : D.prs g={a,b}:=by
  have hgi:g∉D.input:=fun h=>by simp[D.inP _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only[mem_insert,mem_singleton] at hv;rcases hv with rfl|rfl
    · exact ha
    · exact hb
  · rw[D.pCd _ hgi]
    simp[hne]
namespace Spr
variable (S:D.Spr)
noncomputable def excess (_S:D.Spr):Nat :=
  ∑ w:Fin N,(D.outdeg w - 1)
lemma exC (hn:0<N) : S.excess+(N - 1)=2*(N - D.input.card):=by
  classical
  have hsum:=q181 D.prs (univ:Finset (Fin N));change (∑ w:Fin N,D.outdeg w)=_ at hsum;simp only[inter_univ] at hsum
  have gateDec:∀ w,(D.prs w).card=if w∈D.input then 0 else 2:=by
    intro w
    by_cases hw:w∈D.input
    · simp[hw,D.inP _ hw]
    · simp[hw,D.pCd _ hw]
  have totalOut:(∑ w:Fin N,D.outdeg w)=2*(N - D.input.card):=by
    rw[hsum]
    simp_rw[gateDec]
    rw[sum_ite];simp[filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]
  let nonoutput:Finset (Fin N):=univ.erase S.output;have output0:D.outdeg S.output=0:=by simp[outdeg,S.outputNoUsers]
  have hrem1:=sum_erase_add univ (fun w:Fin N=>D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2:=sum_erase_add univ D.outdeg (mem_univ S.output);simp only[output0,Nat.zero_sub,Nat.add_zero] at hrem1 hrem2
  have hs:(∑ x∈nonoutput,(D.outdeg x - 1))+nonoutput.card =
      ∑ x∈nonoutput,D.outdeg x:=by
    rw[card_eq_sum_ones nonoutput,← sum_add_distrib];apply sum_congr rfl;intro w hw;have pos:=S.eWU w (ne_of_mem_erase hw);simpa using Nat.sub_add_cancel (show 1≤D.outdeg w by omega)
  have hnon:nonoutput.card=N - 1:=by simp[nonoutput]
  unfold excess;rw[←hrem1,←hnon,hs,hrem2,totalOut]
def active (_S:D.Spr) (x:Fin N):Finset (Fin N) :=
  univ.filter fun w=>D.value {x} w=true
lemma aEq {x w}:w∈S.active x↔D.value {x} w=true:=by
  simp[active]
lemma aPn {x} (hx:x∈D.input) : ∀ w∈S.active x,w≠x->(D.prs w∩S.active x).Nonempty:=by
  intro w hw hne;have val:=S.aEq.mp hw
  have hin:w∉D.input:=by
    intro q;simpa[D.inV _ _ q,hne] using val
  rw[D.gtV _ _ hin] at val
  cases p:D.isOr w
  · simp[p] at val
    obtain ⟨v,hv⟩:=card_pos.mp (by rw[D.pCd _ hin];decide:0<(D.prs w).card);exact ⟨v,mem_inter.mpr ⟨hv,S.aEq.mpr (val _ hv)⟩⟩
  · simp[p] at val
    obtain ⟨v,hv,yes⟩:=val;exact ⟨v,mem_inter.mpr ⟨hv,S.aEq.mpr yes⟩⟩
lemma bBE {x} (hx:x∈D.input) (T:Finset (Fin N)) (ht:∀ w∈T,2≤D.outdeg w) : (q91 D.prs (S.active x)).card≤1+(S.active x∩T).card+(S.excess - T.card):=by
  classical
  have hxact:x∈S.active x:=by
    simp[active,D.inV _ _ hx]
  have general:=q92 D.prs (S.active x)
    (source:=x) hxact (S.aPn hx)
  change (q91 D.prs (S.active x)).card ≤
    1+∑ w∈S.active x,(D.outdeg w - 1) at general
  let fee (w:Fin N):Nat:=if w∈T then 1 else 0;let rmd (w:Fin N):Nat:=D.outdeg w - 1 - fee w
  have split (A:Finset (Fin N)) :
      (∑ w∈A,(D.outdeg w - 1))=(A∩T).card+∑ w∈A,rmd w:=by
    have pieces (w:Fin N):D.outdeg w - 1=fee w+rmd w:=by
      by_cases hT:w∈T
      · have pos:=ht w hT
        simp only[fee,hT,ite_true,rmd];omega
      · simp[fee,hT,rmd]
    simp_rw[pieces]
    rw[sum_add_distrib]
    have check:A.filter (fun w=>w∈T)=A∩T:=by
      ext w
      simp
    congr 1
    simp only[fee,sum_boole,check,Nat.cast_id]
  have limits:=sum_le_sum_of_subset (f:=rmd) (subset_univ (S.active x));have total:=split univ;change S.excess=_ at total;rw[univ_inter] at total;rw[split] at general;omega
instance decidableAdj (v w):Decidable (S.Adj v w):=by
  unfold Adj
  infer_instance
noncomputable instance decidableBranch (w):Decidable (S.Branch w):=by
  unfold Branch
  infer_instance
noncomputable def bRp (R:Finset (Fin N)):Finset (Fin N) :=
  R.filter S.Branch
noncomputable def unbranchReps (R:Finset (Fin N)):Finset (Fin N) :=
  R.filter fun w=>¬ S.Branch w
def dmn (R:Finset (Fin N)) (v w:Fin N):Prop :=
  ∀ z∈R,S.Adj w z->S.Adj v z
instance decidableDominates (R) (v w):Decidable (S.dmn R v w):=by
  unfold dmn
  infer_instance
noncomputable def dmd (R:Finset (Fin N)) (v:Fin N):Finset (Fin N) :=
  ((S.bRp R).erase v).filter (S.dmn R v)
noncomputable def uNb (R:Finset (Fin N)) (v:Fin N):Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)
noncomputable def bWr (R:Finset (Fin N)):Finset (Fin N) :=
  (S.bRp R).image D.eW
lemma bCE {R:Finset (Fin N)} (separate:∀ {v w},v∈R->w∈R->D.eW v=D.eW w->v=w) : (S.bRp R).card≤S.excess:=by
  classical
  let T:=S.bWr R
  have same:T.card=(S.bRp R).card:=by
    apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid:T.card≤∑ w∈T,(D.outdeg w - 1):=by
    rw[card_eq_sum_ones T];apply sum_le_sum;intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp hw;have take:2≤D.outdeg (D.eW v):=(mem_filter.mp hv).2;omega
  rw[←same];exact paid.trans (sum_le_sum_of_subset (f:=fun w=>D.outdeg w - 1) (subset_univ T))
lemma active_branch_card {R:Finset (Fin N)} (sub:R⊆D.input) {x:Fin N} : (S.active x∩S.bWr R).card≤1+(S.dmd R x).card:=by
  classical
  have inc:S.active x∩S.bWr R⊆(insert x (S.dmd R x)).image D.eW:=by
    intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp (mem_inter.mp hw).2;have vi:v∈D.input:=sub ((mem_filter.mp hv).1);have sig:=S.aEq.mp (mem_inter.mp hw).1;have dom:S.dmn R x v:=fun z _ hvz=>S.sDm vi sig z hvz;apply mem_image.mpr;refine ⟨v,?_,rfl⟩
    by_cases e:v=x
    · simp[e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
lemma bCC {R:Finset (Fin N)} (sub:R⊆D.input) {v:Fin N} (hv:v∈R) : (q91 D.prs (S.active v)).card≤2+(S.dmd R v).card+(S.excess - (S.bWr R).card):=by
  have hT:∀ w∈S.bWr R,2≤D.outdeg w:=by
    intro w hw;obtain ⟨x,hx,rfl⟩:=mem_image.mp hw;exact (mem_filter.mp hx).2
  have hi:=S.bBE (sub hv) _ hT;have hc:=S.active_branch_card sub (x:=v);omega
def nNE (R:Finset (Fin N)) (v:Fin N):Prop :=
  ∃ p∈S.bRp R,S.Adj v p/\∀ u∈S.uNb R v,¬ S.dmn R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.nNE R v):=by
  unfold nNE
  infer_instance
lemma bER {R:Finset (Fin N)} (sub:R⊆D.input) (separate:∀ {v w},v∈R->w∈R->D.eW v=D.eW w->v=w) {v:Fin N} (hv:v∈R) : (S.uNb R v).card+(if S.nNE R v then 1 else 0)≤(q91 D.prs (S.active v)).card:=by
  classical
  let U:=S.uNb R v;let L:=q91 D.prs (S.active v);have hvI:=sub hv
  have parts (u:Fin N) (hu:u∈U):u∈R/\¬S.Branch u/\S.Adj v u:=by
    obtain ⟨h₁,h₂⟩:=mem_filter.mp hu;obtain ⟨hu,hn⟩:=mem_filter.mp h₁;exact ⟨hu,hn,h₂⟩
  have found (u:Fin N) (hu:u∈U):∃ g,D.AEx u g :=
    S.fAE (sub (parts u hu).1) (parts u hu).2.1 hvI (S.aSy (parts u hu).2.2)
  let ex (u:Fin N):Fin N:=if h:u∈U then Classical.choose (found u h) else v
  have hx (u:Fin N) (hu:u∈U):D.AEx u (ex u):=by
    simp only[ex,dif_pos hu];exact Classical.choose_spec (found u hu)
  have hsub:U.image ex⊆L:=by
    intro w hw;obtain ⟨u,hu,rfl⟩:=mem_image.mp hw;have hi:=parts u hu;obtain ⟨off,z,hz,on⟩:=S.single_exit_boundary (sub hi.1) hvI (S.aSy hi.2.2) (hx u hu);apply q110.mpr;refine ⟨?_,z,S.aEq.mpr on,hz⟩;intro yes;exact Bool.false_ne_true (off.symm.trans (S.aEq.mp yes))
  have hsame:(U.image ex).card=U.card:=by
    apply card_image_of_injOn;intro a ha b hb hab;have hA:=parts a ha;have hB:=parts b hb;apply separate hA.1 hB.1;have exB:D.AEx b (ex a):=hab.symm ▸ hx b hb;exact S.sEI hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card+(if S.nNE R v then 1 else 0)≤L.card
  by_cases need:S.nNE R v
  · rw[if_pos need]
    obtain ⟨p,hp,hvp,hn⟩:=need;have hpI:p∈D.input:=sub ((mem_filter.mp hp).1);obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩:=S.first_meet hvI hpI hvp
    have hg:g∈L:=by
      apply q110.mpr;refine ⟨?_,a,S.aEq.mpr ona,ha⟩;intro yes;exact Bool.false_ne_true (off.symm.trans (S.aEq.mp yes))
    have fresh:g∉U.image ex:=by
      intro same;obtain ⟨u,hu,eq⟩:=mem_image.mp same;have exit:D.AEx u g:=eq ▸ hx u hu;have m:=D.ePr exit;rw[pPC ha hb diff,mem_insert,mem_singleton] at m;have uh:=parts u hu;rcases m with ea|eb
      · have vu:D.value {v} (D.eW u)=true:=ea.symm ▸ ona
        exact S.sNA (sub uh.1) hvI vu (S.aSy uh.2.2)
      · have pu:D.value {p} (D.eW u)=true:=eb.symm ▸ onb
        apply (hn _ hu);exact fun z _ huz=>S.sDm (sub uh.1) pu z huz
    have ct:=card_le_card (insert_subset hg hsub);rw[card_insert_of_notMem fresh,hsame] at ct;exact ct
  · have facts:=card_le_card hsub
    rw[hsame] at facts;simpa[need] using facts
lemma bGN {R:Finset (Fin N)} (sub:R⊆D.input) (separate:∀ {v w},v∈R->w∈R->D.eW v=D.eW w->v=w) {v:Fin N} (hv:v∈R) : (S.uNb R v).card+(if S.nNE R v then 1 else 0)≤2+(S.dmd R v).card+(S.excess - (S.bRp R).card):=by
  have hi:=S.bER sub separate hv;have hc:=S.bCC sub hv
  have eq:(S.bWr R).card=(S.bRp R).card:=by
    apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw[eq] at hc;exact hi.trans hc
end Spr
end OC
end G4F
namespace G4N
abbrev Mtc:=List (Nat×Nat)
abbrev Graph:=List Nat
def q96 (xs:List Nat):Nat:=xs.foldl (fun acc i=>acc|||(1<<<i)) 0
def q47 (n w:Nat):Nat:=(List.range n).countP w.testBit
def q111 (n w:Nat):List Nat:=(List.range n).filter w.testBit
def locate (cls:List Nat) (v:Nat):Nat:=(cls.findIdx? (fun s=>s.testBit v)).getD 0
def full (n:Nat):Nat:=(1<<<n)-1
def q117 (graph:Graph) (v:Nat):Nat:=graph.getD v 0
def q125 (n v:Nat):Nat:=full n^^^(1<<<v)
def q141 (g z:Graph) (b r:Nat):Bool :=
  (q117 g r&&&(q117 z b|||(1<<<b))) == 0
def pays (g z:Graph) (u limit:Nat):Bool :=
  let n:=g.length;let b:=full n^^^u;let bCount:=q47 n b
  bCount≤limit&&(q111 n b).all fun v =>
    let peers:=((q111 n (b&&&q125 n v)).filter (q141 g z v)).length;let demand:=q111 n (q117 g v&&&u)
    let branchEdge:=(q111 n (q117 g v&&&b)).any (fun w =>
      demand.all (fun j=>!q141 g z w j))
    demand.length+(if branchEdge then 1 else 0)≤2+(limit-bCount)+peers
def q15 (n:Nat) (arcs:List (Nat×Nat)):Graph :=
  (List.range n).map (fun i=>arcs.foldl
    (fun acc (a,b)=>if a == i then acc|||(1<<<b)
      else if b == i then acc|||(1<<<a) else acc) 0)
def q43 (g:Graph):Graph :=
  g.map (fun mask=>full g.length^^^mask)
end G4N
namespace G4N
lemma q123 (p q:Nat):(1<<<p).testBit q=decide (q=p):=by
  apply Bool.eq_iff_iff.mpr
  simp only[Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega
lemma q113 {n m q:Nat}:q∈q111 n m↔q<n/\m.testBit q=true:=by
  simp[q111]
lemma q112 (n m:Nat):(q111 n m).length=q47 n m:=by
  simp[q111,q47,List.countP_eq_length_filter]
lemma q95 (l:List Nat) (i acc:Nat) : (l.foldl (fun acc a=>acc|||(1<<<a)) acc).testBit i = (acc.testBit i||decide (i∈l)):=by
  induction l generalizing acc with
  | nil=>simp
  | cons a l ih =>
    rw[List.foldl_cons,ih,Nat.testBit_or,q123];simp[Bool.or_assoc]
lemma q98 (l:List Nat) (i:Nat):(q96 l).testBit i=decide (i∈l):=by
  simp[q96,q95]
def q187 (i acc:Nat) (e:Nat×Nat):Nat :=
  if e.1=i then acc|||(1<<<e.2) else if e.2=i then acc|||(1<<<e.1) else acc
def q62 (i j:Nat) (e:Nat×Nat):Prop :=
  (e.1=i/\e.2=j)\/(e.2=i/\e.1=j)
instance endpointDecidable (i j:Nat) (e:Nat×Nat) :
    Decidable (q62 i j e):=by
  unfold q62
  infer_instance
lemma q188 (i j acc:Nat) (e:Nat×Nat) : (q187 i acc e).testBit j=(acc.testBit j||decide (q62 i j e)):=by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc|||(1<<<b) else if b=i then acc|||(1<<<a) else acc).testBit j) =
    (acc.testBit j||decide (q62 i j (a,b)))
  by_cases h₁:a=i
  · have eq:(j=b)↔q62 i j (a,b):=by
      unfold q62
      dsimp
      omega
    rw[if_pos h₁,Nat.testBit_or,q123,decide_eq_decide.mpr eq]
  · by_cases h₂:b=i
    · have eq:(j=a)↔q62 i j (a,b):=by
        unfold q62
        dsimp
        omega
      rw[if_neg h₁,if_pos h₂,Nat.testBit_or,q123,decide_eq_decide.mpr eq]
    · have neq:¬ q62 i j (a,b):=by
        unfold q62
        dsimp
        omega
      simp[h₁,h₂,neq]
lemma q17 (l:List (Nat×Nat)) (i j acc:Nat) : (l.foldl (q187 i) acc).testBit j = (acc.testBit j||l.any (fun e=>decide (q62 i j e))):=by
  induction l generalizing acc with
  | nil=>simp
  | cons e t ih =>
    rw[List.foldl_cons,ih,q188,Bool.or_assoc,List.any_cons]
lemma q18 {n i j:Nat} (l:List (Nat×Nat)) (h:i<n) : (q117 (q15 n l) i).testBit j=true ↔ ∃ e∈l,(e.1=i/\e.2=j)\/(e.2=i/\e.1=j):=by
  have g:q117 (q15 n l) i=l.foldl (q187 i) 0:=by
    unfold q117;rw[List.getD_eq_getElem _ _ (by simp[q15,h])];simp[q15] <;> (congr 1 <;> rfl)
  simp[g,q17,q62]
end G4N
namespace G4N
def arc (g:Graph) (p q:Nat):Bool:=(q117 g p).testBit q
def q130 (g z:Graph) (p q:Nat):Bool :=
  arc g p q&&!(q111 g.length (q117 g p)).all (fun u =>
    (q117 g q&&&(q117 z u|||(1<<<u))) == 0)
def cMsk (g z:Graph):Graph :=
  (List.range g.length).map fun p =>
    q96 ((List.range g.length).filter fun q=>q130 g z p q||q130 g z q p)
def q27 (g fbn:Graph) (p chosen:Nat):Bool :=
  let ns:=q117 g p&&&chosen
  (q117 fbn p&&&chosen) == 0 &&
    (ns == 0 ||
      ((ns&&&(ns - 1)) == 0&&(q117 g ns.log2&&&chosen) == 0))
def grow (g fbn:Graph):Nat->Nat->Nat->Nat->List Nat
  | 0,_,_,chosen=>[chosen]
  | rem+1,p,skip,chosen =>
    (if q27 g fbn p chosen then
      grow g fbn rem (p+1) skip (chosen|||(1<<<p))
    else []) ++
    (if skip=0 then [] else grow g fbn rem (p+1) (skip-1) chosen)
def pFs (g z:Graph) (cap:Nat):List Nat :=
  (grow g (cMsk g z) g.length 0 cap 0).filter (fun u=>pays g z u cap)
def q45 (bits:List Bool) (p chosen:Nat):Nat :=
  match bits with
  | []=>chosen
  | use :: rest=>q45 rest (p+1) (if use then chosen|||(1<<<p) else chosen)
def q193 (g bad:Graph) (bits:List Bool) (p chosen:Nat):Prop :=
  match bits with
  | []=>True
  | use :: rest =>
    if use then
      q27 g bad p chosen=true/\q193 g bad rest (p+1) (chosen|||(1<<<p))
    else q193 g bad rest (p+1) chosen
lemma q86 (g bad:Graph) (bits:List Bool) (p chosen skip:Nat) (budget:bits.count false≤skip) (follows:q193 g bad bits p chosen) : q45 bits p chosen∈grow g bad bits.length p skip chosen:=by
  induction bits generalizing p chosen skip with
  | nil=>simp[q45,grow]
  | cons x xs ih =>
    cases x
    · have psG:skip≠0:=by simp at budget;omega
      simp only[List.count_cons_self,List.length_cons] at budget ⊢;simp only[q45,grow,Bool.false_eq_true,↓reduceIte,if_neg psG];apply List.mem_append_right;apply ih
      · omega
      · simpa[q193] using follows
    · have h:q27 g bad p chosen=true ∧
          q193 g bad xs (p+1) (chosen|||(1<<<p)):=by
        simpa[q193] using follows
      simp only[List.count_cons,Bool.false_eq_true,beq_false,List.length_cons] at budget ⊢;simp only[q45,grow,↓reduceIte,if_pos h.1];apply List.mem_append_left;apply ih
      · simpa using budget
      · exact h.2
end G4N
namespace G4N
lemma q12 {m:Nat} {l:List Nat} (h:∀ i∈l,m.testBit i=false):m&&&q96 l=0:=by
  apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,q98]
  by_cases p:i∈l
  · simp[p,h i p]
  · simp[p]
lemma q11 {m:Nat} {l:List Nat} {q:Nat} (hq:q∈l) (on:m.testBit q=true) (unique:∀ i∈l,m.testBit i=true->i=q) : m&&&q96 l=1<<<q:=by
  apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw[Nat.testBit_and,q98,q123];simp only[Bool.and_eq_true,decide_eq_true_eq];exact ⟨fun ⟨h₁,h₂⟩=>unique i h₂ h₁,fun e=>e.symm ▸ ⟨on,hq⟩⟩
lemma q28 (g fbn:Graph) (p:Nat) (sld:List Nat) (compatible:∀ q∈sld,(q117 fbn p).testBit q=false) (oneNbr:∀ q∈sld,∀ r∈sld,arc g p q=true->arc g p r=true->q=r) (disconnected:∀ q∈sld,arc g p q=true->∀ r∈sld,arc g q r=false) : q27 g fbn p (q96 sld)=true:=by
  have noBad:=q12 compatible;unfold q27
  dsimp
  rw[noBad]
  by_cases h:∃ q∈sld,arc g p q=true
  · obtain ⟨q,hq,hx⟩:=h
    have sq:=q11 hq hx (fun r hr hy=>oneNbr _ hr _ hq hy hx)
    have sg:(1<<<q:Nat)&&&((1<<<q) - 1)=0:=by
      simp[Nat.shiftLeft_eq]
    have ln:(1<<<q:Nat).log2=q:=by simp[Nat.shiftLeft_eq,Nat.log2_two_pow]
    have qnone:=q12 (disconnected q hq hx);simp[sq,sg,ln,qnone]
  · have zero:q117 g p&&&q96 sld=0:=by
      apply q12;intro q hq;apply Bool.eq_false_iff.mpr;intro yes;exact h ⟨q,hq,yes⟩
    simp[zero]
def q175:Nat->List Bool->List Nat
  | _,[]=>[]
  | p,b::bs=>if b then p :: q175 (p+1) bs else q175 (p+1) bs
lemma q97 (a b:List Nat):q96 (a++b)=q96 a|||q96 b:=by
  apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;simp[q98]
lemma q100 (p:Nat):q96 [p]=1<<<p:=by
  simp[q96]
lemma q101 (l:List Nat) (p:Nat):q96 (l++[p])=q96 l|||(1<<<p):=by
  rw[q97,q100]
lemma q46 (bits:List Bool) (p:Nat) (prior:List Nat) : q45 bits p (q96 prior)=q96 (prior++q175 p bits):=by
  induction bits generalizing p prior with
  | nil=>simp[q45,q175]
  | cons b tail ih =>
    cases b
    · simp[q45,q175,ih]
    · simp only[q45,q175,ite_true,← q101,ih]
      rw[List.append_assoc];rfl
lemma q194 (g bad:Graph) (bits:List Bool) (p:Nat) (prior:List Nat) (R:Nat->Prop) (prev:∀ q∈prior,q<p/\R q) (future:∀ q∈q175 p bits,R q) (can:∀ r,R r->∀ known:List Nat,(∀ q∈known,q<r/\R q) → q27 g bad r (q96 known)=true) : q193 g bad bits p (q96 prior):=by
  induction bits generalizing p prior with
  | nil=>trivial
  | cons b tail ih =>
    cases b
    · change q193 g bad tail (p+1) (q96 prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩:=prev q hq;exact ⟨by omega,hRq⟩
      · exact future
    · change q27 g bad p (q96 prior)=true ∧
        q193 g bad tail (p+1) (q96 prior|||(1<<<p))
      have hp:R p:=future p (by simp[q175]);refine ⟨can p hp prior prev,?_⟩;rw[← q101];apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h|h
        · obtain ⟨h0,hR⟩:=prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl:=List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq=>future q (by simp[q175,hq])
lemma q87 (g bad:Graph) (bits:List Bool) (cap:Nat) (R:Nat->Prop) (budget:bits.count false≤cap) (future:∀ q∈q175 0 bits,R q) (can:∀ p,R p->∀ prior:List Nat,(∀ q∈prior,q<p/\R q) → q27 g bad p (q96 prior)=true) : q96 (q175 0 bits)∈grow g bad bits.length 0 cap 0:=by
  have steps:=q194 g bad bits 0 [] R (by simp) future can;have yes:=q86 g bad bits 0 (q96 []) cap budget steps;rw[q46] at yes;simpa[q96] using yes
lemma q176 (p count:Nat) (f:Nat->Bool) : q175 p ((List.range' p count).map f)=(List.range' p count).filter f:=by
  induction count generalizing p with
  | zero=>rfl
  | succ k ih =>
    rw[List.range',List.map_cons,List.filter_cons]
    by_cases h:f p=true <;> simp[q175,h,ih]
lemma q25 (n u:Nat) : ((List.range n).map u.testBit).count false=q47 n (full n^^^u):=by
  simp only[List.count_eq_countP,List.countP_map,q47];apply List.countP_congr;intro j hj;have lt:=List.mem_range.mp hj;have fullBit:(full n).testBit j=true:=by simp[full,Nat.shiftLeft_eq,lt]
  rw[Nat.testBit_xor,fullBit,Bool.true_xor];change (u.testBit j == false)=true↔(!u.testBit j)=true
  cases u.testBit j <;> decide
lemma q99 {n u:Nat} (outside:∀ i,n ≤ i->u.testBit i=false) : q96 (q111 n u)=u:=by
  apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw[q98,decide_eq_true_eq,q113]
  constructor
  · exact And.right
  · intro h
    by_cases ih:i<n
    · exact ⟨ih,h⟩
    · rw[outside i (Nat.le_of_not_lt ih)] at h
      contradiction
lemma q134 {g z:Graph} {u cap:Nat} (outside:∀ i,g.length ≤ i->u.testBit i=false) (budget:q47 g.length (full g.length^^^u)≤cap) (can:∀ p,p<g.length->u.testBit p=true → ∀ known:List Nat,(∀ q∈known,q<p/\q<g.length/\u.testBit q=true) → q27 g (cMsk g z) p (q96 known)=true) (payment:pays g z u cap=true) : u∈pFs g z cap:=by
  let n:=g.length;let bs:=(List.range n).map u.testBit
  have hselected:q175 0 bs=q111 n u:=by
    simp only[bs,q111,List.range_eq_range'];exact q176 0 n u.testBit
  have hfuel:bs.count false≤cap:=by
    exact (q25 n u).trans_le budget
  have selection:∀ q∈q175 0 bs,q<n/\u.testBit q=true:=by
    intro q hq;rw[hselected] at hq;exact q113.mp hq
  have h:=q87 g (cMsk g z) bs cap
    (fun q=>q<n/\u.testBit q=true) hfuel selection
    (fun p hp known prev=>can p hp.1 hp.2 known prev)
  have length:bs.length=g.length:=by simp[bs,n]
  rw[hselected,q99 outside,length] at h;exact List.mem_filter.mpr ⟨h,payment⟩
end G4N
namespace G4N
lemma q131 {g z:Graph} {p q:Nat} (rowBound:∀ j,g.length≤j->arc g q j=false) (compatible:arc g p q=true → ∀ a b,a<g.length->b<g.length → arc g p a=true->arc g q b=true->arc z a b=false/\a≠b) : q130 g z p q=false:=by
  by_cases hit:arc g p q=true
  · have all :
        (q111 g.length (q117 g p)).all
          (fun u=>(q117 g q&&&(q117 z u|||(1<<<u))) == 0)=true:=by
      apply List.all_eq_true.mpr;intro a ha;obtain ⟨hr,onA⟩:=q113.mp ha;apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro b;simp only[Nat.testBit_and,Nat.testBit_or,q123,Nat.testBit_zero]
      by_cases hb:b<g.length
      · by_cases onB:arc g q b=true
        · obtain ⟨off,ne⟩:=compatible hit a b hr hb onA onB
          have bne:b≠a:=fun e=>ne e.symm;simp[show (q117 z a).testBit b=false from off,bne]
        · have no:(q117 g q).testBit b=false:=Bool.eq_false_iff.mpr onB
          simp[no]
      · have no:(q117 g q).testBit b=false:=rowBound b (Nat.le_of_not_lt hb)
        simp[no]
    unfold q130;rw[hit,all];rfl
  · have no:=Bool.eq_false_iff.mpr hit
    simp[q130,no]
lemma q44 {g z:Graph} {p q:Nat} (hp:p<g.length) (h1:q130 g z p q=false) (h2:q130 g z q p=false) : (q117 (cMsk g z) p).testBit q=false:=by
  unfold q117;rw[List.getD_eq_getElem _ _ (by simp[cMsk,hp])];simp[cMsk,q98,h1,h2]
end G4N
namespace G4N
lemma q142 {g z G Z:Graph} (keptTrue:∀ a b,arc g a b=true->arc G a b=true) (keptFalse:∀ a b,arc z a b=true->arc Z a b=true) {v r:Nat} (strong:q141 G Z v r=true) : q141 g z v r=true:=by
  have final:q117 G r&&&(q117 Z v|||(1<<<v))=0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro bit;simp only[Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit];apply Bool.eq_false_iff.mpr;intro bad;obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp bad;have L:=keptTrue r bit left;unfold arc at L
  have R:((q117 Z v).testBit bit||(1<<<v).testBit bit)=true:=by
    apply Bool.or_eq_true_iff.mpr;exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth:=Bool.and_eq_true_iff.mpr ⟨L,R⟩;rw[← Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
  contradiction
lemma q114 (n mask:Nat):(q111 n mask).Nodup :=
  (List.nodup_range (n:=n)).filter _
lemma q135 {g z G Z:Graph} (same:g.length=G.length) (keptTrue:∀ a b,arc g a b=true->arc G a b=true) (keptFalse:∀ a b,arc z a b=true->arc Z a b=true) {u cap:Nat} (bound:pays G Z u cap=true):pays g z u cap=true:=by
  let n:=G.length;let b:=full n^^^u;let bCount:=q47 n b;simp only[pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢;refine ⟨bound.1,List.all_eq_true.mpr ?_⟩;intro v vb;have bv:=of_decide_eq_true (List.all_eq_true.mp bound.2 v vb);let d:=q111 n (q117 g v&&&u);let D:=q111 n (q117 G v&&&u);let p:=(q111 n (b&&&q125 n v)).filter (q141 g z v);let P:=(q111 n (b&&&q125 n v)).filter (q141 G Z v)
  let extra (g z:Graph) (l:List Nat) :=
    (q111 n (q117 g v&&&b)).any fun w =>
      l.all fun j=>!q141 g z w j
  have adjSubset (mask:Nat) :
      q111 n (q117 g v&&&mask) ⊆
        q111 n (q117 G v&&&mask):=by
    intro a ha;rw[q113,Nat.testBit_and,Bool.and_eq_true] at ha ⊢;exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds:d⊆D:=adjSubset u;have nd:d.Nodup:=q114 _ _;have bigNodup:D.Nodup:=q114 _ _;have pNodup:P.Nodup:=(q114 _ _).filter _
  have peer_included:P⊆p:=by
    intro a ha;obtain ⟨mem,dom⟩:=List.mem_filter.mp ha;exact List.mem_filter.mpr ⟨mem,q142 keptTrue keptFalse dom⟩
  have peer_count:=pNodup.length_le_of_subset peer_included;have deg_count:=nd.length_le_of_subset ds
  have strictCount :
      d.length+(if extra g z d then 1 else 0) ≤
        D.length+(if extra G Z D then 1 else 0):=by
    by_cases eq:d.length=D.length
    · have memEq:∀ a∈D,a∈d:=by
        have inc:d.toFinset⊆D.toFinset:=fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card:D.toFinset.card≤d.toFinset.card:=by
          rw[List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF:=Finset.eq_of_subset_of_card_le inc card;intro a ha;rw[← List.mem_toFinset,eqF];exact List.mem_toFinset.mpr ha
      by_cases fresh:extra g z d=true
      · obtain ⟨w,hw,yes⟩:=List.any_eq_true.mp fresh
        have new:extra G Z D=true:=List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr;intro j hj;have no:=List.all_eq_true.mp yes j (memEq j hj)
          cases e:q141 G Z w j
          · rfl
          · have:=q142 keptTrue keptFalse e
            simp[this] at no⟩
        simp[eq,fresh,new]
      · simp[eq,fresh]
    · have lt:d.length<D.length:=by omega
      split_ifs <;> omega
  change (D.length+(if extra G Z D then 1 else 0)≤2+(cap-bCount)+P.length) at bv;apply decide_eq_true;change (d.length+(if extra g z d then 1 else 0)≤2+(cap-bCount)+p.length);omega
end G4N
namespace G4F
open Finset OC
open G4N
structure Num {N:Nat} {D:OC N} (S:D.Spr) (n:Nat) where
  cW:Fin n->Fin N
  cWR:∀ q,cW q∈D.input
  cEI:Function.Injective (D.eW ∘ cW)
namespace Num
variable {N n:Nat} {D:OC N} {S:D.Spr} (K:Num S n)
set_option maxHeartbeats 1500000 in
abbrev Class (_K:Num S n):=Fin n
set_option maxHeartbeats 1500000 in
noncomputable def cBk:Finset (Fin N):=Finset.univ.image K.cW
set_option maxHeartbeats 1500000 in
lemma classBank_subset:K.cBk⊆D.input:=by
  intro w hw;obtain ⟨q,_,rfl⟩:=mem_image.mp hw;exact K.cWR q
set_option maxHeartbeats 1500000 in
lemma cBU {v w:Fin N} (hv:v∈K.cBk) (hw:w∈K.cBk) (eq:D.eW v=D.eW w):v=w:=by
  obtain ⟨p,_,rfl⟩:=mem_image.mp hv;obtain ⟨q,_,rfl⟩:=mem_image.mp hw;exact congrArg K.cW (K.cEI eq)
set_option maxHeartbeats 1500000 in
abbrev cA (v w:K.Class):Prop :=
  S.Adj (K.cW v) (K.cW w)
set_option maxHeartbeats 1500000 in
noncomputable def nbr (v:K.Class):List Nat :=
  ((List.finRange n).filter fun w=>decide (K.cA v w)).map Fin.val
set_option maxHeartbeats 1500000 in
lemma neighbor_mem (v w:K.Class):w.val∈K.nbr v↔K.cA v w:=by
  unfold nbr;rw[List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h:=List.mem_filter.mp hc;exact (Fin.ext e:c=w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def aGr:Graph :=
  List.ofFn fun v:K.Class=>q96 (K.nbr v)
set_option maxHeartbeats 1500000 in
lemma gLn:K.aGr.length=n:=by
  simp[aGr]
set_option maxHeartbeats 1500000 in
lemma gBt (v w:K.Class) : (q117 K.aGr v.val).testBit w.val=true↔K.cA v w:=by
  unfold q117;rw[List.getD_eq_getElem _ _ (by rw[K.gLn];exact v.isLt)];simp only[aGr,List.getElem_ofFn,q98,decide_eq_true_eq];exact K.neighbor_mem v w
set_option maxHeartbeats 1500000 in
lemma cAS (v w:K.Class):K.cA v w↔K.cA w v :=
  ⟨S.aSy,S.aSy⟩
set_option maxHeartbeats 1500000 in
lemma nCL (v:K.Class):¬ K.cA v v :=
  S.not_loop (K.cWR v)
set_option maxHeartbeats 1500000 in
noncomputable def uMsk:Nat :=
  q96 (((List.finRange n).filter
    fun w=>decide (¬ S.Branch (K.cW w))).map Fin.val)
set_option maxHeartbeats 1500000 in
lemma uMB (u:K.Class) : K.uMsk.testBit u.val=true↔¬ S.Branch (K.cW u):=by
  simp only[uMsk,q98,decide_eq_true_eq];rw[List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e:v=u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
lemma cWI:Function.Injective K.cW :=
  fun _ _ eq=>K.cEI (congrArg D.eW eq)
set_option maxHeartbeats 1500000 in
lemma cCP (mask:Nat) (pred:Fin N->Prop) [DecidablePred pred] (spec:∀ v:K.Class,mask.testBit v.val=true↔pred (K.cW v)) : q47 n mask=(K.cBk.filter pred).card:=by
  let chosen:Finset (Fin n):=univ.filter fun v=>pred (K.cW v);let integers:=q111 n mask
  have equalFirst:integers.toFinset=chosen.image Fin.val:=by
    ext w
    rw[List.mem_toFinset,mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩:=q113.mp hw;let v:Fin n:=⟨w,hi⟩;exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact q113.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast:chosen.image K.cW=K.cBk.filter pred:=by
    ext w
    change w∈chosen.image K.cW↔w∈(univ.image K.cW).filter pred;simp only[mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm:integers.Nodup:=(List.nodup_range (n:=n)).filter _
  calc
    q47 n mask=integers.length:=(q112 _ _).symm
    _=integers.toFinset.card:=(List.toFinset_card_of_nodup norm).symm
    _=(chosen.image Fin.val).card:=by rw[equalFirst]
    _=chosen.card:=card_image_of_injective _ Fin.val_injective
    _=(chosen.image K.cW).card:=(card_image_of_injective _ K.cWI).symm
    _=(K.cBk.filter pred).card:=by rw[equalLast]
set_option maxHeartbeats 1500000 in
lemma bMB (v:K.Class) : ((full n)^^^K.uMsk).testBit v.val=true ↔ S.Branch (K.cW v):=by
  have hi:(full n).testBit v.val=true:=by
    simp[full,Nat.shiftLeft_eq,v.isLt]
  rw[Nat.testBit_xor,hi,Bool.true_xor]
  calc
    _↔¬ K.uMsk.testBit v.val=true:=by
      cases K.uMsk.testBit v.val <;> decide
    _↔_:=by simp[K.uMB]
set_option maxHeartbeats 1500000 in
lemma cBM : q47 n (full n^^^K.uMsk) = (S.bRp K.cBk).card :=
  K.cCP _ S.Branch K.bMB
set_option maxHeartbeats 1500000 in
lemma q76 {n j:Nat} (h:j<n):(full n).testBit j=true:=by
  simp[full,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
lemma cGB (v w:K.Class) : (q117 (q43 K.aGr) v.val).testBit w.val=true↔¬ K.cA v w:=by
  have hv:v.val<K.aGr.length:=by rw[K.gLn];exact v.isLt
  unfold q117;rw[List.getD_eq_getElem _ _ (by simpa[q43] using hv)];simp only[q43,List.getElem_map];rw[Nat.testBit_xor,q76 (by rw[K.gLn];exact w.isLt),Bool.true_xor];have hx:=K.gBt v w;unfold q117 at hx;rw[List.getD_eq_getElem _ _ hv] at hx
  cases e:K.aGr[v.val].testBit w.val <;> simp[e] at hx ⊢
  · exact hx
  · simp[hx]
set_option maxHeartbeats 1500000 in
lemma gOS (v:K.Class) (w:Nat) (h:n≤w) : (q117 K.aGr v.val).testBit w=false:=by
  unfold q117;rw[List.getD_eq_getElem _ _ (by rw[K.gLn];exact v.isLt)];simp only[aGr,List.getElem_ofFn,q98,decide_eq_false_iff_not];intro hit;obtain ⟨w',_,eq⟩:=List.mem_map.mp hit;have lt:=w'.isLt;rw[eq] at lt;omega
set_option maxHeartbeats 1500000 in
lemma aPI (v r:K.Class) : q141 K.aGr (q43 K.aGr) v.val r.val=true ↔ S.dmn K.cBk (K.cW v) (K.cW r):=by
  unfold q141;rw[beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩:=mem_image.mp hq;have yes:=(K.gBt r w).mpr hrq;have bad:=congrArg (fun x:Nat=>x.testBit w.val) e;rw[Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad;have off:=(Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.cGB v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq;intro w;simp only[Nat.testBit_and,Nat.testBit_or,q123,Nat.zero_testBit]
    by_cases inScope:w<n
    · let q:K.Class:=⟨w,inScope⟩
      by_cases hit:K.cA r q
      · have h:=condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no:(q117 (q43 K.aGr) v.val).testBit w=false :=
          Bool.eq_false_iff.mpr (fun h'=>(K.cGB v q).mp h' h)
        have neq:w≠v.val:=by
          intro e;have E:q=v:=Fin.ext e;rw[E] at h;exact K.nCL v h
        simp[no,neq]
      · have off:(q117 K.aGr r.val).testBit w=false :=
          Bool.eq_false_iff.mpr (fun h=>hit ((K.gBt r q).mp h))
        simp[off]
    · simp[K.gOS r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
lemma q48 (l:List Nat) (nodup:l.Nodup) {n:Nat} (scope:∀ w∈l,w<n):q47 n (q96 l)=l.length:=by
  let p:=q111 n (q96 l)
  have eq:∀ w,w∈p↔w∈l:=by
    intro w;change w∈q111 n (q96 l)↔w∈l;rw[q113,q98,decide_eq_true_eq];exact ⟨And.right,fun h=>⟨scope w h,h⟩⟩
  have np:p.Nodup:=(List.nodup_range (n:=n)).filter _
  have len:p.length=l.length:=Nat.le_antisymm
    (np.length_le_of_subset fun w h=>(eq w).mp h)
    (nodup.length_le_of_subset fun w h=>(eq w).mpr h)
  exact (q112 n (q96 l)).symm.trans len
set_option maxHeartbeats 1500000 in
lemma demand_count (v:K.Class) : (q111 n (q117 K.aGr v.val&&&K.uMsk)).length = (S.uNb K.cBk (K.cW v)).card:=by
  rw[q112]
  have e:=K.cCP (q117 K.aGr v.val&&&K.uMsk)
    (fun w=>¬ S.Branch w/\S.Adj (K.cW v) w) (fun a=>by
      rw[Nat.testBit_and,Bool.and_eq_true,K.gBt,K.uMB];exact ⟨fun ⟨h₁,h₂⟩=>⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩=>⟨h₂,h₁⟩⟩)
  rw[e];simp[Spr.uNb,Spr.unbranchReps,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
lemma other_bit (v w:K.Class) : (q125 n v.val).testBit w.val=true↔w≠v:=by
  have hi:=q76 w.isLt;unfold q125;rw[Nat.testBit_xor,hi,Bool.true_xor,q123]
  by_cases h:w=v
  · simp[h]
  · have h':w.val≠v.val:=fun e=>h (Fin.ext e)
    simp[h,h']
set_option maxHeartbeats 1500000 in
lemma peer_count (v:K.Class) (b:Nat) (branch:∀ w:K.Class,b.testBit w.val=true↔S.Branch (K.cW w)) : ((q111 n (b&&&q125 n v.val)).filter (q141 K.aGr (q43 K.aGr) v.val)).length = (S.dmd K.cBk (K.cW v)).card:=by
  let list:=(q111 n (b&&&q125 n v.val)).filter
    (q141 K.aGr (q43 K.aGr) v.val)
  have nd:list.Nodup:=((List.nodup_range (n:=n)).filter _).filter _;have scope:∀ w∈list,w<n:=fun w h=>(q113.mp (List.mem_filter.mp h).1).1;have count:=q48 list nd scope
  have matchesBit (w:K.Class):(q96 list).testBit w.val=true ↔
      (S.Branch (K.cW w)/\K.cW w≠K.cW v) ∧
      S.dmn K.cBk (K.cW v) (K.cW w):=by
    rw[q98,decide_eq_true_eq,List.mem_filter,q113,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.aPI]
    have one:w≠v↔K.cW w≠K.cW v :=
      ⟨fun h e=>h (K.cWI e),fun h e=>h (congrArg K.cW e)⟩
    rw[one];exact ⟨fun ⟨⟨_,p⟩,d⟩=>⟨p,d⟩,fun ⟨p,d⟩=>⟨⟨w.isLt,p⟩,d⟩⟩
  change list.length=_
  rw[←count,K.cCP _ (fun w =>
    (S.Branch w/\w≠K.cW v)/\S.dmn K.cBk (K.cW v) w) matchesBit]
  congr 1
  ext w
  simp only[Spr.dmd,Spr.bRp,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩=>⟨⟨other,inBank,isBranch⟩,dom⟩,
    fun ⟨⟨other,inBank,isBranch⟩,dom⟩=>⟨inBank,⟨isBranch,other⟩,dom⟩⟩
set_option maxHeartbeats 1500000 in
lemma actual_pays {cap:Nat} (bound:S.excess≤cap) : pays K.aGr (q43 K.aGr) K.uMsk cap=true:=by
  classical
  let b:=full n^^^K.uMsk;have bcount:q47 n b=(S.bRp K.cBk).card:=K.cBM
  have hclass (w:K.Class):K.cW w∈K.cBk :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch:=S.bCE K.cBU;simp only[pays,K.gLn,Bool.and_eq_true,decide_eq_true_eq];refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩;intro index hi;let v:K.Class:=⟨index,(q113.mp hi).1⟩;let demand:=q111 n (q117 K.aGr v.val&&&K.uMsk)
  let peers:=((q111 n (b&&&q125 n v.val)).filter
    (q141 K.aGr (q43 K.aGr) v.val)).length
  let extra:=(q111 n (q117 K.aGr v.val&&&b)).any (fun w =>
    demand.all fun j=>!q141 K.aGr (q43 K.aGr) w j)
  apply decide_eq_true;change demand.length+(if extra then 1 else 0)≤2+(cap-q47 n b)+peers;have needed:=S.bGN K.classBank_subset K.cBU (hclass v)
  have extra_necessary (hex:extra=true):S.nNE K.cBk (K.cW v):=by
    obtain ⟨j,hj,yes⟩:=List.any_eq_true.mp hex;obtain ⟨hj',hit⟩:=q113.mp hj;rw[Nat.testBit_and,Bool.and_eq_true] at hit;let w:K.Class:=⟨j,hj'⟩
    refine ⟨K.cW w,mem_filter.mpr ⟨hclass w,(K.bMB w).mp hit.2⟩,
      (K.gBt v w).mp hit.1,?_⟩
    intro u hu dom;obtain ⟨hu,huAdj⟩:=mem_filter.mp hu;obtain ⟨hu,huBranch⟩:=mem_filter.mp hu;obtain ⟨a,_,rfl⟩:=mem_image.mp hu
    have amem:a.val∈demand:=by
      apply q113.mpr;refine ⟨a.isLt,?_⟩;rw[Nat.testBit_and,Bool.and_eq_true];exact ⟨(K.gBt v a).mpr huAdj,(K.uMB a).mpr huBranch⟩
    have fail:=List.all_eq_true.mp yes a.val amem;have success:=(K.aPI w a).mpr dom;change (!q141 K.aGr (q43 K.aGr) w.val a.val)=true at fail;simp[success] at fail
  have extra_le:(if extra then (1:Nat) else 0) ≤
      (if S.nNE K.cBk (K.cW v) then 1 else 0):=by
    by_cases h:extra=true
    · simp[h,extra_necessary h]
    · simp[h]
  have peerEq:peers=(S.dmd K.cBk (K.cW v)).card :=
    K.peer_count v b K.bMB
  rw[bcount,K.demand_count v,peerEq];omega
set_option maxHeartbeats 1500000 in
lemma unbranch_outside (i:Nat) (hi:n ≤ i) : K.uMsk.testBit i=false:=by
  unfold uMsk;rw[q98,decide_eq_false_iff_not];intro h;obtain ⟨v,_,eq⟩:=List.mem_map.mp h;have lt:=v.isLt;rw[eq] at lt;omega
set_option maxHeartbeats 1500000 in
lemma cUU {v w r:K.Class} (hv:¬ S.Branch (K.cW v)) (hw:¬ S.Branch (K.cW w)) (hr:¬ S.Branch (K.cW r)) (hvw:K.cA v w) (hvr:K.cA v r):w=r:=by
  obtain ⟨_,vg⟩:=S.fAE (K.cWR v) hv (K.cWR w) hvw;obtain ⟨_,wg⟩:=S.fAE (K.cWR w) hw (K.cWR v) (S.aSy hvw);obtain ⟨_,rg⟩:=S.fAE (K.cWR r) hr (K.cWR v) (S.aSy hvr);apply K.cEI
  exact S.uNS
    (K.cWR v) (K.cWR w) (K.cWR r) hvw hvr vg wg rg
set_option maxHeartbeats 1500000 in
lemma class_unbranch_cross {v w:K.Class} (hv:¬ S.Branch (K.cW v)) (hw:¬ S.Branch (K.cW w)) (hvw:K.cA v w) {a b:K.Class} (hva:K.cA v a) (hwb:K.cA w b):K.cA a b:=by
  obtain ⟨_,vg⟩:=S.fAE (K.cWR v) hv (K.cWR w) hvw;obtain ⟨_,wg⟩:=S.fAE (K.cWR w) hw (K.cWR v) (S.aSy hvw)
  exact S.uNC (K.cWR v) (K.cWR w)
    hvw vg wg (K.cWR a) (K.cWR b) hva hwb
set_option maxHeartbeats 1500000 in
lemma passing_of_arcs {g z:Graph} (width:g.length=n) (outside:∀ (v:K.Class) j,g.length≤j->arc g v.val j=false) (on:∀ v w:K.Class,arc g v.val w.val=true->K.cA v w) (off:∀ v w:K.Class,arc z v.val w.val=true->¬ K.cA v w) {cap:Nat} (bound:S.excess≤cap) (payment:pays g z K.uMsk cap=true) : K.uMsk∈pFs g z cap:=by
  apply q134 _ _ _ payment
  · intro i h
    rw[width] at h;exact K.unbranch_outside i h
  · rw[width,K.cBM]
    exact (S.bCE K.cBU).trans bound
  · intro p hp useP sld prior
    let v:K.Class:=⟨p,width ▸ hp⟩;have vUn:=(K.uMB v).mp useP
    have idx (q:Nat) (hq:q∈sld):q<n :=
      width ▸ (prior q hq).2.1
    let point (q:Nat) (hq:q∈sld):K.Class:=⟨q,idx q hq⟩
    have pointUn (q:Nat) (hq:q∈sld):¬ S.Branch (K.cW (point q hq)) :=
      (K.uMB (point q hq)).mp (prior q hq).2.2
    have noConflict (a b:K.Class) (aUn:¬ S.Branch (K.cW a))
        (bUn:¬ S.Branch (K.cW b)):q130 g z a.val b.val=false:=by
      apply q131 (outside b);intro hab i j hi hj hai hbj;let x:K.Class:=⟨i,width ▸ hi⟩;let y:K.Class:=⟨j,width ▸ hj⟩;have hxy:=K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj);refine ⟨Bool.eq_false_iff.mpr (fun yes=>off x y yes hxy),?_⟩;intro eq;have coincide:y=x:=Fin.ext eq.symm;rw[coincide] at hxy;exact K.nCL x hxy
    apply q28
    · intro q hq
      exact q44 hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w:K.Class=>w.val) (K.cUU vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr;intro hqr
      have eq:=K.cUU (pointUn q hq) vUn (pointUn r hr)
        ((K.cAS v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq:p=r:=congrArg (fun w:K.Class=>w.val) eq;have erl:=(prior r hr).1;omega
end Num
end G4F
namespace Target
open G4F
open G4N (Mtc Graph locate q15 q117 q18
  arc pFs cMsk q135 q43)
open Finset
def cCap:Nat:=5
def q182:Nat:=3180414949
def bEd (r c:Nat):Bool:=q182.testBit (6*r+c)
def q162:List Nat:=List.range 6
def q38:List Nat:=List.range 6
def q143:List Nat:=List.range 12
def q102 (m:Mtc) (r c:Nat):Bool :=
  !bEd r c&&m.all (fun (p,q)=>c != q&&(bEd p c == bEd r q))
def q105:Nat->Nat->Mtc->List Mtc
  | 0,_,m=>[m]
  | k+1,r,m =>
    q105 k (r+1) m++q38.flatMap (fun c =>
      if q102 m r c then q105 k (r+1) (m++[(r,c)]) else [])
def mts:List Mtc:=q105 6 0 []
def cls (m:Mtc):List Nat :=
  let paired:=m.map (fun (i,j)=>(1<<<i)|||(1<<<(6+j)));let used:=paired.foldl (·|||·) 0
  paired++((q143.filter (fun r=>!used.testBit r)).map (fun r=>1<<<r))
def q70 (m:Mtc) (label:Bool):List (Nat×Nat) :=
  let reps:=cls m
  q162.flatMap (fun r=>q38.filterMap (fun c =>
    if bEd r c == label then some (locate reps r,locate reps (6+c)) else none))
def fG (m:Mtc) (label:Bool):Graph :=
  q15 (cls m).length (q70 m label)
def q140 (cap:Nat):List Mtc :=
  mts.filter fun m=>!(pFs (fG m true) (fG m false) cap).isEmpty
def q42 (left right:Nat×Nat):Prop :=
  right.2≠left.2/\bEd left.1 right.2=bEd right.1 left.2
def q147 (lo span:Nat) (past future:Mtc):Prop :=
  (∀ a∈future,lo≤a.1/\a.1<lo+span/\a.2<6/\bEd a.1 a.2=false) ∧
  future.Pairwise (fun a b=>a.1<b.1/\q42 a b) ∧
  ∀ a∈past,∀ b∈future,q42 a b
lemma q106 (span lo:Nat) (past future:Mtc) (valid:q147 lo span past future):past++future∈q105 span lo past:=by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil=>simp[q105]
    | cons a tail =>
      have needs:=valid.1 a (by simp);omega
  | succ span ih =>
    rcases future with _|⟨head,tail⟩
    · rw[q105]
      apply List.mem_append_left;exact ih (lo+1) past [] (by simp[q147])
    · have headSpec:=valid.1 head (by simp)
      have split:=List.pairwise_cons.mp valid.2.1
      by_cases atHead:head.1=lo
      · rw[q105]
        apply List.mem_append_right;apply List.mem_flatMap.mpr;refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩;have oldCompatible:=fun a m=>valid.2.2 a m head (by simp)
        have good:q102 past lo head.2=true:=by
          simp only[q102,Bool.and_eq_true];refine ⟨by simpa[← atHead] using headSpec.2.2.2,?_⟩;apply List.all_eq_true.mpr;intro a m;obtain ⟨ne,eq⟩:=oldCompatible a m;simpa[Bool.and_eq_true,← atHead] using And.intro ne eq
        rw[if_pos good];have entry:(lo,head.2)=head:=by exact Prod.ext atHead.symm rfl
        rw[entry];change (past++([head]++tail))∈q105 span (lo+1) (past++[head]);rw[← List.append_assoc];apply ih (lo+1) (past++[head]) tail;refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h:=valid.1 b (List.mem_cons_of_mem _ hb);have strict:=(split.1 b hb).1;exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old|hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl:=List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw[q105]
        apply List.mem_append_left;apply ih (lo+1) past (head :: tail);refine ⟨?_,valid.2⟩;intro b mb;have h:=valid.1 b mb
        have bottom:lo+1≤b.1:=by
          rcases List.mem_cons.mp mb with rfl|ht
          · omega
          · have strict:=(split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩
lemma q10 {pairs:Mtc} (valid:q147 0 6 [] pairs):pairs∈mts:=by
  simpa[mts] using q106 6 0 [] pairs valid
def q150 (m:Mtc) (q:Nat):Nat :=
  (q143.find? (fun x=>locate (cls m) x == q)).getD 0
def q94 (m:Mtc) (v w:Nat):Bool :=
  v == w||m.any fun p=>(v == p.1&&w == 6+p.2)||(w == p.1&&v == 6+p.2)
def q32 (m:Mtc):Bool :=
  (q143.all fun v=>decide (locate (cls m) v<(cls m).length)) &&
  (q143.all fun v=>q143.all fun w =>
    (locate (cls m) v == locate (cls m) w) == q94 m v w) &&
  ((List.range (cls m).length).all fun q =>
    decide (q150 m q<12) &&
      (locate (cls m) (q150 m q) == q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma q37:mts.all q32=true:=by
  decide +kernel
lemma checked {m:Mtc} (hm:m∈mts):q32 m=true :=
  List.all_eq_true.mp q37 m hm
lemma q36 {m:Mtc} (hm:m∈mts) {v:Nat} (hv:v<12) : locate (cls m) v<(cls m).length:=by
  have h:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1;exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
lemma q35 {m:Mtc} (hm:m∈mts) {v w:Nat} (hv:v<12) (hw:w<12) : locate (cls m) v=locate (cls m) w ↔ v=w\/∃ p∈m,(v=p.1/\w=6+p.2)\/(w=p.1/\v=6+p.2):=by
  have h₁:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂:=List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h:=beq_iff_eq.mp h₂
  calc
    _↔((locate (cls m) v == locate (cls m) w)=true):=beq_iff_eq.symm
    _↔_:=by rw[h];simp[q94,Bool.and_eq_true]
lemma q151 {m:Mtc} (hm:m∈mts) {q:Nat} (hq:q<(cls m).length) : q150 m q<12/\locate (cls m) (q150 m q)=q:=by
  have h₁:=(Bool.and_eq_true_iff.mp (checked hm)).2;have h₂:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq));exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
lemma q71 {m:Mtc} {label:Bool} {a b:Nat} : (a,b)∈q70 m label↔∃ r<6,∃ c<6,bEd r c=label ∧ locate (cls m) r=a/\locate (cls m) (6+c)=b:=by
  unfold q70;rw[List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩:=List.mem_filterMap.mp hm;have rr:=List.mem_range.mp hr;have cc:=List.mem_range.mp hc
    by_cases h:bEd r c=label
    · have ec:locate (cls m) r=a/\locate (cls m) (6+c)=b:=by
        simpa[h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp[h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩;exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp[h,hea,heb]⟩
lemma q72 (m:Mtc) (label:Bool) : (fG m label).length=(cls m).length:=by
  simp[fG,q15]
lemma q73 {m:Mtc} (hm:m∈mts) {label i j} (hi:i<(cls m).length) (hj:(cls m).length≤j) : (q117 (fG m label) i).testBit j=false:=by
  apply Bool.eq_false_iff.mpr;intro on;obtain ⟨⟨a,b⟩,he,side⟩:=(q18 (q70 m label) hi).mp on;obtain ⟨r,hr,c,hc,_,ea,eb⟩:=q71.mp he;rcases side with ⟨_,x⟩|⟨_,x⟩
  · change b=j at x
    have idx:locate (cls m) (6+c)<(cls m).length :=
      q36 hm (by omega)
    rw[eb,x] at idx;omega
  · change a=j at x
    have idx:locate (cls m) r<(cls m).length :=
      q36 hm (by omega)
    rw[ea,x] at idx;omega
lemma q74 {m:Mtc} (hm:m∈mts) {label i j} (on:(q117 (fG m label) i).testBit j=true) : i<(cls m).length/\j<(cls m).length:=by
  have hi:i<(cls m).length:=by
    by_contra! h
    unfold q117 at on
    have o:=List.getD_eq_default (fG m label) 0 (n:=i)
      (by simpa[q72] using h)
    rw[o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw[q73 hm hi hj] at on
  contradiction
section EMt
variable {α:Type}
noncomputable def q107 (left:Fin 6->α) (right:Fin 6->α) (r:Fin 6):Option (Fin 6):=by
  classical
  exact if h:∃ c,left r=right c then some (Classical.choose h) else none
noncomputable def q64 (left:Fin 6->α) (right:Fin 6->α) (r:Fin 6):Option (Nat×Nat) :=
  (q107 left right r).map fun c=>(r.val,c.val)
noncomputable def q103 (left:Fin 6->α) (right:Fin 6->α):Mtc :=
  (List.finRange 6).filterMap (q64 left right)
lemma q109 {left:Fin 6->α} {right:Fin 6->α} {r c} (h:q107 left right r=some c):left r=right c:=by
  unfold q107 at h
  split_ifs at h with has
  · have eq:=Option.some.inj h
    rw[←eq];exact Classical.choose_spec has
lemma q108 {left:Fin 6->α} {right:Fin 6->α} {r c} (inj:Function.Injective right) (eq:left r=right c) : q107 left right r=some c:=by
  have has:∃ c',left r=right c':=⟨c,eq⟩;unfold q107;rw[dif_pos has];exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
lemma q65 {left:Fin 6->α} {right:Fin 6->α} {r p} (h:q64 left right r=some p) : ∃ c:Fin 6,p=(r.val,c.val)/\left r=right c:=by
  cases eq:q107 left right r with
  | none=>simp[q64,eq] at h
  | some c =>
    have pe:(r.val,c.val)=p:=by simpa[q64,eq] using h
    exact ⟨c,pe.symm,q109 eq⟩
lemma q104 {left:Fin 6->α} {right:Fin 6->α} (inj:Function.Injective right) (r:Fin 6) (c:Fin 6):(r.val,c.val)∈q103 left right↔left r=right c:=by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩:=List.mem_filterMap.mp h;obtain ⟨c',indices,eq⟩:=q65 hr;have rr:r=r':=Fin.ext (congrArg Prod.fst indices);have cc:c=c':=Fin.ext (congrArg Prod.snd indices);simpa[rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr;refine ⟨r,by simp,?_⟩;simp[q64,q108 inj h]
lemma mRd {left:Fin 6->α} {right:Fin 6->α} (rowInj:Function.Injective left) (zero:∀ r c,left r=right c->bEd r.val c.val=false) (cross:∀ r r' c c',left r=right c->left r'=right c' → bEd r.val c'.val=bEd r'.val c.val) : q147 0 6 [] (q103 left right):=by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩:=List.mem_filterMap.mp hp;obtain ⟨c,rfl,eq⟩:=q65 ok;exact ⟨Nat.zero_le _,by simpa using r.isLt,c.isLt,zero _ _ eq⟩
  · unfold q103
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6);intro r r' strict p hp p' hp';obtain ⟨c,rfl,eq⟩:=q65 hp;obtain ⟨c',rfl,eq'⟩:=q65 hp';refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩;intro same;have hh:c'=c:=Fin.ext same;have rr:=rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm));exact (ne_of_lt strict) rr
variable {N:Nat} {D:OC N} (S:D.Spr)
variable {left:Fin 6->Fin N} {right:Fin 6->Fin N}
variable (lIn:∀ r,left r∈D.input) (rIn:∀ c,right c∈D.input)
variable (aPr:∀ r c,S.Adj (left r) (right c)↔bEd r.val c.val=true)
lemma q164 : ∀ r r':Fin 6,r≠r'->∃ c:Fin 6,bEd r.val c.val≠bEd r'.val c.val:=by
  decide +kernel
lemma q41 : ∀ c c':Fin 6,c≠c'->∃ r:Fin 6,bEd r.val c.val≠bEd r.val c'.val:=by
  decide +kernel
include lIn aPr in
lemma q61:Function.Injective (D.eW ∘ left):=by
  intro r r' same
  by_contra ne
  obtain ⟨c,bad⟩:=q164 r r' ne;apply bad;apply Bool.eq_iff_iff.mpr;rw[← aPr r c,← aPr r' c];exact S.sET (lIn r) (lIn r') same (right c)
include rIn aPr in
lemma q57:Function.Injective (D.eW ∘ right):=by
  intro c c' same
  by_contra ne
  obtain ⟨r,bad⟩:=q41 c c' ne;apply bad;apply Bool.eq_iff_iff.mpr;rw[← aPr r c,← aPr r c'];have eq:=S.sET (rIn c) (rIn c') same (left r)
  exact ⟨fun h=>S.aSy (eq.mp (S.aSy h)),
    fun h=>S.aSy (eq.mpr (S.aSy h))⟩
include lIn rIn aPr in
lemma q59 (r:Fin 6) (c:Fin 6) (eq:D.eW (left r)=D.eW (right c)) : bEd r.val c.val=false:=by
  apply Bool.eq_false_iff.mpr;intro yes;exact S.pDE (lIn r) (rIn c) ((aPr r c).mpr yes) eq
include lIn rIn aPr in
lemma q58 (r r':Fin 6) (c c':Fin 6) (eq:D.eW (left r)=D.eW (right c)) (eq':D.eW (left r')=D.eW (right c')) : bEd r.val c'.val=bEd r'.val c.val:=by
  apply Bool.eq_iff_iff.mpr;rw[← aPr r c',← aPr r' c];have a:=S.sET (lIn r) (rIn c) eq (right c');have b:=S.sET (lIn r') (rIn c') eq' (right c)
  exact ⟨fun h=>b.mpr (S.aSy (a.mp h)),
    fun h=>a.mpr (S.aSy (b.mp h))⟩
include lIn rIn aPr in
lemma q63:q147 0 6 [] (q103 (D.eW ∘ left) (D.eW ∘ right)) :=
  mRd (q61 S lIn aPr)
    (q59 S lIn rIn aPr)
    (q58 S lIn rIn aPr)
include rIn aPr in
lemma q60 (r:Fin 6) (c:Fin 6) : (r.val,c.val)∈q103 (D.eW ∘ left) (D.eW ∘ right) ↔ D.eW (left r)=D.eW (right c) :=
  q104 (q57 S rIn aPr) r c
end EMt
structure Rlz {N:Nat} {D:OC N} (S:D.Spr) where
  wire:Fin 12->Fin N
  wIn:∀ v,wire v∈D.input
  tAg:∀ (r:Fin 6) (c:Fin 6),
    S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c))↔bEd r.val c.val=true
namespace Rlz
variable {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S)
abbrev row (r:Fin 6):Fin N:=K.wire (Fin.castAdd 6 r)
abbrev col (c:Fin 6):Fin N:=K.wire (Fin.natAdd 6 c)
noncomputable def mtc:Mtc :=
  q103 (D.eW ∘ K.row) (D.eW ∘ K.col)
lemma mRd:q147 0 6 [] K.mtc :=
  q63 S (fun r=>K.wIn _) (fun c=>K.wIn _) K.tAg
lemma mMm (r:Fin 6) (c:Fin 6) : (r.val,c.val)∈K.mtc↔D.eW (K.row r)=D.eW (K.col c) :=
  q60 S (fun c=>K.wIn _) K.tAg r c
lemma eRI:Function.Injective (D.eW ∘ K.row) :=
  q61 S (fun r=>K.wIn _) K.tAg
lemma eCI:Function.Injective (D.eW ∘ K.col) :=
  q57 S (fun r=>K.wIn _) K.tAg
lemma mLs:K.mtc∈mts:=q10 K.mRd
lemma q163 (v:Fin 12) (hv:v.val<6) : v=Fin.castAdd 6 (⟨v.val,hv⟩:Fin 6):=Fin.ext rfl
lemma q39 (v:Fin 12) (hv:¬ v.val<6) : v=Fin.natAdd 6 (⟨v.val-6,by have:=v.isLt;omega⟩:Fin 6):=by
  apply Fin.ext
  simp
  omega
lemma eSR (v w:Fin 12) : D.eW (K.wire v)=D.eW (K.wire w) ↔ v=w\/∃ p∈K.mtc, (v.val=p.1/\w.val=6+p.2)\/(w.val=p.1/\v.val=6+p.2):=by
  constructor
  · intro eq
    by_cases vR:v.val<6 <;> by_cases wR:w.val<6
    · left
      rw[q163 v vR,q163 w wR] at eq;apply Fin.ext;exact congrArg (fun q:Fin 6=>q.val) (K.eRI eq)
    · right
      rw[q163 v vR,q39 w wR] at eq;have hw:=w.isLt;have yes:=(K.mMm ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq;exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw[q39 v vR,q163 w wR] at eq;have hv:=v.isLt;have yes:=(K.mMm ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm;exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw[q39 v vR,q39 w wR] at eq;have h:v.val - 6=w.val - 6:=congrArg Fin.val (K.eCI eq);exact Fin.ext (by omega)
  · rintro (rfl|⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩:=K.mRd.1 p hp
      let r:Fin 6:=⟨p.1,by simpa using pr⟩;let c:Fin 6:=⟨p.2,pc⟩;have same:=(K.mMm r c).mp hp;rcases hpair with ⟨rv,wv⟩|⟨wv,rv⟩
      · have eq1:v=Fin.castAdd 6 r:=Fin.ext rv
        have eq2:w=Fin.natAdd 6 c:=Fin.ext (by simpa[c,Nat.add_comm] using wv);simpa only [eq1,eq2] using same
      · have eq1:w=Fin.castAdd 6 r:=Fin.ext wv
        have eq2:v=Fin.natAdd 6 c:=Fin.ext (by simpa[c,Nat.add_comm] using rv);simpa only [eq1,eq2] using same.symm
lemma eCE (v w:Fin 12) : D.eW (K.wire v)=D.eW (K.wire w) ↔ locate (cls K.mtc) v.val=locate (cls K.mtc) w.val:=by
  rw[K.eSR,q35 K.mLs v.isLt w.isLt];simp only[Fin.ext_iff]
abbrev Class:=Fin (cls K.mtc).length
noncomputable def cI (v:Fin 12):K.Class :=
  ⟨locate (cls K.mtc) v.val,q36 K.mLs v.isLt⟩
noncomputable def cR (q:K.Class):Fin 12 :=
  ⟨q150 K.mtc q.val,
    (q151 K.mLs q.isLt).1⟩
lemma cIR (q:K.Class):K.cI (K.cR q)=q :=
  Fin.ext (q151 K.mLs q.isLt).2
lemma cRE (v:Fin 12) : D.eW (K.wire (K.cR (K.cI v)))=D.eW (K.wire v):=by
  apply (K.eCE _ _).mpr;exact congrArg Fin.val (K.cIR (K.cI v))
noncomputable def nbd:Num S (cls K.mtc).length where
  cW q:=K.wire (K.cR q)
  cWR q:=K.wIn (K.cR q)
  cEI:=by
    intro p q eq;have same:=(K.eCE _ _).mp eq;have idx:K.cI (K.cR p)=K.cI (K.cR q):=Fin.ext same
    rwa[K.cIR,K.cIR] at idx
lemma cAO (v w:Fin 12) : K.nbd.cA (K.cI v) (K.cI w) ↔ S.Adj (K.wire v) (K.wire w):=by
  have first:=S.sET (K.nbd.cWR _) (K.wIn v) (K.cRE v)
    (K.nbd.cW (K.cI w))
  have second:=S.sET (K.nbd.cWR _) (K.wIn w) (K.cRE w)
    (K.wire v)
  exact first.trans ⟨fun h=>S.aSy (second.mp (S.aSy h)),
    fun h=>S.aSy (second.mpr (S.aSy h))⟩
lemma graph_sample_bit (r:Fin 6) (c:Fin 6) : (q117 K.nbd.aGr (K.cI (Fin.castAdd 6 r)).val).testBit (K.cI (Fin.natAdd 6 c)).val=bEd r.val c.val:=by
  apply Bool.eq_iff_iff.mpr;rw[K.nbd.gBt];exact (K.cAO _ _).trans (K.tAg r c)
lemma fAC {label:Bool} {v w:K.Class} (h:(q117 (fG K.mtc label) v.val).testBit w.val=true) : (q117 K.nbd.aGr v.val).testBit w.val=label:=by
  obtain ⟨e,he,side⟩:=(q18 (q70 K.mtc label) v.isLt).mp h;rcases e with ⟨a,b⟩;obtain ⟨r,hr,c,hc,entry,ea,eb⟩:=q71.mp he;let rr:Fin 6:=⟨r,hr⟩;let cc:Fin 6:=⟨c,hc⟩;have aidx:(K.cI (Fin.castAdd 6 rr)).val=a:=ea;have bidx:(K.cI (Fin.natAdd 6 cc)).val=b:=eb;have direct:=K.graph_sample_bit rr cc;rw[aidx,bidx] at direct;have ev:(q117 K.nbd.aGr a).testBit b=label:=direct.trans entry;rcases side with ⟨x,y⟩|⟨x,y⟩
  · change a=v.val at x
    change b=w.val at y
    rwa[x,y] at ev
  · change b=v.val at x
    change a=w.val at y;rw[x,y] at ev;apply Bool.eq_iff_iff.mpr;rw[← ev,K.nbd.gBt,K.nbd.gBt];exact K.nbd.cAS _ _
lemma fPs {cap:Nat} (bound:S.excess≤cap) : K.nbd.uMsk∈pFs (fG K.mtc true) (fG K.mtc false) cap:=by
  have width:=q72 K.mtc true
  have htrue:∀ a b,arc (fG K.mtc true) a b=true →
      arc K.nbd.aGr a b=true:=by
    intro a b h;obtain ⟨ha,hb⟩:=q74 K.mLs h;exact K.fAC (v:=⟨a,ha⟩) (w:=⟨b,hb⟩) h
  have hfalse:∀ a b,arc (fG K.mtc false) a b=true →
      arc (q43 K.nbd.aGr) a b=true:=by
    intro a b h;obtain ⟨ha,hb⟩:=q74 K.mLs h;let v:K.Class:=⟨a,ha⟩;let w:K.Class:=⟨b,hb⟩;apply (K.nbd.cGB v w).mpr;intro adj;have no:=K.fAC (v:=v) (w:=w) h;have yes:=(K.nbd.gBt v w).mpr adj;rw[no] at yes
    contradiction
  have payment:=q135 (width.trans K.nbd.gLn.symm) htrue hfalse
    (K.nbd.actual_pays bound)
  apply K.nbd.passing_of_arcs width _ _ _ bound payment
  · intro v j hj
    rw[width] at hj;exact q73 K.mLs v.isLt hj
  · intro v w h
    exact (K.nbd.gBt v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.nbd.cGB v w).mp (hfalse _ _ h)
end Rlz
end Target
namespace Target
open G4F OC
open G4N
def Ext {N n:Nat} {D:OC N} {S:D.Spr} (K:Num S n) (g z:Graph):Prop :=
  g.length=n/\z.length=n ∧
  (∀ i j,arc g i j=true->arc K.aGr i j=true) ∧
  (∀ i j,arc z i j=true->arc (q43 K.aGr) i j=true)
section PGr
variable {N n:Nat} {D:OC N} {S:D.Spr} {K:Num S n}
variable {g z:Graph}
lemma Ext.on (fit:Ext K g z) (v w:Fin n) (hit:arc g v.val w.val=true) : K.cA v w :=
  (K.gBt v w).mp (fit.2.2.1 _ _ hit)
lemma Ext.off (fit:Ext K g z) (v w:Fin n) (hit:arc z v.val w.val=true) : ¬ K.cA v w :=
  (K.cGB v w).mp (fit.2.2.2 _ _ hit)
lemma Ext.outside (fit:Ext K g z) (v:Fin n) (j:Nat) (hj:g.length≤j) : arc g v.val j=false:=by
  apply Bool.eq_false_iff.mpr;intro hit;have h:=fit.2.2.1 _ _ hit;have out:=K.gOS v j (fit.1 ▸ hj);rw[show arc K.aGr v.val j=false from out] at h
  contradiction
lemma Ext.payment (fit:Ext K g z) {cap:Nat} (bound:S.excess≤cap) : pays g z K.uMsk cap=true :=
  q135 (fit.1.trans K.gLn.symm) fit.2.2.1 fit.2.2.2 (K.actual_pays bound)
lemma q34 (K:Num S n) {v w r:Fin n} (hv:¬ S.Branch (K.cW v)) (hw:¬ S.Branch (K.cW w)) (hr:¬ S.Branch (K.cW r)) (hvw:K.cA v w) (hvr:K.cA v r) : w=r:=by
  obtain ⟨_,vg⟩:=S.fAE (K.cWR v) hv (K.cWR w) hvw;obtain ⟨_,wg⟩:=S.fAE (K.cWR w) hw (K.cWR v) (S.aSy hvw);obtain ⟨_,rg⟩:=S.fAE (K.cWR r) hr (K.cWR v) (S.aSy hvr);apply K.cEI
  exact S.uNS (K.cWR v) (K.cWR w)
    (K.cWR r) hvw hvr vg wg rg
lemma q33 (K:Num S n) {v w a b:Fin n} (hv:¬ S.Branch (K.cW v)) (hw:¬ S.Branch (K.cW w)) (hvw:K.cA v w) (hva:K.cA v a) (hwb:K.cA w b) : K.cA a b:=by
  obtain ⟨_,vg⟩:=S.fAE (K.cWR v) hv (K.cWR w) hvw;obtain ⟨_,wg⟩:=S.fAE (K.cWR w) hw (K.cWR v) (S.aSy hvw)
  exact S.uNC (K.cWR v) (K.cWR w) hvw vg wg
    (K.cWR a) (K.cWR b) hva hwb
def sSp (g z:Graph) (u:Nat):Bool :=
  let us:=q111 g.length u
  us.all fun a=>us.all fun b =>
    !q130 g z a b &&
      (!arc g a b||us.all fun c=>!arc g a c||c == b)
lemma Ext.spill (fit:Ext K g z):sSp g z K.uMsk=true:=by
  unfold sSp;apply List.all_eq_true.mpr;intro a ha;obtain ⟨ha,ua⟩:=q113.mp ha;let A:Fin n:=⟨a,fit.1 ▸ ha⟩;have AUn:=(K.uMB A).mp ua;apply List.all_eq_true.mpr;intro b hb;obtain ⟨hb,ub⟩:=q113.mp hb;let B:Fin n:=⟨b,fit.1 ▸ hb⟩;have BUn:=(K.uMB B).mp ub;apply Bool.and_eq_true_iff.mpr
  constructor
  · rw[Bool.not_eq_true']
    apply q131 (fit.outside B);intro hit i j hi hj hai hbj;let I:Fin n:=⟨i,fit.1 ▸ hi⟩;let J:Fin n:=⟨j,fit.1 ▸ hj⟩;have cross:=q33 K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
    constructor
    · exact Bool.eq_false_iff.mpr fun off=>fit.off I J off cross
    · intro same
      have eq:I=J:=Fin.ext same;exact K.nCL J (eq ▸ cross)
  · by_cases hit:arc g a b=true
    · simp only[hit,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr;intro c hc;obtain ⟨hc,uc⟩:=q113.mp hc;let C:Fin n:=⟨c,fit.1 ▸ hc⟩;have CUn:=(K.uMB C).mp uc
      by_cases other:arc g a c=true
      · have same:=q34 K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
        have eq:c=b:=congrArg Fin.val same.symm;simp[other,eq]
      · simp[Bool.eq_false_iff.mpr other]
    · simp[Bool.eq_false_iff.mpr hit]
def aEd (g:Graph) (a b:Nat):Graph :=
  g.zipWith (·|||·) (q15 g.length [(a,b)])
@[simp] theorem addEdge_length (g:Graph) (a b:Nat) :
    (aEd g a b).length=g.length:=by
  simp[aEd,q15]
lemma q16 {a b i j:Nat} (hit:arc (aEd g a b) i j=true) : arc g i j=true\/(i=a/\j=b)\/(i=b/\j=a):=by
  let h:=q15 g.length [(a,b)];have len:h.length=g.length:=by simp[h,q15]
  have domain:i<g.length:=by
    by_contra! out
    unfold arc q117 at hit
    rw[List.getD_eq_default _ _ (n:=i) (by simpa using out),
      Nat.zero_testBit] at hit
    contradiction
  have bit:arc g i j=true\/arc h i j=true:=by
    unfold arc q117 at hit ⊢;change ((g.zipWith (·|||·) h).getD i 0).testBit j=true at hit
    rw[List.getD_eq_getElem _ _ (by simp[len,domain]),List.getElem_zipWith,
      Nat.testBit_or,Bool.or_eq_true] at hit
    rwa[List.getD_eq_getElem _ _ domain,List.getD_eq_getElem _ _ (by simpa[len] using domain)]
  rcases bit with yes|added
  · exact Or.inl yes
  · have ⟨e,mem,same⟩:=(q18 [(a,b)] domain).mp added
    obtain rfl:=List.mem_singleton.mp mem
    exact Or.inr (same.imp (fun p=>⟨p.1.symm,p.2.symm⟩)
      (fun p=>⟨p.1.symm,p.2.symm⟩))
lemma Ext.split (fit:Ext K g z) {a b:Nat} (ha:a<g.length) (hb:b<g.length) : Ext K g (aEd z a b)\/Ext K (aEd g a b) z:=by
  let A:Fin n:=⟨a,fit.1 ▸ ha⟩;let B:Fin n:=⟨b,fit.1 ▸ hb⟩
  by_cases e:K.cA A B
  · apply Or.inr
    refine ⟨by simp[fit.1],fit.2.1,?_,fit.2.2.2⟩;intro i j h;rcases q16 h with yes|⟨hia,hjb⟩|⟨hib,hja⟩
    · exact fit.2.2.1 _ _ yes
    · rw[hia,hjb]
      exact (K.gBt A B).mpr e
    · rw[hib,hja]
      exact (K.gBt B A).mpr ((K.cAS _ _).mp e)
  · apply Or.inl
    refine ⟨fit.1,by simp[fit.2.1],fit.2.2.1,?_⟩;intro i j h;rcases q16 h with no|⟨hia,hjb⟩|⟨hib,hja⟩
    · exact fit.2.2.2 _ _ no
    · rw[hia,hjb]
      exact (K.cGB A B).mpr e
    · rw[hib,hja]
      exact (K.cGB B A).mpr (fun h'=>e ((K.cAS _ _).mp h'))
end PGr
lemma Rlz.eFc {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S):Ext K.nbd (fG K.mtc true) (fG K.mtc false):=by
  refine ⟨q72 _ _,q72 _ _,?_,?_⟩
  · intro a b h
    obtain ⟨ha,hb⟩:=q74 K.mLs h;exact K.fAC (v:=⟨a,ha⟩) (w:=⟨b,hb⟩) h
  · intro a b h
    obtain ⟨ha,hb⟩:=q74 K.mLs h;let v:K.Class:=⟨a,ha⟩;let w:K.Class:=⟨b,hb⟩;apply (K.nbd.cGB v w).mpr;intro adj;have no:=K.fAC (v:=v) (w:=w) h;have yes:=(K.nbd.gBt v w).mpr adj;rw[no] at yes
    contradiction
end Target
namespace G4F.OC.Spr
open Finset
variable {N:Nat} {D:OC N} (S:D.Spr)
def OnSide (_:D.Spr) (gate vertex parent:Fin N):Prop :=
  D.isOr gate=false/\parent∈D.prs gate/\D.value {vertex} parent=true ∧
    ∀ other∈D.prs gate,other≠parent->D.value {vertex} other=false
lemma side_unique {g v a b:Fin N} (ha:S.OnSide g v a) (hb:S.OnSide g v b):a=b:=by
  by_contra ne
  have notB:=ha.2.2.2 b hb.2.1 (Ne.symm ne);exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)
lemma sOP {g v a b:Fin N} (hg:D.isOr g=false) (ha:a∈D.prs g) (hb:b∈D.prs g) (neq:a≠b) (yes:D.value {v} a=true) (no:D.value {v} b=false) : S.OnSide g v a:=by
  refine ⟨hg,ha,yes,?_⟩;intro w hw hn;rw[pPC ha hb neq,mem_insert,mem_singleton] at hw;exact (hw.resolve_left hn) ▸ no
lemma pair_crosses {v w:Fin N} (hv:v∈D.input) (hw:w∈D.input) (h:S.Adj v w) : ∃ g a b,a≠b/\S.OnSide g v a/\S.OnSide g w b:=by
  obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩:=S.first_meet hv hw h
  exact ⟨g,a,b,ne,S.sOP op ha hb ne vA vB,
    S.sOP op hb ha ne.symm wB wA⟩
lemma pin_occupies_side {u g:Fin N} (hu:u∈D.input) (exit:D.AEx u g) : S.OnSide g u (D.eW u):=by
  refine ⟨exit.2,D.ePr exit,S.oEn hu,?_⟩;intro w hw hne;apply Bool.eq_false_iff.mpr;intro yes;exact D.nPP exit hw hne ((D.uSg hu exit w).mp yes)
lemma pin_neighbors_cross {u v g:Fin N} (hu:u∈D.input) (hv:v∈D.input) (edge:S.Adj u v) (exit:D.AEx u g) : ∃ parent,parent≠D.eW u/\S.OnSide g v parent:=by
  obtain ⟨z,hz,ne⟩:=D.oPr exit
  have zero:D.value {v} (D.eW u)=false:=by
    apply Bool.eq_false_iff.mpr;intro yes;exact (S.sNA hu hv yes) edge
  exact ⟨z,ne,S.sOP exit.2 hz (D.ePr exit) ne
    (S.eGd hu hv edge exit hz ne) zero⟩
lemma pSD {u v g:Fin N} (hu:u∈D.input) (h:S.OnSide g v (D.eW u)) : ∀ w,S.Adj u w->S.Adj v w:=S.sDm hu h.2.2.1
lemma oSB {g v a:Fin N} (side:S.OnSide g v a) : g∈q91 D.prs (S.active v):=by
  rcases side with ⟨op,ha,active,other⟩
  have gi:g∉D.input:=by
    intro gi;simp[D.inP _ gi] at ha
  have ne:∃ b∈D.prs g,b≠a:=by
    have card:=D.pCd _ gi
    obtain ⟨b,hb⟩:=card_pos.mp (show 0<((D.prs g).erase a).card by
      rw[card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩:=ne
  have off:g∉S.active v:=by
    intro live;have yes:=S.aEq.mp live;rw[D.gtV _ _ gi,if_neg (by simp[op]),decide_eq_true_eq] at yes;exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only[q91,mem_filter,mem_univ,true_and];exact ⟨off,a,S.aEq.mpr active,ha⟩
lemma cut_budget {v:Fin N} (hv:v∈D.input) (branch:Finset (Fin N)) (eachBranch:∀ w∈branch,2≤D.outdeg w) (gates:Finset (Fin N)) (counted:∀ g∈gates,∃ parent,S.OnSide g v parent) : gates.card≤1+(S.active v∩branch).card+(S.excess - branch.card):=by
  apply Nat.le_trans _ (S.bBE hv branch eachBranch);apply card_le_card;intro g hg;obtain ⟨p,hp⟩:=counted g hg;exact S.oSB hp
end G4F.OC.Spr
namespace G4C
structure Cut where
  posA:Nat
  posB:Nat
  negA:Nat
  negB:Nat
  pinA:Nat
  pinB:Nat
deriving DecidableEq
def flip (c:Cut):Cut :=
  ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩
def q9 (v:Nat) (c:Cut):Cut :=
  if c.posA.testBit v then c else flip c
def q189 (v:Nat) (c:Cut):Bool:=(c.posA|||c.posB).testBit v
def q115 (a b:Cut):Option Cut :=
  let r:Cut:=⟨a.posA|||b.posA,a.posB|||b.posB,a.negA|||b.negA,
    a.negB|||b.negB,a.pinA|||b.pinA,a.pinB|||b.pinB⟩
  if (r.posA&&&r.posB) != 0||(r.posA&&&r.negA) != 0||(r.posB&&&r.negB) != 0 ||
      (a.pinA != 0&&b.pinA != 0)||(a.pinB != 0&&b.pinB != 0)
  then none else some r
def q171 {α:Type}:List α->List (α×List α)
  | []=>[]
  | h :: t=>(h,t) :: (q171 t).map fun (x,rest)=>(x,h :: rest)
def q173 {α:Type}:List α->List (α×α×List α)
  | []=>[]
  | a :: rest =>
    (q171 rest).map (fun (b,q125)=>(a,b,q125)) ++
    (q173 rest).map (fun (b,c,q125)=>(b,c,a :: q125))
def next (v:Nat) (cuts:List Cut):List (List Cut) :=
  let used:=cuts.filter (q189 v);let other:=cuts.filter (fun c=>!q189 v c)
  (q173 used).filterMap fun (a,b,rest) =>
    (q115 (q9 v a) (q9 v b)).map fun output=>output :: (rest++other)
def q69 (cap:List Nat) (cuts:List Cut) (v:Nat):Nat :=
  ((cuts.filter (q189 v)).length - cap.getD v 0)
lemma q172 {α:Type} (prior after:List α) (chosen:α) : (chosen,prior++after)∈q171 (prior++chosen :: after):=by
  induction prior with
  | nil=>simp[q171]
  | cons a rest ih =>
    rw[List.cons_append,List.cons_append,q171];apply List.mem_cons_of_mem;exact List.mem_map.mpr ⟨(chosen,rest++after),ih,rfl⟩
lemma q174 {α:Type} (prior between after:List α) (a b:α) : (a,b,prior++between++after) ∈ q173 (prior++a :: (between++b :: after)):=by
  induction prior with
  | nil =>
    apply List.mem_append_left;exact List.mem_map.mpr ⟨(b,between++after),q172 between after b,rfl⟩
  | cons x rest ih =>
    rw[List.cons_append,List.cons_append,List.cons_append,q173];apply List.mem_append_right;exact List.mem_map.mpr ⟨(a,b,rest++between++after),ih,rfl⟩
end G4C
namespace G4C
def q119 (a b:Cut):Bool :=
  if a.posA≠b.posA then decide (a.posA<b.posA)
  else if a.posB≠b.posB then decide (a.posB<b.posB)
  else if a.negA≠b.negA then decide (a.negA<b.negA)
  else decide (a.negB≤b.negB)
def insert (x:Cut):List Cut->List Cut
  | []=>[x]
  | y :: ys=>if q119 x y then x :: y :: ys else y :: insert x ys
def cnl (cuts:List Cut):List Cut :=
  cuts.foldr (fun c rest=>let d:=flip c;insert (if q119 c d then c else d) rest) []
def q198 (step:List Cut->List Nat->Option (List Nat)) : List (List Cut)->List Nat->Option (List Nat)
  | [],history=>some history
  | current :: rest,history=>(step current history).bind (q198 step rest)
def check (cap:List Nat):Nat->List Cut->List Nat->Option (List Nat)
  | 0,_,_=>none
  | _+1,_,[]=>none
  | fuel+1,board,v :: history =>
    if q69 cap board v == 0 then none
    else q198 (check cap fuel) ((next v board).map cnl) history
lemma q13 {step:List Cut->List Nat->Option (List Nat)} {all:List (List Cut)} {input output:List Nat} (checked:q198 step all input=some output) {want:List Cut} (hw:want∈all) : ∃ before after,step want before=some after:=by
  induction all generalizing input with
  | nil=>cases hw
  | cons top rest ih =>
    simp only[q198] at checked
    cases hs:step top input with
    | none=>simp[hs] at checked
    | some mid =>
      rw[hs] at checked;rcases List.mem_cons.mp hw with same|tail
      · subst want
        exact ⟨input,mid,hs⟩
      · exact ih checked tail
lemma q30 {P:List Cut->Prop} {cap:List Nat} (cover:∀ {board v},P board->0<q69 cap board v → ∃ child∈next v board,P (cnl child)) {fuel:Nat} {board:List Cut} {trace rmd:List Nat} (checked:check cap fuel board trace=some rmd):¬ P board:=by
  induction fuel generalizing board trace rmd with
  | zero=>simp[check] at checked
  | succ fuel ih =>
    intro q140
    cases trace with
    | nil=>simp[check] at checked
    | cons vertex past =>
      by_cases empty:q69 cap board vertex=0
      · simp[check,empty] at checked
      · have over:0<q69 cap board vertex:=Nat.pos_of_ne_zero empty
        obtain ⟨child,mem,yes⟩:=cover q140 over
        have ok:q198 (check cap fuel) ((next vertex board).map cnl) past=some rmd:=by
          simpa[check,empty] using checked
        obtain ⟨front,back,run⟩:=q13 ok (List.mem_map_of_mem mem);exact ih run yes
end G4C
namespace G4C
structure Model (cap:List Nat) where
  side:Nat->Nat->Bool->Bool
  opposite:∀ gate v,side gate v false=true->side gate v true=false
  capacity:∀ (v:Nat) (gates:List Nat),gates.Nodup →
    (∀ g∈gates,∃ b,side g v b=true)->gates.length≤cap.getD v 0
structure Paints {cap:List Nat} (M:Model cap) (c:Cut) (g:Nat) (o:Bool):Prop where
  left:∀ v,c.posA.testBit v=true->M.side g v o=true
  right:∀ v,c.posB.testBit v=true->M.side g v (!o)=true
  fLf:∀ v,c.negA.testBit v=true->M.side g v o=false
  fRg:∀ v,c.negB.testBit v=true->M.side g v (!o)=false
def Bare (c:Cut):Prop:=c.pinA=0/\c.pinB=0
def Fsb {cap:List Nat} (M:Model cap) (board:List Cut):Prop :=
  ∀ c∈board,Bare c/\∃ code:Nat×Bool,Paints M c code.1 code.2
lemma q118 {cap:List Nat} (M:Model cap) {g v:Nat} {o:Bool} (a:M.side g v o=true) (b:M.side g v (!o)=true):False:=by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
lemma q128 {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool} {c:Cut} (h:Paints M c g o):Paints M (flip c) g (!o):=by
  refine ⟨h.right,?_,h.fRg,?_⟩
  · simpa[flip] using h.left
  · simpa[flip] using h.fLf
lemma q127 {cap:List Nat} {M:Model cap} {g v:Nat} {o:Bool} {c:Cut} (h:Paints M c g o) (q187:q189 v c=true) : ∃ color:Bool,Paints M (q9 v c) g color/\M.side g v color=true:=by
  rw[q189,Nat.testBit_or,Bool.or_eq_true] at q187
  by_cases yes:c.posA.testBit v=true
  · exact ⟨o,by simpa[q9,yes] using h,h.left _ yes⟩
  · have other:=q187.resolve_left yes
    exact ⟨!o,by simpa[q9,yes] using q128 h,h.right _ other⟩
lemma q23 {c:Cut} (base:Bare c) (v:Nat):Bare (q9 v c):=by
  rcases base with ⟨a,b⟩
  by_cases has:c.posA.testBit v=true <;> simp[q9,has,Bare,flip,a,b]
lemma q120 {p q:Nat} (separate:∀ v,p.testBit v=true->q.testBit v=true->False) : p&&&q=0:=by
  apply Nat.eq_of_testBit_eq;intro v;simp only[Nat.testBit_and,Nat.zero_testBit]
  cases hp:p.testBit v <;> cases hq:q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)
lemma q129 {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool} {a b:Cut} (ha:Paints M a g o) (hb:Paints M b g o) (pa:Bare a) (pb:Bare b):∃ r,q115 a b=some r/\Bare r/\Paints M r g o:=by
  let r:Cut:=⟨a.posA|||b.posA,a.posB|||b.posB,a.negA|||b.negA,
    a.negB|||b.negB,a.pinA|||b.pinA,a.pinB|||b.pinB⟩
  have all:Paints M r g o:=by
    constructor
    · intro v h
      simp only[r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only[r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only[r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.fLf v) (hb.fLf v)
    · intro v h
      simp only[r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.fRg v) (hb.fRg v)
  have cross:r.posA&&&r.posB=0:=q120
    (fun v x y=>q118 M (all.left v x) (all.right v y))
  have absentA:r.posA&&&r.negA=0:=q120
    (fun v x y=>Bool.false_ne_true ((all.fLf v y).symm.trans (all.left v x)))
  have absentB:r.posB&&&r.negB=0:=q120
    (fun v x y=>Bool.false_ne_true ((all.fRg v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA&&&r.posB) != 0||(r.posA&&&r.negA) != 0||(r.posB&&&r.negB) != 0 ||
        (a.pinA != 0&&b.pinA != 0)||(a.pinB != 0&&b.pinB != 0)
      then none else some r)=some r
    simp[cross,absentA,absentB,pa.1,pa.2]
  · simp[r,Bare,pa.1,pa.2,pb.1,pb.2]
lemma q88 {x a:Cut} {board:List Cut} (h:x∈insert a board):x=a\/x∈board:=by
  induction board with
  | nil=>simpa[insert] using h
  | cons y ys ih =>
    unfold insert at h
    split at h
    · exact List.mem_cons.mp h
    · rcases List.mem_cons.mp h with same|later
      · exact Or.inr (same ▸ List.mem_cons_self)
      · rcases ih later with head|rest
        · exact Or.inl head
        · exact Or.inr (List.mem_cons_of_mem _ rest)
lemma fCn {cap:List Nat} {M:Model cap} {board:List Cut} (h:Fsb M board):Fsb M (cnl board):=by
  induction board with
  | nil=>intro x hx;cases hx
  | cons a list ih =>
    have tail:Fsb M list:=fun c hc=>h c (List.mem_cons_of_mem _ hc);intro c hc;change c∈insert (if q119 a (flip a) then a else flip a) (cnl list) at hc;rcases q88 hc with new|old
    · obtain ⟨pins,s,actual⟩:=h a List.mem_cons_self
      rw[new]
      by_cases erl:q119 a (flip a)=true
      · simpa[erl] using h a List.mem_cons_self
      · simp only[erl,ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,q128 actual⟩
    · exact ih tail c old
lemma q40 {α β:Type} [DecidableEq β] (f:α->β) (l:List α) (duplicated:¬(l.map f).Nodup) : ∃ pre mid post a b,l=pre++a :: (mid++b :: post)/\f a=f b:=by
  induction l with
  | nil=>exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha:f a∈old.map f
    · obtain ⟨b,inB,eq⟩:=List.mem_map.mp ha
      obtain ⟨mid,post,form⟩:=List.append_of_mem inB;exact ⟨[],mid,post,a,b,by simp[form],eq.symm⟩
    · have rest:¬List.Nodup (old.map f):=by
        intro yes;exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩:=ih rest;exact ⟨a::pre,mid,post,b,c,by simp[form],eq⟩
lemma q179 {cap:List Nat} (M:Model cap) {board:List Cut} {v:Nat} (q140:Fsb M board) (over:0<q69 cap board v) : ∃ child∈next v board,Fsb M child:=by
  classical
  let used:=board.filter (q189 v)
  let code (c:Cut):Nat×Bool :=
    if h:c∈board then Classical.choose (q140 c h).2 else (0,false)
  have paint (c:Cut) (hc:c∈board):Paints M c (code c).1 (code c).2:=by
    have chosen:=Classical.choose_spec (q140 c hc).2;simpa[code,hc] using chosen
  have isOn (c:Cut) (hc:c∈used):∃ o,M.side (code c).1 v o=true:=by
    have test:=List.mem_filter.mp hc;obtain ⟨color,_,psG⟩:=q127 (paint c test.1) test.2;exact ⟨color,psG⟩
  let batch:=used.map (fun c=>(code c).1)
  have duplicate:¬batch.Nodup:=by
    intro no
    have less:=M.capacity v batch no (by
      intro g hg;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hg;exact isOn c hc)
    have hf:batch.length=used.length:=by simp[batch]
    change 0<used.length - cap.getD v 0 at over;omega
  obtain ⟨pre,mid,post,a,b,shape,same⟩:=q40 (fun c=>(code c).1) used duplicate;have ha:a∈used:=by simp[shape]
  have hb:b∈used:=by simp[shape]
  have aTest:=List.mem_filter.mp ha;have bTest:=List.mem_filter.mp hb;obtain ⟨oa,pa,ta⟩:=q127 (paint a aTest.1) aTest.2;obtain ⟨ob,pb,tb⟩:=q127 (paint b bTest.1) bTest.2;rw[← same] at pb tb
  have color:oa=ob:=by
    cases oa <;> cases ob
    · rfl
    · exact False.elim (q118 M (o:=false) ta tb)
    · exact False.elim (q118 M (o:=true) ta tb)
    · rfl
  rw[← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩:=q129 pa pb
    (q23 (q140 a aTest.1).1 v) (q23 (q140 b bTest.1).1 v)
  let other:=board.filter (fun c=>!q189 v c);let tail:=pre++mid++post;refine ⟨out :: (tail++other),?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(a,b,tail),?_,?_⟩
    · change (a,b,tail)∈q173 used
      rw[shape];exact q174 pre mid post a b
    · change ((q115 (q9 v a) (q9 v b)).map (fun c=>c :: (tail++other))) =
        some (out :: (tail++other))
      rw[existsMerge];rfl
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|rest
    · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
    · apply q140
      rcases List.mem_append.mp rest with before|elsewhere
      · have enters:c∈used:=by
          change c∈(pre++mid)++post at before;rw[shape];rcases List.mem_append.mp before with erl|later
          · rcases List.mem_append.mp erl with first|middle
            · exact List.mem_append_left _ first
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
        exact (List.mem_filter.mp enters).1
      · exact (List.mem_filter.mp elsewhere).1
lemma mEx3 {cap:List Nat} {fuel:Nat} {board:List Cut} {recipe:List Nat} (checked:check cap fuel board recipe=some []) (M:Model cap):¬Fsb M board:=by
  apply q30 (P:=Fsb M) ?_ checked;intro board v q140 over;obtain ⟨child,listed,good⟩:=q179 M q140 over;exact ⟨child,listed,fCn good⟩
end G4C
namespace G4C
open Finset
open G4N
open G4F
open OC
def q159 (n:Nat) (p:Nat->Bool):Nat :=
  q96 ((List.range n).filter p)
lemma q160 {n v:Nat} {p:Nat->Bool} : (q159 n p).testBit v=true↔v<n/\p v=true:=by
  simp[q159,q98]
def q157 (graph:Graph) (a b:Nat):Bool :=
  (q117 graph a).testBit b
def q24 (graph:Graph) (u:Nat) (a b:Nat):Bool :=
  decide (a<b)&&(!u.testBit a&&(!u.testBit b&&q157 graph a b))
def q132 (a b:Nat):Cut:=⟨1<<<a,1<<<b,0,0,0,0⟩
def q89 (zeros:Graph) (a b:Nat):Bool :=
  (a == b)||q157 zeros a b
def q137 (n:Nat) (graph zeros:Graph) (u a b:Nat):Bool :=
  (u.testBit b&&decide (b≠a)) ||
    (List.range n).any (fun z=>q157 graph a z&&q89 zeros b z)
def q138 (n:Nat) (graph zeros:Graph) (u a:Nat):Cut :=
  ⟨1<<<a,q159 n (q157 graph a),q159 n (q137 n graph zeros u a),0,0,0⟩
def rCt (n:Nat) (graph zeros:Graph) (u:Nat):List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if q24 graph u a b then some (q132 a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (q138 n graph zeros u a) else none)
lemma q156 {n u:Nat} {graph zeros:Graph} {c:Cut} (member:c∈rCt n graph zeros u) : (∃ a b:Fin n,q24 graph u a.val b.val=true/\c=q132 a.val b.val) ∨ (∃ a:Fin n,u.testBit a.val=true/\c=q138 n graph zeros u a.val):=by
  rcases List.mem_append.mp member with edge|pin
  · obtain ⟨a,ha,hit⟩:=List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩:=List.mem_filterMap.mp hit;have aLt:a<n:=List.mem_range.mp ha;have bLt:b<n:=List.mem_range.mp hb
    by_cases h:q24 graph u a b=true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa[h,eq_comm] using found⟩
    · simp[h] at found
  · obtain ⟨a,ha,found⟩:=List.mem_filterMap.mp pin
    have aLt:a<n:=List.mem_range.mp ha
    by_cases h:u.testBit a=true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa[h,eq_comm] using found⟩
    · simp[h] at found
def q152 (n u:Nat):Nat :=
  (List.range n).countP (fun w=>!u.testBit w)
def q158 (n:Nat) (graph zeros:Graph) (u v w:Nat):Bool :=
  !u.testBit w&&(List.range n).all (fun z=>!q157 graph w z||!q89 zeros v z)
def q153 (n mEx:Nat) (graph zeros:Graph) (u v:Nat):Nat :=
  if u.testBit v then 1 else
    1+(mEx - q152 n u)+(List.range n).countP (q158 n graph zeros u v)
def rCp (n mEx:Nat) (graph zeros:Graph) (u:Nat):List Nat :=
  (List.range n).map (q153 n mEx graph zeros u)
lemma q154 {n v:Nat} (mEx:Nat) (graph zeros:Graph) (u:Nat) (h:v<n) : (rCp n mEx graph zeros u).getD v 0=q153 n mEx graph zeros u v:=by
  rw[List.getD_eq_getElem _ _ (by simpa[rCp] using h)];simp[rCp]
lemma q49 (n:Nat) (p:Nat->Bool) : (List.range n).countP p=((univ:Finset (Fin n)).filter (fun v=>p v.val=true)).card:=by
  let marks:=(List.range n).filter p;let indices:=(univ:Finset (Fin n)).filter (fun v=>p v.val=true)
  have eq:marks.toFinset=indices.image Fin.val:=by
    ext j
    rw[List.mem_toFinset,mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩:j<n/\p j=true:=by simpa[marks] using h
      exact ⟨⟨j,h1⟩,by simp[indices,h2],rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k:p j.val=true:=(mem_filter.mp h).2;simp[marks,j.isLt,k]
  have unique:marks.Nodup:=(List.nodup_range (n:=n)).filter _
  calc
    (List.range n).countP p=marks.length:=by simp[marks,List.countP_eq_length_filter]
    _=marks.toFinset.card:=(List.toFinset_card_of_nodup unique).symm
    _=(indices.image Fin.val).card:=by rw[eq]
    _=indices.card:=card_image_of_injective _ Fin.val_injective
section Act
variable {N n:Nat} {D:OC N} (S:D.Spr)
noncomputable def q199 (D:OC N) (g p:Fin N):Bool:=by
  classical
  exact decide (∃ a∈D.prs g,a<p)
lemma q200 {g p q:Fin N} (hp:p∈D.prs g) (hq:q∈D.prs g) (ne:p≠q):q199 D g q=!q199 D g p:=by
  classical
  unfold q199;rw[pPC hp hq ne]
  by_cases less:p<q
  · have notLess:¬ q<p:=not_lt_of_ge (le_of_lt less)
    simp[less,notLess]
  · have reverse:q<p:=lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp[less,reverse]
noncomputable def q4 (rep:Fin n->Fin N) (g v:Nat) (b:Bool):Bool:=by
  classical
  exact if hg:g<N then
    if hv:v<n then
      decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p/\q199 D ⟨g,hg⟩ p=b)
    else false
  else false
lemma q7 (rep:Fin n->Fin N) (g:Fin N) (v:Fin n) (b:Bool) : q4 S rep g.val v.val b=true ↔ ∃ p,S.OnSide g (rep v) p/\q199 D g p=b:=by
  simp[q4,g.isLt,v.isLt]
lemma q5 (rep:Fin n->Fin N) {g v:Nat} {b:Bool} (h:q4 S rep g v b=true):g<N/\v<n:=by
  by_cases gOk:g<N
  · by_cases vOk:v<n
    · exact ⟨gOk,vOk⟩
    · simp[q4,gOk,vOk] at h
  · simp[q4,gOk] at h
lemma q8 (rep:Fin n->Fin N) (g v:Nat) (h:q4 S rep g v false=true):q4 S rep g v true=false:=by
  obtain ⟨gOk,vOk⟩:=q5 S rep h;let g':Fin N:=⟨g,gOk⟩;let v':Fin n:=⟨v,vOk⟩;obtain ⟨a,sideA,colorA⟩:=(q7 S rep g' v' false).mp h;apply Bool.eq_false_iff.mpr;intro both;obtain ⟨b,sideB,colorB⟩:=(q7 S rep g' v' true).mp both;have e:=S.side_unique sideA sideB;rw[← e,colorA] at colorB
  contradiction
lemma q191 {v ex g p:Fin N} (vi:v∈D.input) (exit:D.AEx v ex) (on:S.OnSide g v p):g=ex:=by
  have path:=(D.uSg vi exit p).mp on.2.2.1;rcases D.eOF (D.eSp v) p path with last|⟨next,hnext⟩
  · rw[last] at on
    exact D.uUs exit.1 on.2.1
  · have eq:=D.uUs hnext.1 on.2.1
    have op:=on.1;rw[eq,hnext.2] at op
    contradiction
lemma q161 (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input) (separate:Function.Injective (fun v=>D.eW (rep v))) (nbr:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b)) (graph zeros:Graph) (u mEx:Nat) (edgeSpec:∀ a b:Fin n,q157 graph a.val b.val=true->S.Adj (rep a) (rep b)) (noEdge:∀ a b:Fin n,q157 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b)) (uSp:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a)) (excessBound:S.excess≤mEx) (v:Fin n) (gates:Finset (Fin N)) (counted:∀ g∈gates,∃ p,S.OnSide g (rep v) p) : gates.card≤(rCp n mEx graph zeros u).getD v.val 0:=by
  classical
  rw[q154 _ _ _ _ v.isLt]
  by_cases noFork:u.testBit v.val=true
  · obtain ⟨w,adj⟩:=nbr v
    obtain ⟨ex,hex⟩:=S.fAE (input v) ((uSp v).mp noFork) (input w) adj
    have sub:gates⊆{ex}:=by
      intro g hg;obtain ⟨p,hp⟩:=counted g hg;exact Finset.mem_singleton.mpr (q191 S (input v) hex hp)
    have count:=card_le_card sub;simpa[q153,noFork] using count
  · let forked:=(univ:Finset (Fin n)).filter (fun w=>!u.testBit w.val=true)
    let terminal (w:Fin n):=D.eW (rep w);let branch:=forked.image terminal
    have cardBranch:branch.card=q152 n u:=by
      rw[card_image_of_injective forked separate];exact (q49 n (fun w=>!u.testBit w)).symm
    have each:∀ w∈branch,2≤D.outdeg w:=by
      intro w hw;obtain ⟨j,hj,rfl⟩:=mem_image.mp hw;have off:!u.testBit j.val=true:=(mem_filter.mp hj).2
      have warm:S.Branch (rep j):=by
        by_contra no
        rw[(uSp j).mpr no] at off
        contradiction
      exact warm
    let sources:=(univ:Finset (Fin n)).filter (fun w=>q158 n graph zeros u v.val w.val=true)
    have inclusion:S.active (rep v)∩branch⊆sources.image terminal:=by
      intro w hw;obtain ⟨j,hj,rfl⟩:=mem_image.mp (mem_inter.mp hw).2;have sig:=S.aEq.mp (mem_inter.mp hw).1
      have dmn (z:Fin n) (edge:q157 graph j.val z.val=true) :
          (!q89 zeros v.val z.val)=true:=by
        cases off:q89 zeros v.val z.val
        · rfl
        exfalso
        have on:=S.sDm (input j) sig (rep z) (edgeSpec j z edge);rcases Bool.or_eq_true_iff.mp off with same|known
        · have eq:v=z:=Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
        unfold q158;rw[Bool.and_eq_true];refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩;intro z hz;let z':Fin n:=⟨z,List.mem_range.mp hz⟩
        by_cases alt:q157 graph j.val z=true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dmn z' alt))
        · simp[Bool.eq_false_iff.mpr alt]⟩,rfl⟩
    have sigCount:(S.active (rep v)∩branch).card≤(List.range n).countP (q158 n graph zeros u v.val):=by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((q49 n (q158 n graph zeros u v.val)).symm.le))
    have spend:=S.cut_budget (input v) branch each gates counted
    have extra:S.excess - branch.card≤mEx - q152 n u:=by
      rw[cardBranch];exact Nat.sub_le_sub_right excessBound _
    simp only[q153,noFork,Bool.false_eq_true,ite_false];omega
end Act
end G4C
namespace G4C
open Finset
open G4N
open G4F
open OC
section Act
variable {N n:Nat} {D:OC N} (S:D.Spr)
lemma q6 (rep:Fin n->Fin N) (cap:List Nat) (bound:∀ v:Fin n,∀ gates:Finset (Fin N), (∀ g∈gates,∃ p,S.OnSide g (rep v) p)->gates.card≤cap.getD v.val 0) (v:Nat) (gates:List Nat) (unique:gates.Nodup) (hit:∀ g∈gates,∃ b,q4 S rep g v b=true) : gates.length≤cap.getD v 0:=by
  classical
  by_cases vOk:v<n
  · let j:Fin n:=⟨v,vOk⟩
    have bounded (g:Nat) (hg:g∈gates):g<N:=by
      obtain ⟨b,hb⟩:=hit g hg;exact (q5 S rep hb).1
    let actual:=(univ:Finset (Fin N)).filter fun g=>g.val∈gates
    have mapEq:actual.image Fin.val=gates.toFinset:=by
      ext k
      rw[mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (mem_filter.mp hg).2
      · intro hk
        let g:Fin N:=⟨k,bounded k hk⟩;exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have count:actual.card=gates.length:=by
      rw[← List.toFinset_card_of_nodup unique,← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used:=bound j actual (by
      intro g hg;obtain ⟨b,ok⟩:=hit g.val (mem_filter.mp hg).2;obtain ⟨p,on,_⟩:=(q7 S rep g j b).mp ok;exact ⟨p,on⟩)
    simpa[count,j] using used
  · cases gates with
    | nil=>exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩:=hit g List.mem_cons_self;exact (vOk (q5 S rep ok).2).elim
noncomputable def nRM (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input) (separate:Function.Injective (fun v=>D.eW (rep v))) (nbr:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b)) (graph zeros:Graph) (u mEx:Nat) (edgeSpec:∀ a b:Fin n,q157 graph a.val b.val=true->S.Adj (rep a) (rep b)) (noEdge:∀ a b:Fin n,q157 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b)) (uSp:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a)) (excessBound:S.excess≤mEx):Model (rCp n mEx graph zeros u) where
  side:=q4 S rep
  opposite:=q8 S rep
  capacity:=q6 S rep _
    (q161 S rep input separate nbr graph zeros u mEx edgeSpec noEdge uSp excessBound)
lemma q121 {a v:Nat} (h:(1<<<a).testBit v=true):v=a:=by
  rw[q123] at h;exact of_decide_eq_true h
lemma rCF (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input) (separate:Function.Injective (fun v=>D.eW (rep v))) (nbr:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b)) (graph zeros:Graph) (u mEx:Nat) (edgeSpec:∀ a b:Fin n,q157 graph a.val b.val=true->S.Adj (rep a) (rep b)) (noEdge:∀ a b:Fin n,q157 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b)) (uSp:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a)) (excessBound:S.excess≤mEx) : Fsb (nRM S rep input separate nbr graph zeros u mEx edgeSpec noEdge uSp excessBound) (rCt n graph zeros u):=by
  intro cut member;rcases q156 member with ⟨a,b,yes,rfl⟩|⟨a,unbranched,rfl⟩
  · have on:q157 graph a.val b.val=true:=by
      simp only[q24,Bool.and_eq_true] at yes;exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩:=S.pair_crosses (input a) (input b) (edgeSpec a b on);refine ⟨⟨rfl,rfl⟩,⟨g.val,q199 D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same:v=a.val:=q121 vbit;subst v;exact (q7 S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same:v=b.val:=q121 vbit;subst v;exact (q7 S rep g b _).mpr ⟨y,hy,q200 hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp[q132] at absent
    · intro v absent
      simp[q132] at absent
  · obtain ⟨w,adj⟩:=nbr a
    obtain ⟨g,exit⟩:=S.fAE (input a) ((uSp a).mp unbranched) (input w) adj;let ePn:=D.eW (rep a);have own:S.OnSide g (rep a) ePn:=S.pin_occupies_side (input a) exit;refine ⟨⟨rfl,rfl⟩,⟨g.val,q199 D g ePn⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same:v=a.val:=q121 vbit;subst v;exact (q7 S rep g a _).mpr ⟨ePn,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩:=q160.mp vbit;let b:Fin n:=⟨v,vlt⟩
      obtain ⟨p,other,on⟩:=S.pin_neighbors_cross (input a) (input b)
        (edgeSpec a b neighbor) exit
      exact (q7 S rep g b _).mpr ⟨p,on,q200 own.2.1 on.2.1 other.symm⟩
    · intro v vbit
      obtain ⟨vlt,fbn⟩:=q160.mp vbit;let b:Fin n:=⟨v,vlt⟩;apply Bool.eq_false_iff.mpr;intro pos;obtain ⟨p,active,color⟩:=(q7 S rep g b (q199 D g ePn)).mp pos
      have equality:p=ePn:=by
        by_contra nonsame
        have reverse:ePn≠p:=fun same=>nonsame same.symm;have oth:=q200 own.2.1 active.2.1 reverse
        have impossible:q199 D g ePn=!q199 D g ePn :=
          color.symm.trans oth
        cases eval:q199 D g ePn <;> simp[eval] at impossible
      have onEnd:S.OnSide g (rep b) (D.eW (rep a)):=by
        rw[equality] at active;exact active
      unfold q137 at fbn;rw[Bool.or_eq_true] at fbn;rcases fbn with alt|alt
      · rw[Bool.and_eq_true] at alt
        have noBranch:u.testBit b.val=true:=alt.1;have neVal:b.val≠a.val:=of_decide_eq_true alt.2;obtain ⟨w',adj'⟩:=nbr b;obtain ⟨gb,exitb⟩:=S.fAE (input b) ((uSp b).mp noBranch) (input w') adj';have path:=(D.uSg (input b) exitb (D.eW (rep a))).mp onEnd.2.2.1;have ends:=D.pJE (D.eSp (rep a)).1 path;exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,q40⟩:=List.any_eq_true.mp alt
        let c:Fin n:=⟨w,List.mem_range.mp wmem⟩;rw[Bool.and_eq_true] at q40;obtain ⟨aEdge,bAbsent⟩:=q40;have reached:=S.pSD (input a) onEnd (rep c) (edgeSpec a c aEdge);rcases Bool.or_eq_true_iff.mp bAbsent with same|known
        · have eq:b=c:=Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ reached)
        · exact noEdge b c known reached
    · intro v vbit
      simp[q138] at vbit
end Act
end G4C
namespace G4F.OC.Spr
open Finset
open scoped BigOperators
variable {N:Nat} {D:OC N} (S:D.Spr)
def aEx (x:Fin N):Nat :=
  ∑ w∈S.active x,(D.outdeg w - 1)
def TBd (x:Fin N):Prop :=
  (q91 D.prs (S.active x)).card=1+S.aEx x
lemma q56 (A:Finset (Fin N)) (used:∀ w∈A,1≤D.outdeg w) : (∑ g:Fin N,(D.prs g∩A).card) = (∑ w∈A,(D.outdeg w - 1))+A.card:=by
  rw[← q181 D.prs A];change (∑ w∈A,D.outdeg w)=_;rw[card_eq_sum_ones A,← sum_add_distrib];exact sum_congr rfl fun w hw=>(Nat.sub_add_cancel (used w hw)).symm
lemma active_used {x:Fin N} (hx:x∈D.input) {w:Fin N} (hw:w∈S.active x):1≤D.outdeg w:=by
  have hn:w≠S.output:=by
    intro eq;have on:=S.aEq.mp hw;rw[eq,S.sF x hx] at on
    contradiction
  exact S.eWU w hn
lemma q93 {A:Finset (Fin N)} {g:Fin N} (h:g∈q91 D.prs A):g∉A/\∃ p∈A,p∈D.prs g:=by
  simpa only [q91,mem_filter,mem_univ,true_and] using h
lemma tPC {x g:Fin N} (hx:x∈D.input) (t:S.TBd x) (hg:g∈S.active x) : (D.prs g∩S.active x).card≤1:=by
  classical
  by_cases eq:g=x
  · subst g
    simp[D.inP _ hx]
  let A:=S.active x;let B:=q91 D.prs A;let f (w:Fin N):=(D.prs w∩A).card;have xIn:x∈A:=S.aEq.mpr (by simp[D.inV _ _ hx])
  have takeA (w:Fin N) (hw:w∈A.erase x):1≤f w :=
    card_pos.mpr (S.aPn hx w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w:Fin N) (hw:w∈B):1≤f w:=by
    obtain ⟨_,p,hp,hread⟩:=q93 (D:=D) hw;exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis:Disjoint (A.erase x) B:=by
    rw[Finset.disjoint_left];intro w ha hb;exact (q93 (D:=D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict:A.card - 1<∑ w∈A.erase x,f w:=by
    have grow:=Finset.sum_lt_sum (s:=A.erase x) (f:=fun _=>1) (g:=f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa[card_erase_of_mem xIn] using grow
  have bCount:B.card≤∑ w∈B,f w:=by
    simpa using Finset.sum_le_sum (s:=B) (f:=fun _=>1) (g:=f) takeB
  have fit:=Finset.sum_le_sum_of_subset (f:=f) (subset_univ (A.erase x∪B));rw[sum_union dis] at fit
  have total:∑ w:Fin N,f w=S.aEx x+A.card :=
    q56 A (fun w hw=>S.active_used hx hw)
  have budget:B.card=1+S.aEx x:=t;have Apos:0<A.card:=card_pos.mpr ⟨x,xIn⟩;omega
lemma q82 {g p:Fin N} (read:p∈D.prs g):g∉D.input:=by
  intro h;simpa[D.inP _ h] using read
lemma active_or_of_tight {x g:Fin N} (hx:x∈D.input) (t:S.TBd x) (gInput:g∉D.input) (on:g∈S.active x):D.isOr g=true:=by
  by_contra! hop
  have no:D.isOr g=false:=Bool.eq_false_iff.mpr hop
  have all:D.prs g⊆S.active x:=by
    have value:=S.aEq.mp on;rw[D.gtV _ _ gInput] at value;intro p hp
    exact S.aEq.mpr ((by simpa[no] using value :
      ∀ q∈D.prs g,D.value {x} q=true) p hp)
  have one:=S.tPC hx t on;rw[inter_eq_left.mpr all,D.pCd _ gInput] at one;omega
lemma tight_onSide {x g p:Fin N} (hx:x∈D.input) (t:S.TBd x) (op:D.isOr g=false) (read:p∈D.prs g) (active:p∈S.active x) : S.OnSide g x p:=by
  refine ⟨op,read,S.aEq.mp active,?_⟩;intro q hq diff;apply Bool.eq_false_iff.mpr;intro qon;have inputs:=pPC read hq diff.symm;have gInput:=q82 read
  have on:D.value {x} g=true:=D.gate_true gInput ⟨p,read,S.aEq.mp active⟩ (by
    intro _;rw[inputs];intro w hw;rcases mem_insert.mp hw with rfl|hw
    · exact S.aEq.mp active
    · have eq:w=q:=mem_singleton.mp hw
      subst w;exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.aEq.mpr on)))
end G4F.OC.Spr
namespace G4F.OC.Spr
open Finset
open scoped BigOperators
variable {N:Nat} {D:OC N} (S:D.Spr)
def q124 (D:OC N) (T:Finset (Fin N)) (w:Fin N):Nat :=
  D.outdeg w - 1 - (if w∈T then 1 else 0)
lemma q178 (A T:Finset (Fin N)) (hT:∀ w∈T,2≤D.outdeg w) : (∑ w∈A,(D.outdeg w - 1))=(A∩T).card+∑ w∈A,q124 D T w:=by
  have split (w:Fin N):(D.outdeg w - 1) =
      (if w∈T then 1 else 0)+q124 D T w:=by
    by_cases hit:w∈T
    · have pos:=hT w hit
      simp only[q124,hit,ite_true];omega
    · simp[q124,hit]
  simp_rw[split]
  rw[sum_add_distrib]
  simp
lemma bAE {x:Fin N} (hx:x∈D.input) : (q91 D.prs (S.active x)).card≤1+S.aEx x:=by
  have xIn:x∈S.active x:=S.aEq.mpr (by simp[D.inV _ _ hx]);exact q92 D.prs (S.active x) xIn (S.aPn hx)
lemma cBF (T X:Finset (Fin N)) {cap:Nat} (count:T.card+1=cap) (within:S.excess≤cap) (hT:∀ w∈T,2≤D.outdeg w) (nonempty:X.Nonempty) (input:X⊆D.input) (limited:∀ v∈X,(S.active v∩T).card≤1) (enough:∀ v∈X,3≤(q91 D.prs (S.active v)).card) : ∃ p,2≤D.outdeg p/\∀ v∈X,p∈S.active v/\S.TBd v:=by
  classical
  let fee:=q124 D T;have globalSplit:=q178 univ T hT;rw[univ_inter] at globalSplit
  have budget:∑ w:Fin N,fee w≤1:=by
    change (∑ w:Fin N,(D.outdeg w - 1))≤cap at within
    exact (by dsimp only[fee];omega)
  have data (v:Fin N) (hv:v∈X) :
      S.TBd v/\∃ w∈S.active v,0<fee w:=by
    have activeFee:∑ w∈S.active v,fee w≤1 :=
      (Finset.sum_le_sum_of_subset (f:=fee) (subset_univ _)).trans budget
    have activeSplit:S.aEx v=(S.active v∩T).card+∑ w∈S.active v,fee w :=
      q178 (S.active v) T hT
    have under:=S.bAE (input hv);have lower:=enough v hv;have cap:=limited v hv
    constructor
    · unfold TBd
      omega
    · by_contra! uncharged
      have none:∑ w∈S.active v,fee w=0:=Finset.sum_eq_zero fun w hw =>
        Nat.eq_zero_of_le_zero (uncharged w hw)
      omega
  obtain ⟨a,aIn⟩:=nonempty;obtain ⟨_,p,_,paid⟩:=data a aIn
  have big:2≤D.outdeg p:=by
    dsimp[fee,q124] at paid
    omega
  refine ⟨p,big,?_⟩;intro v hv;obtain ⟨tight,q,qIn,other⟩:=data v hv
  have same:p=q:=by
    by_contra neq
    have few:fee p+fee q≤∑ w:Fin N,fee w:=by
      simpa[Finset.sum_insert,neq] using
        Finset.sum_le_sum_of_subset (f:=fee) (subset_univ ({p,q}:Finset (Fin N)))
    omega
  exact ⟨same.symm ▸ qIn,tight⟩
end G4F.OC.Spr
namespace G4F.OC.Spr
open Finset
open scoped BigOperators
variable {N:Nat} {D:OC N} (S:D.Spr)
lemma tGB (X:Finset (Fin N)) (p:Fin N) (nonempty:X.Nonempty) (input:X⊆D.input) (branch:2≤D.outdeg p) (each:∀ x∈X,p∈S.active x/\S.TBd x) : ∃ g h,g≠h ∧ (∃ a,∀ x∈X,S.OnSide g x a) ∧ (∃ a,∀ x∈X,S.OnSide h x a):=by
  classical
  obtain ⟨seed,seedIn⟩:=nonempty;let A:Finset (Fin N):=univ.filter fun w=>∀ x∈X,w∈S.active x;let B:=q91 D.prs A;let f (w:Fin N):=(D.prs w∩A).card
  have parts {w:Fin N} (hw:w∈A) (x:Fin N) (hx:x∈X) :
      w∈S.active x:=(mem_filter.mp hw).2 x hx
  have pIn:p∈A:=mem_filter.mpr ⟨mem_univ _,fun x hx=>(each x hx).1⟩
  have f_le_one (g:Fin N):f g≤1:=by
    by_contra! big
    obtain ⟨a,ha⟩:=card_pos.mp (show 0<f g by omega)
    have q125:0<((D.prs g∩A).erase a).card:=by
      rw[card_erase_of_mem ha];exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩:=card_pos.mp q125;have hA:=mem_inter.mp ha;have hB:=mem_inter.mp (mem_of_mem_erase hb);have pair:=pPC hA.1 hB.1 (ne_of_mem_erase hb).symm;have gInput:=q82 hA.1
    have gOn:g∈S.active seed:=S.aEq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.aEq.mp (parts hA.2 seed seedIn)⟩ (by
        intro _;rw[pair];intro w hw;rcases mem_insert.mp hw with rfl|hw
        · exact S.aEq.mp (parts hA.2 seed seedIn)
        · have eq:w=b:=mem_singleton.mp hw
          subst w;exact S.aEq.mp (parts hB.2 seed seedIn)))
    have small:=S.tPC (input seedIn) (each seed seedIn).2 gOn
    have subsets:D.prs g∩A⊆D.prs g∩S.active seed:=by
      intro z hz;exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least:=A.min' ⟨p,pIn⟩;have leastIn:least∈A:=A.min'_mem _
  have zero:f least=0:=by
    apply card_eq_zero.mpr;apply eq_empty_of_forall_notMem;intro w hw;have fine:=mem_inter.mp hw;have le:least≤w:=A.min'_le _ fine.2;exact (not_lt_of_ge le) (D.erl fine.1)
  have dis:Disjoint (A.erase least) B:=by
    rw[Finset.disjoint_left];intro w wa wb;exact (q93 (D:=D) wb).1 (mem_of_mem_erase wa)
  have sub:=subset_univ (A.erase least∪B)
  have sumSub:(∑ w∈A.erase least∪B,f w)=∑ w:Fin N,f w:=by
    apply sum_subset sub;intro w _ hn
    by_cases wIn:w∈A
    · have eq:w=least:=by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa[eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem;intro v hv;have edge:=mem_inter.mp hv;apply hn
      exact mem_union_right _ (by
        simpa only [B,q91,mem_filter,mem_univ,true_and] using
          (show w∉A/\∃ y∈A,y∈D.prs w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper:=Finset.sum_le_sum (s:=A.erase least∪B) (f:=f) (g:=fun _=>1)
    (fun w _=>f_le_one w)
  rw[sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
  have expense:1≤∑ w∈A,(D.outdeg w - 1):=by
    have paid:=single_le_sum (s:=A) (f:=fun v=>D.outdeg v - 1) (fun _ _=>Nat.zero_le _) pIn;omega
  have total:=q56 A (fun w hw=>S.active_used (input seedIn) (parts hw seed seedIn));change (∑ g:Fin N,f g)=_ at total;have psG:0<A.card:=card_pos.mpr ⟨p,pIn⟩;have many:2≤B.card:=by omega
  obtain ⟨g,hg⟩:=card_pos.mp (show 0<B.card by omega)
  obtain ⟨h,hh⟩:=card_pos.mp (show 0<(B.erase g).card by rw[card_erase_of_mem hg];omega)
  have onSide (v:Fin N) (hv:v∈B) :
      ∃ a,∀ x∈X,S.OnSide v x a:=by
    obtain ⟨out,a,inside,read⟩:=q93 (D:=D) hv;have vInput:=q82 read
    have isAnd:D.isOr v=false:=by
      apply Bool.eq_false_iff.mpr;intro isOr;apply out;refine mem_filter.mpr ⟨mem_univ _,?_⟩;intro x hx;apply S.aEq.mpr;apply D.gate_true vInput ⟨a,read,S.aEq.mp (parts inside x hx)⟩;intro conflict;rw[isOr] at conflict
      contradiction
    exact ⟨a,fun x hx=>S.tight_onSide (input hx) (each x hx).2 isAnd read (parts inside x hx)⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩
end G4F.OC.Spr
namespace Target
open G4F
open G4N G4C
open OC Finset
def q29 (n:Nat) (caps:List Nat) (v replacement:Nat):List Nat :=
  (List.range n).map fun i=>if i=v then replacement else caps.getD i 0
lemma q83 {n i:Nat} (caps:List Nat) (v replacement:Nat) (inside:i<n) : (q29 n caps v replacement).getD i 0 = if i=v then replacement else caps.getD i 0:=by
  rw[List.getD_eq_getElem _ _ (by simpa[q29] using inside)];simp[q29]
noncomputable def q3 {N n:Nat} {D:OC N} {S:D.Spr} {K:Num S n} {g z:Graph} (fit:Ext K g z) (nbr:∀ a:Fin n,∃ b:Fin n,K.cA a b) (within:S.excess≤cCap) :=
  nRM S K.cW K.cWR K.cEI nbr
    g z K.uMsk cCap fit.on fit.off K.uMB within
lemma q1 {N n:Nat} {D:OC N} {S:D.Spr} {K:Num S n} {g z:Graph} (fit:Ext K g z) (nbr:∀ a:Fin n,∃ b:Fin n,K.cA a b) (within:S.excess≤cCap) : Fsb (q3 fit nbr within) (rCt n g z K.uMsk) :=
  rCF S K.cW K.cWR K.cEI nbr
    g z K.uMsk cCap fit.on fit.off K.uMB within
lemma q50 {N n:Nat} {D:OC N} {S:D.Spr} {K:Num S n} {g z:Graph} (fit:Ext K g z) (nbr:∀ a:Fin n,∃ b:Fin n,K.cA a b) (within:S.excess≤cCap) (v:Fin n) (trace:List Nat) (replay : let board:=cnl (rCt n g z K.uMsk)
      let caps:=rCp n cCap g z K.uMsk
      G4C.check (q29 n caps v.val 2) (board.length+1) board trace=some []) :
    3≤(q91 D.prs (S.active (K.cW v))).card:=by
  by_contra! small
  let caps:=rCp n cCap g z K.uMsk
  let model:Model (q29 n caps v.val 2):={
    side:=q4 S K.cW
    opposite:=q8 S K.cW
    capacity:=q6 S K.cW _ (by
      intro w gates counted;rw[q83 caps _ _ w.isLt]
      by_cases equal:w.val=v.val
      · have same:w=v:=Fin.ext equal
        subst w;rw[if_pos rfl]
        have sub:gates⊆q91 D.prs (S.active (K.cW v)):=by
          intro g hg;obtain ⟨a,on⟩:=counted g hg;exact S.oSB on
        exact (card_le_card sub).trans (by omega)
      · rw[if_neg equal]
        exact q161 S K.cW K.cWR
          K.cEI nbr g z K.uMsk
          cCap fit.on fit.off K.uMB within w gates counted)
  }
  have q140:Fsb model (rCt n g z K.uMsk):=by
    intro cut member;obtain ⟨bare,witness,paint⟩:=q1 fit nbr within cut member;exact ⟨bare,witness,⟨paint.left,paint.right,paint.fLf,paint.fRg⟩⟩
  exact mEx3 replay model (fCn q140)
lemma q186 {cap:List Nat} (i:Nat) : cap.getD i 0≤(cap++[1]).getD i 0:=by
  by_cases h:i<cap.length
  · rw[List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _
      (by simp;omega:i<(cap++[1]).length)]
    rw[List.getElem_append_left h]
  · rw[List.getD_eq_default _ _ (by omega:cap.length ≤ i)]
    exact Nat.zero_le _
lemma q185 {cap:List Nat} : (cap++[1]).getD cap.length 0=1:=by
  rw[List.getD_eq_getElem _ _ (by simp)];simp[List.getElem_append_right]
def q184 {cap:List Nat} (M:Model cap) (gate:Nat) (color:Bool) : Model (cap++[1]) where
  side:=fun g v b=>if v=cap.length then decide (g=gate/\b=color) else M.side g v b
  opposite:=by
    intro g v on
    by_cases h:v=cap.length
    · simp[h] at on ⊢
      simp[on.2.symm]
    · simpa[h] using M.opposite g v (by simpa[h] using on)
  capacity:=by
    intro v gates unique hit
    by_cases last:v=cap.length
    · rw[last,q185]
      have subset:gates.toFinset⊆{gate}:=by
        intro g hg;obtain ⟨b,on⟩:=hit g (List.mem_toFinset.mp hg);simp[last] at on;simpa using on.1
      simpa[List.toFinset_card_of_nodup unique] using card_le_card subset
    · exact (M.capacity v gates unique (by simpa[last] using hit)).trans (q186 v)
lemma q155 {n:Nat} {graph zeros:Graph} {u:Nat} {c:Cut} (h:c∈rCt n graph zeros u) (v:Nat) (out:n≤v) : c.posA.testBit v=false/\c.posB.testBit v=false ∧ c.negA.testBit v=false/\c.negB.testBit v=false:=by
  rcases q156 h with ⟨a,b,_,rfl⟩|⟨a,_,rfl⟩
  · have neA:v≠a.val:=by have:=a.isLt;omega
    have neB:v≠b.val:=by have:=b.isLt;omega
    have hA:(1<<<a.val).testBit v=false:=Bool.eq_false_iff.mpr (neA ∘ q121);have hB:(1<<<b.val).testBit v=false:=Bool.eq_false_iff.mpr (neB ∘ q121);exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
  · have neA:v≠a.val:=by have:=a.isLt;omega
    have masks (p:Nat->Bool):(q159 n p).testBit v=false :=
      Bool.eq_false_iff.mpr (fun yes=>(not_lt_of_ge out) (q160.mp yes).1)
    have hA:(1<<<a.val).testBit v=false:=Bool.eq_false_iff.mpr (neA ∘ q121);exact ⟨hA,masks _,masks _,Nat.zero_testBit v⟩
lemma q183 {n:Nat} {graph zeros:Graph} {u:Nat} {caps:List Nat} (M:Model caps) (size:caps.length=n) (gate:Nat) (color:Bool) (psG:Fsb M (rCt n graph zeros u)) : Fsb (q184 M gate color) (rCt n graph zeros u):=by
  intro c hc;obtain ⟨bare,witness,paint⟩:=psG c hc;have noTag:=q155 hc caps.length (by omega);refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
  · intro v h
    have ne:v≠caps.length:=fun eq=>Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h));simpa[q184,ne] using paint.left v h
  · intro v h
    have ne:v≠caps.length:=fun eq=>Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h));simpa[q184,ne] using paint.right v h
  · intro v h
    have ne:v≠caps.length:=fun eq=>Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h));simpa[q184,ne] using paint.fLf v h
  · intro v h
    have ne:v≠caps.length:=fun eq=>Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h));simpa[q184,ne] using paint.fRg v h
def q139 (n mask:Nat):Cut:=⟨mask|||(1<<<n),0,0,0,0,0⟩
def q116 (n mask:Nat):Cut:=⟨mask,0,1<<<n,0,0,0⟩
lemma q177 {n mask:Nat} {graph zeros:Graph} {u:Nat} {caps:List Nat} (M:Model caps) (size:caps.length=n) (scope:∀ v,mask.testBit v=true->v<n) (psG:Fsb M (rCt n graph zeros u)) {g h:Nat} (different:g≠h) {colorG colorH:Bool} (sharedG:∀ v,mask.testBit v=true->M.side g v colorG=true) (sharedH:∀ v,mask.testBit v=true->M.side h v colorH=true) : Fsb (q184 M g colorG) (q139 n mask :: q116 n mask :: rCt n graph zeros u):=by
  intro c hc;rcases List.mem_cons.mp hc with rfl|tail
  · refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v bit
      rw[q139,Nat.testBit_or,Bool.or_eq_true] at bit;rcases bit with original|tag
      · have ne:v≠caps.length:=by have:=scope v original;omega
        simpa[q184,ne] using sharedG v original
      · have equal:v=n:=q121 tag
        simp[q184,equal,size]
    · simp[q139]
    · simp[q139]
    · simp[q139]
  · rcases List.mem_cons.mp tail with rfl|rest
    · refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
      · intro v bit
        have ne:v≠caps.length:=by have:=scope v bit;omega
        simpa[q184,ne] using sharedH v bit
      · simp[q116]
      · intro v bit
        have equal:v=n:=q121 bit;simp[q184,equal,size,Ne.symm different]
      · simp[q116]
    · exact q183 M size g colorG psG c rest
structure DTr where
  vertex:Nat
  trace:List Nat
structure SC where
  dms:List DTr
  trace:List Nat
def SC.mask (c:SC):Nat:=q96 (c.dms.map DTr.vertex)
def SC.check (g z:Graph) (u:Nat) (c:SC):Bool :=
  let n:=g.length;let board:=rCt n g z u;let caps:=rCp n cCap g z u;let basic:=cnl board;let tagged:=cnl (q139 n c.mask :: q116 n c.mask :: board)
  decide (q152 n u+1=cCap) &&
    !c.dms.isEmpty &&
    c.dms.all (fun e=>decide (e.vertex<n ∧
      (∀ j∈List.range n,q158 n g z u e.vertex j=true->j=e.vertex)) &&
      G4C.check (q29 n caps e.vertex 2) (basic.length+1) basic e.trace == some []) &&
    G4C.check (caps++[1]) (tagged.length+1) tagged c.trace == some []
lemma SC.xcl {N n:Nat} {D:OC N} {S:D.Spr} (c:SC) {K:Num S n} {G Z:Graph} (fit:Ext K G Z) (nbr:∀ a:Fin n,∃ b:Fin n,K.cA a b) (within:S.excess≤cCap) (good:c.check G Z K.uMsk=true):False:=by
  classical
  have width:=fit.1;subst n
  cases c with
  | mk dms trace =>
    dsimp only[SC.check] at good
    simp only[Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good;obtain ⟨⟨⟨count,nonempty⟩,tests⟩,done⟩:=good;let B:Finset (Fin G.length):=univ.filter fun a=>!K.uMsk.testBit a.val=true;let terminal (a:Fin G.length):=D.eW (K.cW a);let T:=B.image terminal;let mask:=q96 (dms.map DTr.vertex);let indices:Finset (Fin G.length):=univ.filter fun a=>mask.testBit a.val=true;let X:Finset (Fin N):=indices.image K.cW
    have cardT:T.card+1=cCap:=by
      have eq:T.card=q152 G.length K.uMsk:=by
        have inj:Function.Injective terminal:=fun a b same=>K.cEI same;change (B.image terminal).card=_;rw[card_image_of_injective B inj];exact (q49 G.length (fun a=>!K.uMsk.testBit a)).symm
      omega
    have branch (q:Fin N) (hq:q∈T):2≤D.outdeg q:=by
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hq;have no:!K.uMsk.testBit a.val=true:=(mem_filter.mp ha).2
      by_contra! small
      have un:¬ S.Branch (K.cW a):=by
        unfold Spr.Branch;exact not_le.mpr small
      rw[(K.uMB a).mpr un] at no
      contradiction
    have single (x:Fin G.length)
        (only:∀ j∈List.range G.length,
          q158 G.length G Z K.uMsk x.val j=true->j=x.val) :
        (S.active (K.cW x)∩T).card≤1:=by
      have sub:S.active (K.cW x)∩T⊆{terminal x}:=by
        intro q hq;obtain ⟨active,hit⟩:=mem_inter.mp hq;obtain ⟨a,ha,rfl⟩:=mem_image.mp hit;have on:=S.aEq.mp active
        have eligible:q158 G.length G Z K.uMsk x.val a.val=true:=by
          unfold q158;apply Bool.and_eq_true_iff.mpr;refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩;intro j hj;let y:Fin G.length:=⟨j,List.mem_range.mp hj⟩
          by_cases edge:q157 G a.val y.val=true
          · apply Bool.or_eq_true_iff.mpr
            right
            cases off:q89 Z x.val y.val
            · rfl
            exfalso
            have hit:=S.sDm (K.cWR a) on _ (fit.on a y edge);rcases Bool.or_eq_true_iff.mp off with same|known
            · have eq:x=y:=Fin.ext (beq_iff_eq.mp same)
              exact S.not_loop (K.cWR y) (eq ▸ hit)
            · exact fit.off x y known hit
          · simp[show q157 G a.val j=false from Bool.eq_false_iff.mpr edge]
        have same:a=x:=Fin.ext (only a.val (List.mem_range.mpr a.isLt) eligible);simp[same]
      simpa using card_le_card sub
    have demandInfo (e:DTr) (he:e∈dms) :
        e.vertex<G.length ∧
        (∀ j∈List.range G.length,q158 G.length G Z K.uMsk e.vertex j=true->j=e.vertex) ∧
        let board:=cnl (rCt G.length G Z K.uMsk);let caps:=rCp G.length cCap G Z K.uMsk
        G4C.check (q29 G.length caps e.vertex 2) (board.length+1) board e.trace=some []:=by
      have he':=List.all_eq_true.mp tests e he;simp only[Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he';rcases he' with ⟨⟨inside,one⟩,replay⟩;exact ⟨inside,one,replay⟩
    have toDemand (v:Nat) (h:mask.testBit v=true) :
        ∃ e∈dms,e.vertex=v:=by
      change (q96 (dms.map DTr.vertex)).testBit v=true at h;rw[q98,decide_eq_true_eq] at h;exact List.mem_map.mp h
    have nonemptyX:X.Nonempty:=by
      cases dms with
      | nil=>simp at nonempty
      | cons head tail =>
        have h:head∈head :: tail:=List.mem_cons_self;let a:Fin G.length:=⟨head.vertex,(demandInfo head h).1⟩;refine ⟨K.cW a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩;change (q96 ((head :: tail).map DTr.vertex)).testBit head.vertex=true;rw[q98,decide_eq_true_eq];exact List.mem_map_of_mem h
    have hasDemand (a:Fin G.length) (ha:a∈indices) :
        ∃ e∈dms,e.vertex=a.val:=toDemand _ (mem_filter.mp ha).2
    have input:X⊆D.input:=by
      intro x hx;obtain ⟨a,_,rfl⟩:=mem_image.mp hx;exact K.cWR a
    have limited (x:Fin N) (hx:x∈X):(S.active x∩T).card≤1:=by
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;obtain ⟨e,he,equal⟩:=hasDemand a ha;exact single a (equal ▸ (demandInfo e he).2.1)
    have enough (x:Fin N) (hx:x∈X):3≤(q91 D.prs (S.active x)).card:=by
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;obtain ⟨e,he,equal⟩:=hasDemand a ha;exact q50 fit nbr within a e.trace (equal ▸ (demandInfo e he).2.2)
    obtain ⟨shared,big,each⟩:=S.cBF T X cardT within branch nonemptyX input limited enough
    obtain ⟨g,h,different,⟨a,onG⟩,⟨b,onH⟩⟩ :=
      S.tGB X shared nonemptyX input big each
    let M:=q3 fit nbr within
    let caps:=rCp G.length cCap G Z K.uMsk;have size:caps.length=G.length:=by simp[caps,rCp]
    have scope (v:Nat) (bit:mask.testBit v=true):v<G.length:=by
      obtain ⟨e,he,rfl⟩:=toDemand v bit;exact (demandInfo e he).1
    let colorG:=q199 D g a;let colorH:=q199 D h b
    have sharedG (v:Nat) (bit:mask.testBit v=true):M.side g.val v colorG=true:=by
      let q:Fin G.length:=⟨v,scope v bit⟩;have hit:K.cW q∈X:=mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩;exact (q7 S K.cW g q colorG).mpr ⟨a,onG _ hit,rfl⟩
    have sharedH (v:Nat) (bit:mask.testBit v=true):M.side h.val v colorH=true:=by
      let q:Fin G.length:=⟨v,scope v bit⟩;have hit:K.cW q∈X:=mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩;exact (q7 S K.cW h q colorH).mpr ⟨b,onH _ hit,rfl⟩
    have psG:=q177 M size scope (q1 fit nbr within)
      (fun eq=>different (Fin.ext eq)) sharedG sharedH
    exact mEx3 done _ (fCn psG)
end Target
namespace QB
open Finset
open G4F
open G4N
open OC
open Target
open QChk
def u6:List (Nat×Nat) :=
  (List.range 8).flatMap fun a=>((List.range 8).filter (fun b=>a<b)).map fun b=>(a,b)
def u8 (p:Nat) (a:Nat):Bool :=
  if p<8 then p == a
  else
    match u6[p - 8]? with
    | some (x,y)=>x == a||y == a
    | none=>false
lemma u9:∀ (a:Fin 8) (p:Fin 36), (QChk.rawP.getD a.val 0).testBit p.val=u8 p.val a.val:=by
  decide +kernel
lemma u7:∀ i:Fin 28, (match u6[i.val]? with
     | some (x,y)=>decide (x<8/\y<8/\x<y)
     | none=>false)=true:=by decide +kernel
lemma u1:∀ m∈Target.mts,∀ j:Fin m.length, locate (cls m) (m[j.val]).1=j.val:=by decide +kernel
lemma u2:∀ m∈Target.mts,(m.map Prod.fst).Nodup:=by decide +kernel
def qMt (m:Mtc) (g z:Graph) (Tq mz:Nat) (slot:List Nat) (drop:Option Nat):Bool :=
  let n:=g.length
  decide (slot.length=8/\slot.Nodup/\(∀ x∈slot,x<n)) &&
  (match drop with
   | none=>decide (m.length=4)
   | some dv =>
     decide (m.length=3/\dv<n/\dv∉slot) &&
       (List.range 3).all (fun k=>(List.range n).any (fun w=>arc g k w&&arc z dv w))) &&
  (List.range 8).all (fun p=>!(Tq&&&mz).testBit p) &&
  (List.range 28).all (fun idx =>
    if mz.testBit (8+idx) then
      match u6[idx]? with
      | some (a,b) =>
        let sa:=slot.getD a 0;let sb:=slot.getD b 0
        if Tq.testBit (8+idx) then arc g sa sb else arc z sa sb
      | none=>false
    else true)
lemma u0 {N:Nat} {D:OC N} (S:D.Spr) {x y:Fin N} (hx:x∈D.input) (hy:y∈D.input) (hne:x≠y) (heq:D.eW x=D.eW y) : ∃ g:Fin N,D.oS x g/\D.oP g (D.eW x):=by
  rcases D.eOF (D.eSp x) x .refl with hxEnd|⟨g,hg⟩
  · exfalso
    have hyx:D.oP y x:=hxEnd ▸ heq ▸ (D.eSp y).1;rcases hyx.cases_tail with rfl|⟨u,_,huy⟩
    · exact hne rfl
    · have hpar:=D.sPr huy
      simp[D.inP x hx] at hpar
  · exact ⟨g,hg,D.sTE (D.eSp x) g (Relation.ReflTransGen.single hg)⟩
lemma u4 {N:Nat} {D:OC N} {g x:Fin N} (hx:x∈D.prs g):∃ w:Fin N,w∈D.prs g/\w≠x:=by
  have hg:g∉D.input:=fun hi=>by simp[D.inP g hi] at hx
  have hcard:((D.prs g).erase x).card=1:=by
    rw[card_erase_of_mem hx,D.pCd g hg]
  obtain ⟨w,hw⟩:=card_pos.mp (by omega:0<((D.prs g).erase x).card);exact ⟨w,mem_of_mem_erase hw,ne_of_mem_erase hw⟩
lemma u3 {N:Nat} {D:OC N} {x v:Fin N} (h:D.oP x v):D.eW x=D.eW v :=
  D.pJE h .refl
lemma u10 {N:Nat} {D:OC N} {S:D.Spr} {x y:Fin N} (hx:x∈D.input) (hy:y∈D.input) (heq:D.eW x=D.eW y) {P:Finset (Fin N)} (hyP:y∈P) : D.value (Insert.insert x P) S.output=D.value P S.output:=by
  have hxy:D.value (Insert.insert x P) (D.eW x)=D.value P (D.eW x):=by
    have h1:D.value P (D.eW x)=true:=by
      rw[heq];exact D.vMn (Finset.singleton_subset_iff.mpr hyP) _ (S.oEn hy)
    have h2:D.value (Insert.insert x P) (D.eW x)=true :=
      D.vMn (Finset.subset_insert x P) _ h1
    rw[h1,h2]
  exact D.sOE (D.eSp x)
    (fun z _ hz=>by simp[hz]) hxy (S.nOP hx)
lemma u5 {N:Nat} {D:OC N} {S:D.Spr} (K:Target.Rlz S) {a b:K.Class} (P:Finset (Fin N)) (ha:K.nbd.cW a∈P) (hb:K.nbd.cW b∈P) (hsub:∀ w∈P,∃ v:Fin 12,K.wire v=w/\(K.cI v=a\/K.cI v=b)) : D.value P S.output=D.value {K.nbd.cW a,K.nbd.cW b} S.output:=by
  have hQsub:({K.nbd.cW a,K.nbd.cW b}:Finset (Fin N))⊆P:=by
    intro w hw;simp only[mem_insert,mem_singleton] at hw;rcases hw with rfl|rfl <;> assumption
  have hgen:∀ k,∀ Sset:Finset (Fin N),
      ({K.nbd.cW a,K.nbd.cW b}:Finset (Fin N))⊆Sset →
      (∀ w∈Sset,∃ v:Fin 12,K.wire v=w/\(K.cI v=a\/K.cI v=b)) →
      (Sset \ {K.nbd.cW a,K.nbd.cW b}).card=k →
      D.value Sset S.output=D.value {K.nbd.cW a,K.nbd.cW b} S.output:=by
    intro k;induction k with
    | zero =>
      intro Sset h1 _ hk
      have hEq:Sset={K.nbd.cW a,K.nbd.cW b}:=by
        apply Finset.Subset.antisymm _ h1;intro z hz;by_contra hno;have hmem:z∈Sset \ {K.nbd.cW a,K.nbd.cW b}:=mem_sdiff.mpr ⟨hz,hno⟩
        have:0<(Sset \ {K.nbd.cW a,K.nbd.cW b}).card:=card_pos.mpr ⟨z,hmem⟩
        omega
      rw[hEq]
    | succ k ihk =>
      intro Sset h1 h2 hk;obtain ⟨z,hz⟩:=card_pos.mp (by omega:0<(Sset \ {K.nbd.cW a,K.nbd.cW b}).card);have hzS:z∈Sset:=(mem_sdiff.mp hz).1;have hzN:z∉({K.nbd.cW a,K.nbd.cW b}:Finset (Fin N)):=(mem_sdiff.mp hz).2;let S':=Sset.erase z
      have h1':({K.nbd.cW a,K.nbd.cW b}:Finset (Fin N))⊆S':=by
        intro w hw;exact mem_erase.mpr ⟨fun he=>hzN (he ▸ hw),h1 hw⟩
      have h2':∀ w∈S',∃ v:Fin 12,K.wire v=w/\(K.cI v=a\/K.cI v=b) :=
        fun w hw=>h2 w (mem_of_mem_erase hw)
      have hk':(S' \ {K.nbd.cW a,K.nbd.cW b}).card=k:=by
        have hsd:S' \ {K.nbd.cW a,K.nbd.cW b} =
            (Sset \ {K.nbd.cW a,K.nbd.cW b}).erase z:=by
          ext w;simp[S',mem_sdiff,mem_erase];tauto
        rw[hsd,card_erase_of_mem hz];omega
      obtain ⟨v,rfl,hvc⟩:=h2 z hzS;have hins:Insert.insert (K.wire v) S'=Sset:=insert_erase hzS;rw[← hins]
      have hstep:D.value (Insert.insert (K.wire v) S') S.output=D.value S' S.output:=by
        rcases hvc with rfl|rfl
        · exact u10 (S:=S) (K.wIn v) (K.nbd.cWR _)
            (K.cRE v).symm (h1' (by simp))
        · exact u10 (S:=S) (K.wIn v) (K.nbd.cWR _)
            (K.cRE v).symm (h1' (by simp))
      exact hstep.trans (ihk S' h1' h2' hk')
  exact hgen _ P hQsub hsub rfl
lemma qEx {N:Nat} {D:OC N} {S:D.Spr} (K:Target.Rlz S) (wIj:Function.Injective K.wire) (cardIn:D.input.card=12) (bound:S.excess≤5) {g z:Graph} (fit:Target.Ext K.nbd g z) {Tq mz:Nat} (hmz:mz<2 ^ 36) (hImp:QChk.Imp Tq mz 13) (slot:List Nat) (drop:Option Nat) (hmatch:qMt K.mtc g z Tq mz slot drop=true):False:=by
  classical
  have hNp:0<N:=by
    have:0<D.input.card:=by omega
    obtain ⟨w,_⟩:=card_pos.mp this;exact Nat.pos_of_ne_zero (fun h0=>by rw[h0] at w;exact Fin.elim0 w)
  have hcnt:=S.exC hNp;rw[cardIn] at hcnt;have hG_le:N - 12≤16:=by omega
  have hlen:g.length=(cls K.mtc).length:=fit.1;unfold qMt at hmatch;simp only[Bool.and_eq_true,decide_eq_true_eq] at hmatch;obtain ⟨⟨⟨⟨hslotLen,hslotNodup,hslotLt⟩,hdropSpec⟩,hsingZero⟩,hpairSpec⟩:=hmatch
  let sFn (a:Fin 8):K.Class :=
    ⟨slot.getD a.val 0,by
      rw[← hlen,List.getD_eq_getElem _ _ (by omega)];exact hslotLt _ (List.getElem_mem _)⟩
  have hslotInj:Function.Injective sFn:=by
    intro a b hab;have hval:slot.getD a.val 0=slot.getD b.val 0:=congrArg Fin.val hab;rw[List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at hval;exact Fin.ext ((List.Nodup.getElem_inj_iff hslotNodup).mp hval)
  have hIS:∀ w∈D.input,∃ v:Fin 12,K.wire v=w:=by
    have himg:(univ:Finset (Fin 12)).image K.wire=D.input:=by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw;obtain ⟨v,_,rfl⟩:=mem_image.mp hw;exact K.wIn v
      · rw[card_image_of_injective _ wIj,card_fin,cardIn]
    intro w hw;rw[← himg] at hw;obtain ⟨v,_,rfl⟩:=mem_image.mp hw;exact ⟨v,rfl⟩
  let mL:=K.mtc.length
  have hPI (k:Fin mL) :
      ∃ (r c:Fin 6) (gk wk:Fin N),
        K.mtc[k.val]=(r.val,c.val) ∧
        D.oS (K.row r) gk/\D.oP gk (D.eW (K.row r)) ∧
        D.eW (K.row r)=D.eW (K.col c) ∧
        K.row r≠K.col c ∧
        wk∈D.prs gk/\wk≠K.row r:=by
    have hmem:K.mtc[k.val]∈K.mtc:=List.getElem_mem k.isLt;obtain ⟨_,hr,hc,_⟩:=K.mRd.1 _ hmem;let r:Fin 6:=⟨(K.mtc[k.val]).1,by simpa using hr⟩;let c:Fin 6:=⟨(K.mtc[k.val]).2,hc⟩;have hrc:K.mtc[k.val]=(r.val,c.val):=Prod.ext rfl rfl
    have heq:D.eW (K.row r)=D.eW (K.col c) :=
      (K.mMm r c).mp (hrc ▸ hmem)
    have hne:K.row r≠K.col c:=by
      intro h;have:=wIj h;have:=congrArg Fin.val this;change r.val=6+c.val at this;omega
    obtain ⟨gk,hstep,hpath⟩:=u0 S (K.wIn _) (K.wIn _) hne heq;obtain ⟨wk,hwkP,hwkNe⟩:=u4 (D.sPr hstep);exact ⟨r,c,gk,wk,hrc,hstep,hpath,heq,hne,hwkP,hwkNe⟩
  let rO (k:Fin mL):Fin 6:=Classical.choose (hPI k);let cO (k:Fin mL):Fin 6:=Classical.choose (Classical.choose_spec (hPI k));let gO (k:Fin mL):Fin N:=Classical.choose (Classical.choose_spec (Classical.choose_spec (hPI k)));let wO (k:Fin mL):Fin N:=Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPI k))))
  have hPS (k:Fin mL) :
      K.mtc[k.val]=((rO k).val,(cO k).val) ∧
      D.oS (K.row (rO k)) (gO k)/\D.oP (gO k) (D.eW (K.row (rO k))) ∧
      D.eW (K.row (rO k))=D.eW (K.col (cO k)) ∧
      K.row (rO k)≠K.col (cO k) ∧
      wO k∈D.prs (gO k)/\wO k≠K.row (rO k) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPI k))))
  have hgN (k:Fin mL):gO k∉D.input:=by
    intro hi;have hp:=D.sPr (hPS k).2.1;simp[D.inP _ hi] at hp
  have hNM:(K.mtc.map Prod.fst).Nodup:=u2 K.mtc K.mLs
  have hrInj:Function.Injective rO:=by
    intro k1 k2 hrEq;have h1lt:k1.val<(K.mtc.map Prod.fst).length:=by rw[List.length_map];exact k1.isLt
    have h2lt:k2.val<(K.mtc.map Prod.fst).length:=by rw[List.length_map];exact k2.isLt
    have hf:(K.mtc.map Prod.fst)[k1.val]'h1lt=(K.mtc.map Prod.fst)[k2.val]'h2lt:=by
      simp only[List.getElem_map,(hPS k1).1,(hPS k2).1,hrEq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNM).mp hf)
  have hgInj:Function.Injective gO:=by
    intro k1 k2 heq;have he1:=u3 (Relation.ReflTransGen.single (hPS k1).2.1);have he2:=u3 (Relation.ReflTransGen.single (hPS k2).2.1);exact hrInj (K.eRI (he1.trans (heq ▸ he2.symm)))
  let mG:Finset (Fin N):=(univ:Finset (Fin mL)).image gO
  have hmCard:mG.card=mL:=by
    rw[card_image_of_injective _ hgInj,card_fin]
  let lift (p:Fin 36):Finset (Fin N) :=
    (univ:Finset (Fin 12)).filter (fun v =>
      ∃ a:Fin 8,u8 p.val a.val=true/\K.cI v=sFn a) |>.image K.wire
  have hLI (p:Fin 36) (v:Fin 12) :
      K.wire v∈lift p↔∃ a:Fin 8,u8 p.val a.val=true/\K.cI v=sFn a:=by
    simp only[lift,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,he⟩;rw[← wIj he];exact hu
    · intro h;exact ⟨v,h,rfl⟩
  have hPL (p:Fin 36) (k:Fin mL) :
      K.row (rO k)∈lift p↔K.col (cO k)∈lift p:=by
    change K.wire (Fin.castAdd 6 (rO k))∈lift p↔K.wire (Fin.natAdd 6 (cO k))∈lift p;rw[hLI,hLI]
    have hci:K.cI (Fin.castAdd 6 (rO k))=K.cI (Fin.natAdd 6 (cO k)) :=
      Fin.ext ((K.eCE _ _).mp (hPS k).2.2.2.1)
    rw[hci]
  let val' (p:Fin 36):Fin N->Bool :=
    WellFounded.fix (measure (fun v:Fin N=>v.val)).wf fun w ih =>
      if w∈D.input then decide (w∈lift p)
      else if hg:∃ k:Fin mL,gO k=w then
        let k:=Classical.choose hg
        ih (wO k) (D.erl (by rw[← Classical.choose_spec hg];exact (hPS k).2.2.2.2.2.1))
      else if D.isOr w then
        decide (∃ q:Fin N,∃ hq:q∈D.prs w,ih q (D.erl hq)=true)
      else
        decide (∀ q:Fin N,∀ hq:q∈D.prs w,ih q (D.erl hq)=true)
  have hVI (p:Fin 36) (w:Fin N) (hw:w∈D.input) :
      val' p w=decide (w∈lift p):=by
    change WellFounded.fix _ _ w=_;rw[WellFounded.fix_eq];simp[hw]
  have hVG (p:Fin 36) (k:Fin mL) :
      val' p (gO k)=val' p (wO k):=by
    change WellFounded.fix _ _ (gO k)=_;rw[WellFounded.fix_eq];have hni:=hgN k;have hex:∃ j:Fin mL,gO j=gO k:=⟨k,rfl⟩;have hch:Classical.choose hex=k:=hgInj (Classical.choose_spec hex);simp only[hni,ite_false,dif_pos hex];rw[hch]
  have hVO (p:Fin 36) (w:Fin N) (hni:w∉D.input) (hnm:w∉mG) :
      val' p w=if D.isOr w then decide (∃ q∈D.prs w,val' p q=true)
                 else decide (∀ q∈D.prs w,val' p q=true):=by
    change WellFounded.fix _ _ w=_;rw[WellFounded.fix_eq]
    have hne:¬ ∃ k:Fin mL,gO k=w:=by
      rintro ⟨k,rfl⟩;exact hnm (mem_image.mpr ⟨k,mem_univ k,rfl⟩)
    simp only[hni,ite_false,dif_neg hne]
    cases D.isOr w <;> simp only[ite_true,Bool.false_eq_true,ite_false,decide_eq_decide]
    · exact forall_congr' fun q=>imp_congr_right fun _=>Iff.rfl
    · exact exists_congr fun q=>⟨fun ⟨hq,hv⟩=>⟨hq,hv⟩,fun ⟨hq,hv⟩=>⟨hq,hv⟩⟩
  have hVC (p:Fin 36) (k:Fin mL) (hy:K.col (cO k)∈lift p) :
      ∀ v:Fin N,D.oP (K.col (cO k)) v->val' p v=true:=by
    intro v hv
    induction hv with
    | refl=>rw[hVI p _ (K.wIn _)];exact decide_eq_true hy
    | @tail u v hcu huv ih =>
      have huP:u∈D.prs v:=D.sPr huv;have hvni:v∉D.input:=fun hi=>by simp[D.inP v hi] at huP
      by_cases hvm:v∈mG
      · obtain ⟨j,_,rfl⟩:=mem_image.mp hvm
        have he1:=u3 (Relation.ReflTransGen.single (hPS j).2.1);have he2:=u3 (hcu.tail huv);have hjk:j=k:=hrInj (K.eRI (he1.trans (he2.symm.trans (hPS k).2.2.2.1.symm)));subst hjk
        have huNe:u≠K.row (rO j):=by
          intro he;subst he;rcases hcu.cases_tail with hrc|⟨t,_,htu⟩
          · exact (hPS j).2.2.2.2.1 hrc
          · have hp:=D.sPr htu
            simp[D.inP _ (K.wIn _)] at hp
        have huEq:u=wO j:=by
          have hpair:=pPC (D.sPr (hPS j).2.1)
            (hPS j).2.2.2.2.2.1 (Ne.symm (hPS j).2.2.2.2.2.2)
          rw[hpair,mem_insert,mem_singleton] at huP;exact huP.resolve_left huNe
        rw[hVG p j,← huEq];exact ih
      · rw[hVO p v hvni hvm,if_pos huv.2,decide_eq_true_eq]
        exact ⟨u,huP,ih⟩
  have hVE (p:Fin 36):∀ w:Fin N,
      (∀ k:Fin mL,K.row (rO k)∈lift p->D.oP (K.row (rO k)) w->w=D.eW (K.row (rO k))) →
      val' p w=D.value (lift p) w:=by
    intro w
    induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
    | h w ih =>
      intro hok
      by_cases hwin:w∈D.input
      · rw[hVI p w hwin,D.inV _ w hwin]
      · by_cases hEnd:∃ k:Fin mL,K.row (rO k)∈lift p/\w=D.eW (K.row (rO k))
        · obtain ⟨k,hxk,rfl⟩:=hEnd
          have hyk:K.col (cO k)∈lift p:=(hPL p k).mp hxk
          have h1:val' p (D.eW (K.row (rO k)))=true:=by
            rw[(hPS k).2.2.2.1];exact hVC p k hyk _ (D.eSp _).1
          have h2:D.value (lift p) (D.eW (K.row (rO k)))=true :=
            D.vMn (Finset.singleton_subset_iff.mpr hxk) _ (S.oEn (K.wIn _))
          rw[h1,h2]
        · by_cases hwm:w∈mG
          · obtain ⟨k,_,rfl⟩:=mem_image.mp hwm
            have hxkNot:K.row (rO k)∉lift p:=by
              intro hxk;have hweq:=hok k hxk (Relation.ReflTransGen.single (hPS k).2.1);exact hEnd ⟨k,hxk,hweq⟩
            rw[hVG p k]
            have hwOk:∀ j:Fin mL,K.row (rO j)∈lift p->D.oP (K.row (rO j)) (wO k) →
                wO k=D.eW (K.row (rO j)):=by
              intro j hxj hpj;rcases D.eOF (D.eSp (K.row (rO j))) (wO k) hpj with heqw|⟨nxt,hst⟩
              · exact heqw
              · have hgn:gO k=nxt:=D.uUs hst.1 (hPS k).2.2.2.2.2.1
                have he1:=u3 (Relation.ReflTransGen.single (hPS k).2.1);have he2:=u3 (hpj.tail (hgn ▸ hst));have hjk:k=j:=hrInj (K.eRI (he1.trans he2.symm));exact False.elim (hxkNot (hjk ▸ hxj))
            rw[ih (wO k) (D.erl (hPS k).2.2.2.2.2.1) hwOk];rw[D.gtV _ (gO k) hwin,if_pos (hPS k).2.1.2]
            have hpair:=pPC (D.sPr (hPS k).2.1)
              (hPS k).2.2.2.2.2.1 (Ne.symm (hPS k).2.2.2.2.2.2)
            have hxF:D.value (lift p) (K.row (rO k))=false:=by
              rw[D.inV _ _ (K.wIn _)];exact decide_eq_false hxkNot
            simp[hpair,hxF]
          · rw[hVO p w hwin hwm,D.gtV _ w hwin]
            have hparEq:∀ q∈D.prs w,val' p q=D.value (lift p) q:=by
              intro q hq;apply ih q (D.erl hq);intro k hxk hpkq;rcases D.eOF (D.eSp (K.row (rO k))) q hpkq with rfl|⟨nxt,hst⟩
              · rfl
              · have hwn:w=nxt:=D.uUs hst.1 hq
                exact False.elim (hEnd ⟨k,hxk,hok k hxk (hpkq.tail (hwn ▸ hst))⟩)
            cases D.isOr w <;> simp only[ite_true,Bool.false_eq_true,ite_false,decide_eq_decide]
            · exact forall_congr' fun q=>imp_congr_right fun hq=>by rw[hparEq q hq]
            · exact exists_congr fun q=>and_congr_right fun hq=>by rw[hparEq q hq]
  have hVU (p:Fin 36):val' p S.output=D.value (lift p) S.output :=
    hVE p S.output (fun k _ hor=>False.elim (S.nOP (K.wIn _) hor))
  let vec' (w:Fin N):Nat :=
    (List.range 36).foldr (fun i acc=>if h:i<36 then (if val' ⟨i,h⟩ w then 1<<<i else 0)|||acc else acc) 0
  have hVB (w:Fin N) (i:Nat) :
      (vec' w).testBit i=if h:i<36 then val' ⟨i,h⟩ w else false:=by
    have hfold:∀ (L:List Nat),
        (L.foldr (fun j acc=>if h:j<36 then (if val' ⟨j,h⟩ w then 1<<<j else 0)|||acc else acc) 0).testBit i =
        if h:i<36 then decide (i∈L)&&val' ⟨i,h⟩ w else false:=by
      intro L;induction L with
      | nil=>simp
      | cons j L ihL =>
        simp only[List.foldr_cons]
        by_cases hj:j<36
        · simp only[dif_pos hj,Nat.testBit_or,ihL]
          by_cases hij:i=j
          · subst hij;simp only[dif_pos hj,List.mem_cons,true_or,decide_true,Bool.true_and]
            cases hval:val' ⟨i,hj⟩ w <;> simp[Nat.testBit_shiftLeft]
          · have hsh:(if val' ⟨j,hj⟩ w then 1<<<j else 0).testBit i=false:=by
              cases hval:val' ⟨j,hj⟩ w
              · simp
              · rw[if_pos rfl,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
                simp[Ne.symm hij]
            rw[hsh,Bool.false_or]
            by_cases hi:i<36
            · simp[hi,hij]
            · simp[hi]
        · simp only[dif_neg hj,ihL]
          by_cases hi:i<36
          · have hij:i≠j:=fun h=>hj (h ▸ hi)
            simp[hi,hij]
          · simp[hi]
    rw[hfold (List.range 36)]
    by_cases hi:i<36
    · simp[hi,List.mem_range.mpr hi]
    · simp[hi]
  have hOE:(vec' S.output)&&&mz=Tq&&&mz:=by
    apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,Nat.testBit_and,hVB]
    by_cases hi:i<36
    · simp only[dif_pos hi,hVU]
      by_cases hmzi:mz.testBit i=true
      · simp only[hmzi,Bool.and_true]
        by_cases hi8:i<8
        ·
          have hzero:=List.all_eq_true.mp hsingZero i (List.mem_range.mpr hi8);simp only[Bool.not_eq_true',Nat.testBit_and,hmzi,Bool.and_true] at hzero;rw[hzero];let c0:=sFn ⟨i,hi8⟩
          have hc0_in:K.nbd.cW c0∈lift ⟨i,hi⟩:=by
            change K.wire (K.cR c0)∈lift ⟨i,hi⟩;rw[hLI];exact ⟨⟨i,hi8⟩,by simp[u8,hi8],K.cIR c0⟩
          have hsub:∀ w∈lift ⟨i,hi⟩,∃ v:Fin 12,K.wire v=w/\(K.cI v=c0\/K.cI v=c0):=by
            intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp hw;obtain ⟨a,haPt,haEq⟩:=(mem_filter.mp hv).2
            have hai:a.val=i:=by
              simp only[u8,hi8,ite_true,beq_iff_eq] at haPt;exact haPt.symm
            have haFin:a=⟨i,hi8⟩:=Fin.ext hai;exact ⟨v,rfl,Or.inl (haEq.trans (congrArg sFn haFin))⟩
          rw[u5 K (lift ⟨i,hi⟩) hc0_in hc0_in hsub];simpa using S.sF _ (K.nbd.cWR c0)
        ·
          let idx:=i - 8;have hidx:idx<28:=by omega
          have hpSpec:=List.all_eq_true.mp hpairSpec idx (List.mem_range.mpr hidx);have hiEq:8+idx=i:=by omega
          rw[hiEq,hmzi] at hpSpec;simp only[ite_true] at hpSpec;have hlt:=u7 ⟨idx,hidx⟩
          cases hqp:u6[idx]? with
          | none=>simp[hqp] at hlt
          | some ab =>
            rcases ab with ⟨a,b⟩;rw[hqp] at hlt hpSpec;obtain ⟨ha8,hb8,hab⟩:=of_decide_eq_true hlt;let aF:Fin 8:=⟨a,ha8⟩;let bF:Fin 8:=⟨b,hb8⟩
            have hca:K.nbd.cW (sFn aF)∈lift ⟨i,hi⟩:=by
              change K.wire (K.cR (sFn aF))∈lift ⟨i,hi⟩;rw[hLI];refine ⟨aF,?_,K.cIR _⟩;unfold u8;rw[if_neg hi8];change (match u6[idx]? with|some (x,y)=>x == a||y == a|none=>false)=true;rw[hqp];simp
            have hcb:K.nbd.cW (sFn bF)∈lift ⟨i,hi⟩:=by
              change K.wire (K.cR (sFn bF))∈lift ⟨i,hi⟩;rw[hLI];refine ⟨bF,?_,K.cIR _⟩;unfold u8;rw[if_neg hi8];change (match u6[idx]? with|some (x,y)=>x == b||y == b|none=>false)=true;rw[hqp];simp
            have hsub:∀ w∈lift ⟨i,hi⟩,∃ v:Fin 12,K.wire v=w ∧
                (K.cI v=sFn aF\/K.cI v=sFn bF):=by
              intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp hw;obtain ⟨x,hxPt,hxEq⟩:=(mem_filter.mp hv).2;simp only[u8,hi8,ite_false,idx,hqp,Bool.or_eq_true,beq_iff_eq] at hxPt;rcases hxPt with hxa|hxb
              · exact ⟨v,rfl,Or.inl (hxEq.trans (congrArg sFn (Fin.ext hxa.symm)))⟩
              · exact ⟨v,rfl,Or.inr (hxEq.trans (congrArg sFn (Fin.ext hxb.symm)))⟩
            rw[u5 K (lift ⟨i,hi⟩) hca hcb hsub]
            cases hTq:Tq.testBit i
            · simp only[hTq,Bool.false_eq_true,ite_false] at hpSpec
              have hnot:=fit.off (sFn aF) (sFn bF) hpSpec;exact Bool.eq_false_iff.mpr hnot
            · simp only[hTq,ite_true] at hpSpec
              exact fit.on (sFn aF) (sFn bF) hpSpec
      · have hmzF:mz.testBit i=false:=Bool.eq_false_iff.mpr hmzi
        simp[hmzF]
    · have hmzF:mz.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hmz (Nat.pow_le_pow_right (by decide) (by omega)))
      simp[hmzF]
  have hFree:∃ fG:Finset (Fin N),
      fG.card=4/\mG⊆fG/\(∀ w∈fG,w∉D.input) ∧
      (∀ w∈fG,(vec' w&&&mz)=0\/∃ q∈D.prs w,(vec' w&&&mz)=(vec' q&&&mz)):=by
    cases hdrop:drop with
    | none =>
      simp only[hdrop,decide_eq_true_eq] at hdropSpec;refine ⟨mG,by rw[hmCard];exact hdropSpec,Finset.Subset.refl _,?_,?_⟩
      · intro w hw;obtain ⟨k,_,rfl⟩:=mem_image.mp hw;exact hgN k
      · intro w hw;obtain ⟨k,_,rfl⟩:=mem_image.mp hw
        right;refine ⟨wO k,(hPS k).2.2.2.2.2.1,?_⟩
        apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,Nat.testBit_and,hVB,hVB]
        by_cases hi:i<36 <;> simp[hi,hVG]
    | some dv =>
      simp only[hdrop,Bool.and_eq_true,decide_eq_true_eq] at hdropSpec;obtain ⟨⟨hm3,hdvLt,hdvNot⟩,hdvNonDomB⟩:=hdropSpec
      have hdvNonDom:∀ k<3,∃ w<g.length,arc g k w=true/\arc z dv w=true:=by
        intro k hk;have h1:=List.all_eq_true.mp hdvNonDomB k (List.mem_range.mpr hk);obtain ⟨w,hwMem,hwB⟩:=List.any_eq_true.mp h1;exact ⟨w,List.mem_range.mp hwMem,Bool.and_eq_true_iff.mp hwB⟩
      let dvC:K.Class:=⟨dv,hlen ▸ hdvLt⟩;let xd:=K.nbd.cW dvC;have hxdIn:xd∈D.input:=K.nbd.cWR dvC
      have hxdNeOut:xd≠S.output:=by
        intro ho;have h1:=S.sF xd hxdIn;rw[← ho,D.inV _ _ hxdIn] at h1;simp at h1
      obtain ⟨gd,hgdMem⟩:=card_pos.mp (S.eWU xd hxdNeOut);have hxdPar:xd∈D.prs gd:=(D.mUs).mp hgdMem;have hgdNotIn:gd∉D.input:=fun hi=>by simp[D.inP gd hi] at hxdPar
      have hgdNotM:gd∉mG:=by
        intro hm;obtain ⟨k,_,hkeq⟩:=mem_image.mp hm;have hxdP:xd∈D.prs (gO k):=hkeq ▸ hxdPar
        have hvalG:D.value {xd} (gO k)=true:=by
          rw[D.gtV _ (gO k) (hgN k),if_pos (hPS k).2.1.2,decide_eq_true_eq];exact ⟨xd,hxdP,by rw[D.inV _ _ hxdIn];simp⟩
        have hvalEnd:D.value {xd} (D.eW (K.row (rO k)))=true :=
          D.gOP (hPS k).2.2.1 hvalG
        have hloc:(K.cI (Fin.castAdd 6 (rO k))).val=k.val:=by
          have:=u1 K.mtc K.mLs k
          rw[(hPS k).1] at this;exact this
        have hk3:k.val<3:=hm3 ▸ k.isLt;obtain ⟨wVal,hwLt,hgw,hzw⟩:=hdvNonDom k.val hk3;let wC:K.Class:=⟨wVal,hlen ▸ hwLt⟩;let kC:K.Class:=⟨k.val,hlen ▸ (by omega)⟩
        have hAdjK:S.Adj (K.row (rO k)) (K.nbd.cW wC):=by
          have h1:=fit.on kC wC hgw;have h2:K.cI (Fin.castAdd 6 (rO k))=kC:=Fin.ext hloc;have h3:=S.sET (K.nbd.cWR kC) (K.wIn _) (h2 ▸ K.cRE _) (K.nbd.cW wC);exact h3.mp h1
        have hAdjD:S.Adj xd (K.nbd.cW wC) :=
          S.sDm (K.wIn _) hvalEnd _ hAdjK
        exact fit.off dvC wC hzw hAdjD
      have hxdZero:∀ p:Fin 36,val' p xd=false:=by
        intro p;rw[hVI p xd hxdIn,decide_eq_false_iff_not];change K.wire (K.cR dvC)∉lift p;rw[hLI]
        rintro ⟨a,_,haEq⟩
        rw[K.cIR] at haEq
        have hmemSlot:dv∈slot:=by
          have hv:dv=slot.getD a.val 0:=congrArg Fin.val haEq;rw[hv,List.getD_eq_getElem _ _ (by omega)];exact List.getElem_mem _
        exact hdvNot hmemSlot
      obtain ⟨wd,hwdP,hwdNe⟩:=u4 hxdPar
      have hcard4:(Insert.insert gd mG).card=4:=by
        rw[card_insert_of_notMem hgdNotM,hmCard];change K.mtc.length+1=4;omega
      refine ⟨Insert.insert gd mG,hcard4,Finset.subset_insert _ _,?_,?_⟩
      · intro w hw;rcases mem_insert.mp hw with rfl|hwm
        · exact hgdNotIn
        · obtain ⟨k,_,rfl⟩:=mem_image.mp hwm;exact hgN k
      · intro w hw;rcases mem_insert.mp hw with hwe|hwm
        · rw[hwe]
          cases hOp:D.isOr gd
          · left;apply Nat.eq_of_testBit_eq;intro i
            rw[Nat.testBit_and,hVB];by_cases hi:i<36
            · simp only[dif_pos hi,hVO _ gd hgdNotIn hgdNotM,hOp,Bool.false_eq_true,ite_false]
              have hF:(decide (∀ q∈D.prs gd,val' ⟨i,hi⟩ q=true))=false:=by
                rw[decide_eq_false_iff_not];intro hall
                have:=hall xd hxdPar;rw[hxdZero] at this;contradiction
              simp[hF]
            · simp[hi]
          · right;refine ⟨wd,hwdP,?_⟩
            apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,Nat.testBit_and,hVB,hVB]
            by_cases hi:i<36
            · simp only[dif_pos hi,hVO _ gd hgdNotIn hgdNotM,hOp,ite_true]
              have hpair:=pPC hxdPar hwdP (Ne.symm hwdNe);simp[hpair,hxdZero]
            · simp[hi]
        · obtain ⟨k,_,rfl⟩:=mem_image.mp hwm
          right;refine ⟨wO k,(hPS k).2.2.2.2.2.1,?_⟩
          apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,Nat.testBit_and,hVB,hVB]
          by_cases hi:i<36 <;> simp[hi,hVG]
  obtain ⟨fG,hFC,hmgSub,hFN,hFV⟩:=hFree;let baseU:Set Nat:=QChk.C mz (QChk.WZ mz);have hRL:QChk.rawP.length=8:=by decide
  have hIB (w:Fin N) (hw:w∈D.input):(vec' w&&&mz)∈baseU:=by
    obtain ⟨v,rfl⟩:=hIS w hw
    by_cases hslot:∃ a:Fin 8,K.cI v=sFn a
    · obtain ⟨a,ha⟩:=hslot
      left
      refine ⟨QChk.rawP.getD a.val 0,?_,?_⟩
      · rw[List.getD_eq_getElem _ _ (by have:=a.isLt;omega)]
        exact List.getElem_mem _
      · apply Nat.eq_of_testBit_eq;intro i
        rw[Nat.testBit_and,Nat.testBit_and,hVB]
        by_cases hi:i<36
        · simp only[dif_pos hi,hVI _ _ hw,u9 a ⟨i,hi⟩]
          congr 1;apply Bool.eq_iff_iff.mpr
          rw[decide_eq_true_eq,hLI]
          constructor
          · intro hpt;exact ⟨a,hpt,ha⟩
          · rintro ⟨a',hpt',ha'⟩;rw[hslotInj (ha'.symm.trans ha)] at hpt';exact hpt'
        · have hmzF:mz.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hmz (Nat.pow_le_pow_right (by decide) (by omega)))
          simp[hmzF]
    · right;left
      apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_and,hVB]
      by_cases hi:i<36
      · simp only[dif_pos hi,hVI _ _ hw,Nat.zero_testBit]
        have hF:(decide (K.wire v∈lift ⟨i,hi⟩))=false:=by
          rw[decide_eq_false_iff_not,hLI]
          rintro ⟨a,_,ha⟩;exact hslot ⟨a,ha⟩
        simp[hF]
      · simp[hi]
  let pSt (k:Nat):Set Nat :=
    baseU∪{x|∃ w:Fin N,w.val<k/\x=vec' w&&&mz}
  let cAb (k:Nat):Nat :=
    ((univ:Finset (Fin N)).filter (fun w=>k≤w.val/\w∉D.input/\w∉fG)).card
  have hW:∀ r:Nat,∀ k:Nat,k+r=N →
      QChk.x9 QChk.Z0 mz (Tq&&&mz) 0 (pSt N) →
      ∃ q≤cAb k,QChk.x9 QChk.Z0 mz (Tq&&&mz) q (pSt k):=by
    intro r;induction r with
    | zero =>
      intro k hk hN
      have:k=N:=by omega
      subst this;exact ⟨0,Nat.zero_le _,hN⟩
    | succ r ihr =>
      intro k hk hN;have hkLt:k<N:=by omega
      let wk:Fin N:=⟨k,hkLt⟩;obtain ⟨q,hqLe,hqX⟩:=ihr (k+1) (by omega) hN
      have hSub:pSt (k+1)⊆insert (vec' wk&&&mz) (pSt k):=by
        intro x hx;rcases hx with hb|⟨w,hwLt,rfl⟩
        · exact Or.inr (Or.inl hb)
        · by_cases hweq:w.val=k
          · left;exact congrArg (fun v=>vec' v&&&mz) (Fin.ext hweq)
          · right;right;exact ⟨w,by omega,rfl⟩
      have hqIns:QChk.x9 QChk.Z0 mz (Tq&&&mz) q (insert (vec' wk&&&mz) (pSt k)) :=
        hqX.mono le_rfl hSub
      have hBaseSub:∀ x,x∈QChk.C mz (pSt k)->x∈pSt k:=by
        intro x hx;rcases hx with hx|(rfl|rfl)
        · exact hx
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
      have hCeq:QChk.C mz (pSt k)=pSt k:=Set.Subset.antisymm hBaseSub (fun _ h=>Or.inl h)
      have hcostEq:cAb k=cAb (k+1)+if (wk∉D.input/\wk∉fG) then 1 else 0:=by
        unfold cAb
        by_cases hpa:wk∉D.input/\wk∉fG
        · have hset:(univ.filter fun w:Fin N=>k≤w.val/\w∉D.input/\w∉fG) =
              Insert.insert wk (univ.filter fun w:Fin N=>k+1≤w.val/\w∉D.input/\w∉fG):=by
            ext w;simp only[mem_filter,mem_univ,true_and,mem_insert]
            constructor
            · intro h;by_cases he:w.val=k
              · left;exact Fin.ext he
              · right;exact ⟨by omega,h.2⟩
            · rintro (rfl|h)
              · exact ⟨le_rfl,hpa⟩
              · exact ⟨by omega,h.2⟩
          rw[hset,card_insert_of_notMem (by intro h;simp[wk] at h),if_pos hpa]
        · have hset:(univ.filter fun w:Fin N=>k≤w.val/\w∉D.input/\w∉fG) =
              (univ.filter fun w:Fin N=>k+1≤w.val/\w∉D.input/\w∉fG):=by
            ext w;simp only[mem_filter,mem_univ,true_and]
            constructor
            · intro h;by_cases he:w.val=k
              · exact False.elim (hpa (by have:w=wk:=Fin.ext he;rw[← this];exact h.2))
              · exact ⟨by omega,h.2⟩
            · intro h;exact ⟨by omega,h.2⟩
          simp only[hset,if_neg hpa,Nat.add_zero]
      by_cases hwin:wk∈D.input
      · refine ⟨q,by omega,hqIns.mono le_rfl ?_⟩
        intro x hx;rcases Set.mem_insert_iff.mp hx with rfl|hx'
        · exact Or.inl (hIB wk hwin)
        · exact hx'
      · by_cases hwfr:wk∈fG
        · refine ⟨q,by omega,hqIns.mono le_rfl ?_⟩
          intro x hx;rcases Set.mem_insert_iff.mp hx with rfl|hx'
          · rcases hFV wk hwfr with h0|⟨p,hp,hpeq⟩
            · rw[h0];exact Or.inl (Or.inr (Or.inl rfl))
            · rw[hpeq];exact Or.inr ⟨p,D.erl hp,rfl⟩
          · exact hx'
        ·
          have hnm:wk∉mG:=fun hm=>hwfr (hmgSub hm);obtain ⟨a,ha⟩:=card_pos.mp (by rw[D.pCd wk hwin];decide:0<(D.prs wk).card);obtain ⟨b,hb,hba⟩:=u4 ha;have hpair:=pPC ha hb (Ne.symm hba);have haIn:(vec' a&&&mz)∈pSt k:=Or.inr ⟨a,D.erl ha,rfl⟩;have hbIn:(vec' b&&&mz)∈pSt k:=Or.inr ⟨b,D.erl hb,rfl⟩
          have hopEq:(vec' wk&&&mz)=QChk.op (D.isOr wk) (vec' a&&&mz) (vec' b&&&mz):=by
            apply Nat.eq_of_testBit_eq;intro i;rw[QChk.W1,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,hVB,hVB,hVB]
            by_cases hi:i<36
            · simp only[dif_pos hi,hVO ⟨i,hi⟩ wk hwin hnm,hpair]
              cases hOp:D.isOr wk <;> cases h1:val' ⟨i,hi⟩ a <;> cases h2:val' ⟨i,hi⟩ b <;> cases mz.testBit i <;> simp[hOp,h1,h2]
            · have hmzF:mz.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hmz (Nat.pow_le_pow_right (by decide) (by omega)))
              cases D.isOr wk <;> simp[hmzF]
          rw[hopEq] at hqIns;have hc1:cAb k=cAb (k+1)+1:=by rw[hcostEq,if_pos ⟨hwin,hwfr⟩]
          exact ⟨q+1,by omega,QChk.x9.bi haIn hbIn (QChk.U5 _ _ _) hqIns⟩
  have hDN:QChk.x9 QChk.Z0 mz (Tq&&&mz) 0 (pSt N) :=
    QChk.x9.done (Or.inr ⟨S.output,S.output.isLt,hOE.symm⟩)
  obtain ⟨q,hqLe,hqX⟩:=hW N 0 (Nat.zero_add N) hDN
  have hP0:pSt 0=baseU:=by
    ext x;simp[pSt]
  rw[hP0] at hqX
  have hC0:cAb 0≤12:=by
    unfold cAb
    have h12le:12≤N:=by
      have h1:=card_le_univ D.input;rw[cardIn,Fintype.card_fin] at h1;exact h1
    have hdisj:Disjoint D.input fG :=
      Finset.disjoint_left.mpr (fun w hw1 hw2=>hFN w hw2 hw1)
    have hsub:(univ.filter fun w:Fin N=>0≤w.val/\w∉D.input/\w∉fG) =
        univ \ (D.input∪fG):=by
      ext w;simp[mem_sdiff,mem_union]
    rw[hsub,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_union_of_disjoint hdisj,cardIn,hFC]
    omega
  exact hImp.2.2 q (by omega) hqX
end QB
namespace Target
open G4F G4N G4C
lemma v3:∀ r:Fin 6,∃ c:Fin 6, bEd r.val c.val=true:=by decide +kernel
lemma v2:∀ c:Fin 6,∃ r:Fin 6, bEd r.val c.val=true:=by decide +kernel
lemma Rlz.nbr {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S) (a:K.Class):∃ b:K.Class,K.nbd.cA a b:=by
  let v:=K.cR a;have eq:K.cI v=a:=K.cIR a
  by_cases isRow:v.val<6
  · let r:Fin 6:=⟨v.val,isRow⟩
    have vr:v=Fin.castAdd 6 r:=Fin.ext rfl;obtain ⟨c,edge⟩:=v3 r;refine ⟨K.cI (Fin.natAdd 6 c),?_⟩;rw[← eq,vr];exact (K.cAO _ _).mpr ((K.tAg r c).mpr edge)
  · let c:Fin 6:=⟨v.val-6,by have:=v.isLt;omega⟩
    have vc:v=Fin.natAdd 6 c:=by
      apply Fin.ext;simp[c];omega
    obtain ⟨r,edge⟩:=v2 c;refine ⟨K.cI (Fin.castAdd 6 r),?_⟩;rw[← eq,vc];exact (K.cAO _ _).mpr (S.aSy ((K.tAg r c).mpr edge))
structure v1 where
  cuts:List Cut
  trace:List Nat
def v1.check (g z:Graph) (u:Nat) (c:v1):Bool :=
  c.cuts.all (fun cut=>(cnl (rCt g.length g z u)).contains cut) &&
    (G4C.check (rCp g.length cCap g z u)
      (c.cuts.length+1) c.cuts c.trace == some [])
lemma v1.excludes {N n:Nat} {D:OC N} {S:D.Spr} {K:Num S n} {g z:Graph} (fit:Ext K g z) (nbr:∀ a:Fin n,∃ b:Fin n,K.cA a b) (bound:S.excess≤cCap) {core:v1} (checked:core.check g z K.uMsk=true):False:=by
  have width:=fit.1;subst n;let separate:=K.cEI;let pos:=fun a b h=>fit.on a b h;let neg:=fun a b h=>fit.off a b h;let label:=fun a=>K.uMB a
  let model:=nRM S K.cW K.cWR separate nbr g z
    K.uMsk cCap pos neg label bound
  have good:Fsb model (rCt g.length g z K.uMsk) :=
    rCF S K.cW K.cWR separate nbr g z
      K.uMsk cCap pos neg label bound
  have checks:=Bool.and_eq_true_iff.mp checked
  have subset (c:Cut) (hc:c∈core.cuts) :
      c∈cnl (rCt g.length g z K.uMsk) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 c hc)
  have base:=fCn good;have reduced:Fsb model core.cuts:=fun c hc=>base c (subset c hc);exact mEx3 (beq_iff_eq.mp checks.2) model reduced
inductive v0 where
  | blocked
  | cut (core:v1)
  | shared (core:SC)
  | quot (idx:Nat)
  | split (a b:Nat) (ngG psG:v0)
def v4 (m:Mtc) (g z:Graph):Nat->Bool
  | 0=>QB.qMt m g z 7020933376 33084669951 [0,1,2,3,4,5,6,7] (some 8)
  | 1=>QB.qMt m g z 7023029504 33084669951 [0,1,2,3,4,5,6,7] (some 8)
  | 2=>QB.qMt m g z 5945351424 8522825727 [0,1,2,3,4,6,7,8] (some 5)
  | _=>false
def v0.check (m:Mtc) (g z:Graph) (u:Nat):v0->Bool
  | .blocked=>!(sSp g z u&&pays g z u cCap)
  | .cut core=>core.check g z u
  | .shared core=>core.check g z u
  | .quot idx=>v4 m g z idx
  | .split a b no yes =>
    decide (a<g.length/\b<g.length) &&
      (no.check m g (aEd z a b) u&&yes.check m (aEd g a b) z u)
lemma v0.excludes {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S) (wIj:Function.Injective K.wire) (cardIn:D.input.card=12) (bound:S.excess≤cCap) (tree:v0) {g z:Graph} (fit:Ext K.nbd g z) (checked:tree.check K.mtc g z K.nbd.uMsk=true):False:=by
  induction tree generalizing g z with
  | blocked=>simp[v0.check,fit.spill,fit.payment bound] at checked
  | cut core=>exact v1.excludes fit K.nbr bound checked
  | shared core=>exact core.xcl fit K.nbr bound checked
  | quot idx =>
    change v4 K.mtc g z idx=true at checked
    cases idx with
    | zero=>exact QB.qEx K wIj cardIn bound fit (by decide) QI.imp_m0 [0,1,2,3,4,5,6,7] (some 8) checked
    | succ idx =>
      cases idx with
      | zero=>exact QB.qEx K wIj cardIn bound fit (by decide) QI.imp_m1 [0,1,2,3,4,5,6,7] (some 8) checked
      | succ idx =>
        cases idx with
        | zero=>exact QB.qEx K wIj cardIn bound fit (by decide) QI.imp_m2 [0,1,2,3,4,6,7,8] (some 5) checked
        | succ _=>simp[v4] at checked
  | split a b no yes noSound yesSound =>
    simp only[v0.check,Bool.and_eq_true,decide_eq_true_eq] at checked;rcases fit.split checked.1.1 checked.1.2 with left|right
    · exact noSound left checked.2.1
    · exact yesSound right checked.2.2
structure SRow where
  mtc:Mtc
  trees:List (Nat×v0)
def SRow.check (r:SRow):Bool :=
  let psG:=fG r.mtc true;let ngG:=fG r.mtc false;let conflict:=cMsk psG ngG
  decide ((grow psG conflict psG.length 0 cCap 0).filter
      (fun u=>pays psG ngG u cCap)=r.trees.map Prod.fst) &&
    r.trees.all (fun (u,tree)=>tree.check r.mtc psG ngG u)
lemma SRow.excludes {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S) (wIj:Function.Injective K.wire) (cardIn:D.input.card=12) (bound:S.excess≤cCap) {r:SRow} (same:r.mtc=K.mtc) (checked:r.check=true):False:=by
  unfold SRow.check at checked
  dsimp only at checked
  have both:=Bool.and_eq_true_iff.mp checked;have remaining:=of_decide_eq_true (show decide _=true from both.1);rw[same] at remaining;have hit:=K.fPs bound;unfold pFs at hit;rw[remaining] at hit;obtain ⟨pair,member,label⟩:=List.mem_map.mp hit;have fit:=K.eFc;have cert:=List.all_eq_true.mp both.2 pair member;change pair.2.check r.mtc (fG r.mtc true) (fG r.mtc false) pair.1=true at cert;rw[same,label] at cert;exact pair.2.excludes K wIj cardIn bound fit cert
def b0:List SRow:=[
 ⟨[(0,1),(1,5),(3,3)],[(301,(.split 3 4 (.split 6 7 .blocked (.shared ⟨[⟨1,[0,3,6,4,4,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,4,1,1,1,1,1,1,4,4,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,7,7,1,1,7,1,1,4,7,7,7,4,7,7,1,1,7,1,1,7,1,1,1,1,1,1,4,7,7,7,7,1,1,1,1,1,1]⟩,⟨4,[0,3,6,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,7,4,4,4,4,4,4,1,7,4,4,4,4,4,4,1,1,1,1,1,1,7,4,4,4,4,4,4,1,1,7,4,4,4,4,4,4,1,1,7,4,4,4,4,4,4,1,1,7,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩,⟨7,[0,3,6,4,4,1,1,1,7,7,7,1,7,7,7,4,1,1,1,7,7,7,1,7,7,7,1,1,1,7,7,7,1,7,7,7,4,1,1,1,7,7,7,1,7,7,7,4,1,1,1,7,7,7,1,7,7,7,4,4,1,1,7,7,7,1,7,7,7,4,1,1,7,7,7,1,7,7,7,1,1,7,7,7,1,1,7,7,7,4,4,1,1,7,7,7,1,1,7,7,7,1,1,1,7,7,7,1,7,7,7,1,1,1,1,1,1,7,7,7,1,1,7,7,7,1,1,7,7,7,1,1,7,7,7,4,4,7,7,7,7,7,4,7,7,7,4,7,7,7,7,7,7,7,4,7,7,7,7,7]⟩],[0,3,6,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩)) .blocked)),(293,(.split 6 7 .blocked .blocked))]⟩,
 ⟨[(0,1),(1,5),(3,4)],[(293,(.quot 0)),(297,(.quot 0))]⟩,
 ⟨[(0,4)],[(1772,(.shared ⟨[⟨0,[3,5,1,1,4,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,1,4,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,8,0,0,0,0,8,0,0,0,0,4,0,0,0,0,0,0,0,0,4,8,0,0,0,0,4,8,0,0,0,0,1,4,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,8,0,0,0,0,8,0,0,0,0,4,0,0,0,0,0,0,0,0,4,8,0,0,0,0,4,8,0,0,0,0]⟩,⟨1,[3,5,1,1,1,1,1,1,1,1,1,1]⟩,⟨4,[3,5,1,1,4,4,4,0,0,4,4,4,4,0,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,0,0,4,4,4,4,0,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,0,0,4,4,4,4,0,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩],[3,5,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩)),(1708,(.cut ⟨[⟨1,16,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨16,64,0,0,0,0⟩,⟨25,1024,0,765,0,0⟩],[0,4]⟩))]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
lemma bc0:b0.all SRow.check=true:=by decide +kernel
def b1:List SRow:=[
 ⟨[(0,4),(2,0)],[(874,(.shared ⟨[⟨0,[3,5,2,2,0,0,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0]⟩,⟨2,[3,5,2,2,2,2,2,2,2]⟩,⟨4,[3,5,2,2,0,0,0,4,4,4,0,4,4,4,2,0,0,0,4,4,4,0,4,4,4,2,0,0,0,4,4,4,0,4,4,4]⟩,⟨7,[3,5,2,2,0,0,0,7,7,7,0,7,7,7,2,0,0,0,7,7,7,0,7,7,7,2,0,0,0,7,7,7,0,7,7,7]⟩],[3,5,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩)),(872,(.cut ⟨[⟨2,16,0,0,0,0⟩,⟨2,128,0,0,0,0⟩,⟨4,128,0,0,0,0⟩,⟨8,640,998,0,0,0⟩,⟨20,256,0,636,0,0⟩,⟨25,512,0,379,0,0⟩,⟨36,64,0,943,0,0⟩],[2,3,4,7]⟩))]⟩,
 ⟨[(0,4),(1,5),(3,1)],[(293,(.quot 1)),(364,(.quot 1)),(300,(.quot 1)),(356,(.quot 1))]⟩,
 ⟨[(0,4),(1,5),(3,3)],[(236,(.quot 2)),(228,(.quot 2))]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
lemma bc1:b1.all SRow.check=true:=by decide +kernel
def rows:List SRow:=b0++b1
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
lemma mCrt:mts.all (fun m => (rows.map SRow.mtc).contains m || (pFs (fG m true) (fG m false) cCap).isEmpty)=true:=by decide +kernel
lemma rChk:rows.all SRow.check=true:=by simp only[rows,List.all_append,Bool.and_self,bc0,bc1]
lemma Rlz.excess_gt_cap {N:Nat} {D:OC N} {S:D.Spr} (K:Rlz S) (wIj:Function.Injective K.wire) (cardIn:D.input.card=12):cCap<S.excess:=by
  by_contra! bound
  have hor:=Bool.or_eq_true_iff.mp (List.all_eq_true.mp mCrt K.mtc K.mLs);rcases hor with hcont|hemp
  · obtain ⟨row,member,same⟩:=List.mem_map.mp (List.contains_iff_mem.mp hcont)
    exact row.excludes K wIj cardIn bound same (List.all_eq_true.mp rChk row member)
  · have h1:=K.fPs bound
    rw[List.isEmpty_iff.mp hemp] at h1;simp at h1
end Target
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open G4F OBr Finset
abbrev Table (i j:Fin 6):Bool:=Nat.testBit 3180414949 (6*i.val+j.val)
lemma rIf {C:Circuit} {mono:Monotone2 C} {binary:eBn 12 C} {w:Wire 12 C}:w∈(tOr 12 C mono binary).input↔w.val<12:=by
  change w∈univ.filter (fun x:Wire 12 C=>x.val<12)↔_
  simp
lemma lIn2 {C:Circuit} {mono:Monotone2 C} {binary:eBn 12 C} (v:Fin 12):iLf C v∈(tOr 12 C mono binary).input :=
  rIf.mpr v.isLt
lemma rIC {C:Circuit} {mono:Monotone2 C} {binary:eBn 12 C} : (tOr 12 C mono binary).input.card=12:=by
  have e:(tOr 12 C mono binary).input=(univ:Finset (Fin 12)).image (iLf C):=by
    ext w
    rw[rIf,mem_image];simp only[mem_univ,true_and];exact ⟨fun h=>⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩=>eq ▸ v.isLt⟩
  rw[e,card_image_of_injective]
  · simp
  · exact fun _ _ eq=>Fin.ext (congrArg (fun w:Wire 12 C=>w.val) eq)
def tWd:BitVec 36:=3180414949
def roots:List (BitVec 36) :=
  [63,4032,258048,16515072,1056964608,67645734912,
    1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def aSp (p:Fin 36) (i:Fin 12):Bool :=
  decide (i.val=p.val / 6\/i.val=6+p.val % 6)
def sample (r c:Fin 6):Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩
lemma rBt2:∀ (r c:Fin 6), G4S.rBt (sample r c).val tWd=Table r c:=by decide +kernel
lemma fAt:∀ (r c:Fin 6),List.ofFn (aSp (sample r c))=oneEach r c:=by
  decide +kernel
lemma rRd:∀ p:Fin 36, roots.map (G4S.rBt p.val)=List.ofFn (aSp p):=by decide +kernel
lemma sHt (p:Fin 36):∃ (r c:Fin 6),sample r c=p:=by
  let r:Fin 6:=⟨p.val / 6,by omega⟩;let c:Fin 6:=⟨p.val % 6,by omega⟩;refine ⟨r,c,Fin.ext ?_⟩;change 6*(p.val/6)+p.val % 6=p.val;omega
lemma eSm {C:Circuit} : G4S.rps aSp tWd C↔Represents Table C:=by
  constructor
  · intro good r c
    have value:=good (sample r c)
    rwa[fAt,rBt2] at value
  · intro good p
    obtain ⟨r,c,rfl⟩:=sHt p;rw[fAt,rBt2];exact good r c
lemma normal {C:Circuit} (h:Monotone2 C) (correct:Represents Table C) : ∃ D:Circuit,Monotone2 D/\Represents Table D/\D.size≤C.size ∧ eBn 12 D/\D.output+1=12+D.size ∧ ∀ E:Circuit,Monotone2 E->Represents Table E->D.size≤E.size:=by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    G4S.nSm aSp roots (by decide +kernel) rRd tWd
      (by decide +kernel) h (eSm.mpr correct)
  exact ⟨D,legal,eSm.mp answer,budget,binary,last,
    fun E hm hr=>best E hm (eSm.mpr hr)⟩
def rowMap (i:Fin 6):Fin 6:=([0,1,2,3,4,5]:List (Fin 6)).getD i.val 0
def colMap (i:Fin 6):Fin 6:=([0,1,2,3,4,5]:List (Fin 6)).getD i.val 0
def prj (v:Fin 12):Fin 12 :=
  if h:v.val<6 then Fin.castAdd 6 (rowMap ⟨v.val,h⟩)
  else Fin.natAdd 6 (colMap ⟨v.val - 6,by have:=v.isLt;omega⟩)
lemma pRw (r:Fin 6) : prj (Fin.castAdd 6 r)=Fin.castAdd 6 (rowMap r):=by
  simp[prj,r.isLt]
lemma pCl (c:Fin 6) : prj (Fin.natAdd 6 c)=Fin.natAdd 6 (colMap c):=by
  simp[prj]
lemma pAg:∀ (r:Fin 6) (c:Fin 6), Table (rowMap r) (colMap c)=bEd r.val c.val:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma lower {C:Circuit} (mono:Monotone2 C) (rep:Represents Table C):17≤C.size:=by
  obtain ⟨D,legal,answer,size,binary,last,minimal⟩:=normal mono rep
  have used:∀ w<12+D.size,w≠D.output →
      ∃ j<D.gates.length,w∈(gateAt D j).inputs:=by
    refine NDW.aUM legal binary last (P:=Represents Table) ?_ ?_ ?_
    · exact NDW.eIn legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp[oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S:=tSp legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K:Rlz S:={
    wire:=fun v=>iLf D (prj v)
    wIn:=fun v=>lIn2 (prj v)
    tAg:=by
      intro r c;simp only[pRw,pCl]
      change (tOr 12 D legal binary).value {rLf D (rowMap r),cLf D (colMap c)}
        ⟨D.output,by omega⟩=true↔bEd r.val c.val=true
      rw[oOP legal binary,answer (rowMap r) (colMap c),pAg]
  }
  have hwinj:Function.Injective K.wire:=by
    intro a b h;have hv:(prj a).val=(prj b).val:=by simpa[K,iLf] using congrArg Fin.val h
    have hp:∀ x y:Fin 12,(prj x).val=(prj y).val->x=y:=by decide +kernel
    exact hp a b hv
  have bound:=K.excess_gt_cap hwinj rIC;have count:=S.exC (by omega:0<12+D.size);rw[rIC] at count;unfold cCap at bound;omega
def witness:Circuit:=⟨[⟨.or,[8,10]⟩,
  ⟨.or,[1,4]⟩,
  ⟨.or,[2,13]⟩,
  ⟨.or,[0,7]⟩,
  ⟨.or,[1,8]⟩,
  ⟨.or,[11,16]⟩,
  ⟨.and,[3,17]⟩,
  ⟨.and,[12,14]⟩,
  ⟨.or,[4,15]⟩,
  ⟨.or,[6,9]⟩,
  ⟨.and,[13,21]⟩,
  ⟨.or,[19,22]⟩,
  ⟨.or,[5,17]⟩,
  ⟨.or,[6,24]⟩,
  ⟨.or,[18,23]⟩,
  ⟨.and,[20,25]⟩,
  ⟨.or,[26,27]⟩],28⟩
set_option maxRecDepth 10000 in
lemma upper:∃ C:Circuit,Monotone2 C/\ReadsBack 12 C/\C.size≤17 ∧ Represents Table C:=by
  refine ⟨witness,?_,by decide +kernel,by decide,by decide +kernel⟩;simp[Monotone2,witness]
end Target
end PEqualNP.Outside.V_meta_124158__k17
theorem PEqualNP.Outside.V_meta_124158__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3180414949 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3180414949 (6 * i.val + j.val)) C →
  17 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124158__k17.Target.upper, fun _ mono _ rep => PEqualNP.Outside.V_meta_124158__k17.Target.lower mono rep⟩