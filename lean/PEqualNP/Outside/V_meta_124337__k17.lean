import PEqualNP.Defs
import Mathlib.Data.Nat.Bitwise
open Or (inl inr)
namespace PEqualNP.Outside.V_meta_124337__k17_aux
open Bool (and_eq_true or_eq_true and_eq_false_iff or_eq_false_iff eq_false_iff false_eq_true not_eq_true' not_eq_false cond_eq_ite not_eq_true)
open Nat (land lor ble testBit_and eq_of_beq_eq_true xor testBit_or eq_of_testBit_eq zero_testBit beq_refl ble_eq_true_of_le le_of_ble_eq_true add testBit_xor mul le_succ and_le_right mod_lt blt)
open Finset (mem_insert min'_le min'_mem card_insert_of_notMem mem_coe insert_eq_of_mem mem_erase mem_insert_of_mem coe_insert insert_comm filter_insert card_insert_le insert_erase image_insert mem_of_mem_erase le_min' mem_image_of_mem)
open List (mem_cons map_cons getD_eq_getElem nodup_cons length_map mem_map_of_mem mem_append_left mem_append_right mem_toFinset mem_map mem_cons_of_mem mem_append map_nil map_map pairwise_cons mem_flatMap getElem_mem filter_cons mem_filter getD_eq_default foldr_cons)
abbrev selectBool := @Bool.rec (fun _=>Bool)
abbrev selectNat := @Bool.rec (fun _=>ℕ)

def NR:ℕ:=6
def NC:ℕ:=6
def a8:ℕ:=36
def FULL:ℕ:=0xfffffffff
def T:ℕ:=9748474597
def rawInputs:List (ℕ×ℕ) :=
 [(1,0x3f),(2,0xfc0),(3,0x3f000),(4,0xfc0000),(5,0x3f000000),(6,0xfc0000000),
  (7,0x41041041),(8,0x82082082),(9,0x104104104),(10,0x208208208),(11,0x410410410),(12,0x820820820)]
class Bank where
  words : List Nat
  len : words.length ≤ 12
  small : ∀ w ∈ words, w < 2^36
def regularBank : Bank := ⟨rawInputs.map Prod.snd,by decide,by decide⟩
section BankParam
variable [bank : Bank]
def rawP : List Nat := bank.words
def rankP : List Nat := rawP
def MAXR:ℕ:=12
def FF:ℕ:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
section CoreTheory
variable {R:ℕ->ℕ}
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma o0 (d:Bool) (a b:ℕ):op d a b=op d b a:=by
 cases d <;> simp [op,Nat.and_comm,Nat.or_comm]
lemma F7 (d:Bool) (a b i:ℕ):(op d a b).testBit i=bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i:=by
 cases d <;> simp [op]
lemma Z5 (d:Bool) (a:ℕ):op d a a=a:=by
 cases d <;> simp [op]
def Al (R:ℕ->ℕ) (_:Bool) (a b:ℕ):Prop:=R a=0\/R b=0
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:=Or.symm h
def Z0:ℕ->ℕ:=fun _=>0
lemma E5 (d:Bool) (a b:ℕ):Al Z0 d a b:=inl rfl
def gkey (ra rb:ℕ) (d:Bool):ℕ :=
 bif ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
 else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma n8 (ra rb:ℕ) (d:Bool):gkey ra rb d=gkey rb ra d:=by
 unfold gkey
 cases h1:ble ra rb <;> cases h2:ble rb ra
 · have:rb < ra:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h1;simp at h1
   have:ra < rb:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h2;simp at h2
   omega
 · simp
 · simp
 · have:ra=rb:=le_antisymm (le_of_ble_eq_true h1) (le_of_ble_eq_true h2)
   subst this;simp
lemma M5 {ra rb ra' rb':ℕ} {d d':Bool} (ha:ra ≤ 15) (hb:rb ≤ 15) (ha':ra' ≤ 15) (hb':rb' ≤ 15) (he:gkey ra rb d=gkey ra' rb' d'):d=d'/\((ra=ra'/\rb=rb')\/(ra=rb'/\rb=ra')):=by
 unfold gkey at he
 cases d <;> cases d' <;> cases h1:ble ra rb <;> cases h2:ble ra' rb' <;>
  simp only [h1,h2,Bool.cond_true,Bool.cond_false] at he
 all_goals first
  | (have q1:=le_of_ble_eq_true h1;have q2:=le_of_ble_eq_true h2;refine ⟨rfl,inl ⟨by omega,by omega⟩⟩)
  | (have q1:rb < ra:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h1;simp at h1
     have q2:=le_of_ble_eq_true h2;refine ⟨rfl,inr ⟨by omega,by omega⟩⟩)
  | (have q1:=le_of_ble_eq_true h1
     have q2:rb' < ra':=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h2;simp at h2
     refine ⟨rfl,inr ⟨by omega,by omega⟩⟩)
  | (have q1:rb < ra:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h1;simp at h1
     have q2:rb' < ra':=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h2;simp at h2
     refine ⟨rfl,inl ⟨by omega,by omega⟩⟩)
  | omega
inductive Sol (R:ℕ->ℕ) (m tg:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:tg∈S->Sol R m tg q S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
  Sol R m tg q (insert (op d a b) S)->Sol R m tg (q + 1) S
lemma Sol.mono {m tg q:ℕ} {S:Set ℕ} (h:Sol R m tg q S):∀ {q':ℕ} {S':Set ℕ},q ≤ q'->S ⊆ S'->Sol R m tg q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | bi h1 h2 ha _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃ r,q'=r + 1:=⟨q' - 1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R:ℕ->ℕ) (m tg:ℕ):ℕ->Finset ℕ->Prop
 | stop:Live R m tg 0 {tg}
 | bi {k:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b ->
  Live R m tg k (insert (op d a b) U)->Live R m tg (k + 1) (insert a (insert b U))
inductive LiveL (R:ℕ->ℕ) (lb m tg:ℕ):ℕ->Finset ℕ->Prop
 | stop:LiveL R lb m tg 0 {tg}
 | bi {k:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b ->
  (R a=0\/R b=0\/lb ≤ gkey (R a) (R b) d) ->
  LiveL R lb m tg k (insert (op d a b) U)->LiveL R lb m tg (k + 1) (insert a (insert b U))
lemma LiveL.rel {R:ℕ->ℕ} {lb lb' m tg k:ℕ} {S:Finset ℕ} (h:LiveL R lb m tg k S) (hle:lb' ≤ lb):LiveL R lb' m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hal.imp id (Or.imp id fun hh=>le_trans hle hh)) ih
lemma LiveL.toZ0 {R:ℕ->ℕ} {lb m tg k:ℕ} {S:Finset ℕ} (h:LiveL R lb m tg k S):Live Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ _ ih=>exact .bi hab (E5 _ _ _) ih
lemma LiveL.ofR {R:ℕ->ℕ} {lb m tg k:ℕ} {S:Finset ℕ} (h:Live R m tg k S):LiveL R lb m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hal.imp id inl) ih
lemma Live.toZ0 {R:ℕ->ℕ} {m tg k:ℕ} {S:Finset ℕ} (h:Live R m tg k S):Live Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ _ ih=>exact .bi hab (E5 _ _ _) ih
lemma Live.sol {m tg k:ℕ} {S:Finset ℕ} (h:Live R m tg k S):Sol Z0 m tg k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @bi k d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (E5 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m tg q:ℕ} {S:Set ℕ} (h:Sol R m tg q S):∃ k ≤ q,∃ S0:Finset ℕ,(S0:Set ℕ) ⊆ S/\Live R m tg k S0:=by
 induction h with
 | @done q S h=>exact ⟨0,by omega,{tg},by simpa using h,.stop⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain ⟨k,hk,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases hab:a=b
    · subst hab;rw [Z5] at hs
      exact ⟨k,by omega,S1,fun x hx=>(hs hx).elim (fun e=>e▸ha) id,hl⟩
    refine ⟨k + 1,by omega,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | ⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact (hs h1).resolve_left h2
  · exact ⟨k,by omega,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e▸hx)),hl⟩
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma z6 {m:ℕ} {S S':Set ℕ} (h:S ⊆ S'):C m S ⊆ C m S':=Set.union_subset_union_left _ h
lemma k8 (m:ℕ) (S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Bi (R:ℕ->ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b/\∃ U,S=insert a (insert b U)/\S'=insert (op d a b) U/\Al R d a b
lemma Bi.live {m tg a b k:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m tg k S') :
 Live R m tg (k + 1) S:=by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':=by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,insert_comm _ _ _,by rw [o0],hal.symm⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):a∈S/\b∈S/\S' ⊆ insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R:ℕ->ℕ) (m tg k:ℕ) (S:Finset ℕ):Prop :=
 Live R m tg k S/\∀ q < k,¬ Sol Z0 m tg q (C m S)
lemma Bi.sol {m tg a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 m tg q (C m S')):Sol Z0 m tg (q + 1) (C m S):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (k8 _ _ (by simpa using ha)) (k8 _ _ (by simpa using hb)) (E5 _ _ _) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx | hx
 · have:=hsub hx;simp at this
   rcases this with rfl | h'
   · exact inl rfl
   · exact inr (inl h')
 · exact inr (inr hx)
lemma Bi.min {m tg a b k:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
 (hl:Live R m tg k S') (hm:∀ q < k + 1,¬ Sol Z0 m tg q (C m S)):Min R m tg k S' :=
 ⟨hl,fun q hq hs=>hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.fresh {m tg a b k:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m tg k S') (hm:∀ q < k + 1,¬ Sol Z0 m tg q (C m S)):op d a b∉C m S:=by
 intro hg
 apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl | h'
 · exact hg
 · exact inl h'
lemma Min.size {m tg:ℕ}:∀ {k:ℕ} {S:Finset ℕ},Min R m tg k S->S.card ≤ k + 1:=by
 intro k S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @bi k d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (k8 _ _ (by simp [h]))
  have h1:=card_insert_le a (insert b U)
  have h2:=card_insert_le b U
  rw [card_insert_of_notMem hf] at ih;omega
inductive Canon (m tg:ℕ) (R:ℕ->ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop {ls k:ℕ} {S:Finset ℕ}:S.card ≤ 1->Live Z0 m tg k S->Canon m tg R ls k S
 | bi {ls k:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
  Bi R d a b S S1->(ls=0\/a=ls\/b=ls\/ls < op d a b) ->
  Canon m tg R (op d a b) k S1->Canon m tg R ls (k + 1) S
lemma Canon.live {m tg:ℕ} {R:ℕ->ℕ} {ls k:ℕ} {S:Finset ℕ} (hc:Canon m tg R ls k S):Live Z0 m tg k S:=by
 induction hc with
 | stop _ hl=>exact hl
 | bi hb _ _ ih =>
  obtain ⟨hab,U,rfl,rfl,_⟩:=hb
  exact .bi hab (E5 _ _ _) ih
lemma T5 {R:ℕ->ℕ} {m tg k:ℕ} {d1 d2:Bool} {a b c e:ℕ} {S S1 S2:Finset ℕ} (hb1:Bi R d1 a b S S1) (hb2:Bi R d2 c e S1 S2) (hl:Live R m tg k S2) (hm:∀ q < k + 2,¬ Sol Z0 m tg q (C m S)) (hc:c≠op d1 a b) (he:e≠op d1 a b):∃ S1',Bi R d2 c e S S1'/\Bi R d1 a b S1' S2:=by
 obtain ⟨hab,U1,rfl,rfl,hal1⟩:=hb1
 obtain ⟨hce,U2,e1,rfl,hal2⟩:=hb2
 have hfr1:op d1 a b∉insert a (insert b U1):=fun h =>
  (Bi.fresh (⟨hab,U1,rfl,rfl,hal1⟩:Bi R d1 a b _ _) (Bi.live ⟨hce,U2,e1,rfl,hal2⟩ hl) hm) (k8 _ _ (by simpa using h))
 have ho1U1:op d1 a b∉U1:=fun h=>hfr1 (by simp [h])
 have ho1S1:op d1 a b∈insert c (insert e U2):=by rw [← e1];simp
 have ho1U2:op d1 a b∈U2:=by
  simp only [mem_insert] at ho1S1
  rcases ho1S1 with h | h | h
  · exact absurd h.symm hc
  · exact absurd h.symm he
  · exact h
 set U:=U2.erase (op d1 a b) with hU
 have hU2:U2=insert (op d1 a b) U:=(insert_erase ho1U2).symm
 have ho1U:op d1 a b∉U:=Finset.notMem_erase _ _
 have hU1_eq:U1=insert c (insert e U):=by
  have h1:(insert (op d1 a b) U1).erase (op d1 a b)=(insert c (insert e U2)).erase (op d1 a b):=congrArg (·.erase (op d1 a b)) e1
  rw [Finset.erase_insert ho1U1,hU2] at h1
  rw [h1];ext x;simp only [mem_erase,mem_insert]
  constructor
  · rintro ⟨hne,rfl | rfl | rfl | hx⟩
    · exact inl rfl
    · exact inr (inl rfl)
    · exact absurd rfl hne
    · exact inr (inr hx)
  · rintro (rfl | rfl | hx)
    · exact ⟨hc,inl rfl⟩
    · exact ⟨he,inr (inl rfl)⟩
    · exact ⟨fun h=>ho1U (h▸hx),inr (inr (inr hx))⟩
 refine ⟨insert (op d2 c e) (insert a (insert b U)),⟨hce,insert a (insert b U),?_,rfl,hal2⟩,
  ⟨hab,insert (op d2 c e) U,?_,?_,hal1⟩⟩
 · rw [hU1_eq];ext x;simp only [mem_insert];tauto
 · ext x;simp only [mem_insert];tauto
 · rw [hU2];ext x;simp only [mem_insert];tauto
def X9 (R:ℕ->ℕ) (m tg ls k:ℕ) (S:Finset ℕ):Prop :=
 ∀ k0 d a b S1,k=k0 + 1->Bi R d a b S S1->Live R m tg k0 S1->(ls=0\/a=ls\/b=ls\/ls < op d a b)
lemma zb0 (R:ℕ->ℕ) (m tg k:ℕ) (S:Finset ℕ):X9 R m tg 0 k S :=
 fun _ _ _ _ _ _ _ _=>inl rfl
lemma J6 {m tg:ℕ}:∀ (k:ℕ) (R:ℕ->ℕ) (ls:ℕ) (S:Finset ℕ),Min R m tg k S->X9 R m tg ls k S->Canon m tg R ls k S:=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro R ls S hm hok
  by_cases hcard:2 ≤ S.card
  · classical
    have hEx:∃ o,∃ k0 d a b S1,k=k0 + 1/\Bi R d a b S S1/\Live R m tg k0 S1/\op d a b=o:=by
     cases hhl:hm.1 with
     | stop=>simp at hcard
     | @bi k0 d a b U hab hal hl1 =>
      exact ⟨op d a b,k0,d,a,b,insert (op d a b) U,rfl,⟨hab,U,rfl,rfl,hal⟩,hl1,rfl⟩
    obtain ⟨k0,d,a,b,S1,rfl,hb,hl1,ho0⟩:=Nat.find_spec hEx
    have hpor:=hok k0 d a b S1 rfl hb hl1
    have hok1:X9 R m tg (op d a b) k0 S1:=by
     intro k1 d2 c e S2 hk0 hb2 hl2
     by_cases hc:c=op d a b
     · exact inr (inl hc)
     · by_cases he:e=op d a b
       · exact inr (inr (inl he))
       · subst hk0
         obtain ⟨S1',hb2',hb1'⟩:=T5 hb hb2 hl2 hm.2 hc he
         have hle:op d a b ≤ op d2 c e:=by
          rw [ho0]
          exact Nat.find_min' hEx ⟨k1 + 1,d2,c,e,S1',rfl,hb2',hb1'.live hl2,rfl⟩
         have hne:op d2 c e≠op d a b:=by
          intro heq
          have hmem:op d a b∈S1:=by obtain ⟨_,U,_,rfl,_⟩:=hb;simp
          exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (heq▸k8 _ _ hmem)
         exact inr (inr (inr (by omega)))
    exact .bi hb hpor (ih k0 (by omega) R (op d a b) S1 (hb.min hl1 hm.2) hok1)
  · exact .stop (by omega) hm.1.toZ0
lemma T7 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {m tg lb k:ℕ} {S:Finset ℕ} (hl:LiveL R lb m tg k S) (hm:∀ q < k,¬ Sol Z0 m tg q (C m ({x | R x≠0} ∪ (S:Set ℕ)))):Live R m tg k S\/∃ k0 d a b S1,k=k0 + 1/\R a≠0/\R b≠0/\lb ≤ gkey (R a) (R b) d/\Bi Z0 d a b S S1/\LiveL R (gkey (R a) (R b) d + 1) m tg k0 S1:=by
 induction hl with
 | stop=>exact inl .stop
 | @bi k d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x | R x≠0} with hQ
  have hfr:op d0 a b∉C m (Q ∪ ((insert a (insert b U):Finset ℕ):Set ℕ)):=by
   intro hg
   apply hm k (by omega)
   refine hl.toZ0.sol.mono le_rfl fun x hx=>?_
   simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx
   rcases hx with rfl | hx
   · exact hg
   · exact inl (inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (inl (inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (inl (inl h))
  have hm':∀ q < k,¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q hq hs
   refine hm (q + 1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (inl (inr (by simp))) (inl (inr (by simp))) (E5 _ _ _) (hs.mono le_rfl ?_))
   rintro x ((hx | hx) | hx)
   · exact inr (inl (inl hx))
   · simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx
     rcases hx with rfl | hx
     · exact inl rfl
     · exact inr (inl (inr (by simp [hx])))
   · exact inr (inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hlb_xy,⟨hxy,V,e1,rfl,_⟩,hl1⟩
  · by_cases hW:R a≠0/\R b≠0
    · have hlb0:lb ≤ gkey (R a) (R b) d0:=by
       rcases hal0 with h' | h' | h'
       · exact absurd h' hW.1
       · exact absurd h' hW.2
       · exact h'
      refine inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlb0,⟨hab,U,rfl,rfl,E5 _ _ _⟩,LiveL.ofR h⟩
    · have har:Al R d0 a b:=by
       by_contra hc;simp only [Al,not_or] at hc;exact hW hc
      exact inl (.bi hab har h)
  · have swap_xy:∀ (hal_next:R a=0\/R b=0\/gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
     ∃ k1 d1 a1 b1 S1',k0 + 1 + 1=k1 + 1/\R a1≠0/\R b1≠0/\lb ≤ gkey (R a1) (R b1) d1/\Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' /\
      LiveL R (gkey (R a1) (R b1) d1 + 1) m tg k1 S1':=by
     intro hal_next
     set o:=op d0 a b with ho
     have nx:x≠o:=fun e=>hx (e▸hfR)
     have ny:y≠o:=fun e=>hy (e▸hfR)
     have hmV:o∈V:=by
      have:o∈insert x (insert y V):=by rw [← e1];simp
      simp at this
      rcases this with h | h | h
      · exact absurd h.symm nx
      · exact absurd h.symm ny
      · exact h
     have eU:U=insert x (insert y (V.erase o)):=by
      ext z
      by_cases hz:z=o
      · subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw [e1]
        simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
        exact this
     refine ⟨k0 + 1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hlb_xy,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,E5 _ _ _⟩,?_⟩
     · rw [eU];ext z;simp only [mem_insert]
       constructor <;> (rintro (h | h | h | h | h) <;> simp only [h,true_or,or_true])
     · ext z;simp only [mem_insert]
       constructor <;> (rintro (h | h | h | h) <;> simp only [h,true_or,or_true])
     · refine .bi hab hal_next ?_
       have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
        rw [insert_comm,← ho,insert_erase hmV]
       rw [this];exact hl1
    by_cases hW:R a≠0/\R b≠0
    · have hlb0:lb ≤ gkey (R a) (R b) d0:=by
       rcases hal0 with h' | h' | h'
       · exact absurd h' hW.1
       · exact absurd h' hW.2
       · exact h'
      rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
      · refine inr ⟨k0 + 1,d0,a,b,_,rfl,hW.1,hW.2,hlb0,⟨hab,U,rfl,rfl,E5 _ _ _⟩,?_⟩
        rw [e1]
        exact .bi hxy (inr (inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
      · exfalso
        obtain ⟨rfl,⟨e1',e2'⟩ | ⟨e1',e2'⟩⟩:=M5 (hRle a) (hRle b) (hRle x) (hRle y) heq
        · have e1a:a=x:=hRinj a x hW.1 e1'
          have e2b:b=y:=hRinj b y hW.2 e2'
          subst e1a e2b
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hz
          rcases hz with rfl | hz
          · exact inl (inr (by simp))
          · have:z∈insert a (insert b V):=mem_insert_of_mem (mem_insert_of_mem hz)
            rw [← e1] at this;exact inl (inr this)
        · have e1a:a=y:=hRinj a y hW.1 e1'
          have e2b:b=x:=hRinj b x hW.2 e2'
          subst e1a e2b
          rw [o0 d0 b a] at hl1
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hz
          rcases hz with rfl | hz
          · exact inl (inr (by simp))
          · have:z∈insert b (insert a V):=mem_insert_of_mem (mem_insert_of_mem hz)
            rw [← e1] at this;exact inl (inr this)
      · exact inr (swap_xy (inr (inr (Nat.succ_le_of_lt hgt))))
    · have har:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact hW hc
      exact inr (swap_xy (har.imp id inl))
lemma r7 (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply eq_of_testBit_eq;intro i
 cases d <;> simp [F7] <;> grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma D5 {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=inl ⟨x,by simpa using h,rfl⟩
lemma O4 {n a b:ℕ} (d:Bool) (ha:Cst n a):op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw [r7]
 rcases ha with h | h <;> rw [h] <;> cases d
 · left;simp [op]
 · right;right;simp [op]
 · right;right;apply eq_of_testBit_eq;intro i;simp [op]
 · right;left;apply eq_of_testBit_eq;intro i;simp [op]
lemma Z6 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases O4 (b:=b) d ha with h | h | h
 · exact inl h
 · exact inr h
 · unfold Cst at hb ⊢;rw [h];exact hb
lemma O3 {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a\/Cst n b) (ha:a∈S) (hb:b∈S):op d a b&&&n∈C n (Im n S):=by
 rcases h with h | h
 · rcases O4 (b:=b) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact D5 hb
 · rw [o0]
   rcases O4 (b:=a) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact D5 ha
lemma N3 {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S' ⊆ insert g S) (hg:g&&&n∈Q) (hQ:C n (Im n S) ⊆ Q):C n (Im n S') ⊆ Q:=by
 rintro x (⟨y,hy,rfl⟩ | hx)
 · have:=h hy;simp at this
   rcases this with rfl | h'
   · exact hg
   · exact hQ (D5 h')
 · exact hQ (inr hx)
lemma Bi.im {tg n a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (tg&&&n) q (C n (Im n S'))):Sol Z0 n (tg&&&n) (q + 1) (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (D5 ha) (D5 hb) (E5 _ _ _) (hs.mono le_rfl (N3 hsub ?_ (Set.subset_insert _ _)))
 rw [r7];exact inl rfl
lemma Bi.kill {tg n a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
 (hc:Cst n a\/Cst n b) (hs:Sol Z0 n (tg&&&n) q (C n (Im n S'))) :
 Sol Z0 n (tg&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (N3 h.sub.2.2 (O3 d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const {m tg n:ℕ} (hT0:tg&&&n≠0) (hT1:tg&&&n≠n) {k:ℕ} {S:Finset ℕ} (h:Min R m tg k S):∃ q,q + (S.filter (Cst n)).card ≤ k/\Sol Z0 n (tg&&&n) q (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (D5 (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h | h);exacts [hT0 h,hT1 h]
 | @bi k d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (k8 _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=card_insert_le a (U.filter (Cst n))
  have cb:=card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  · refine ⟨q,?_,hu.kill (inl hca) hs⟩
    rw [filter_insert,ite_eq_left hca,filter_insert]
    by_cases hcb:Cst n b
    · rw [ite_eq_left hcb]
      rw [filter_insert,ite_eq_left (Z6 d hca hcb),card_insert_of_notMem (by simp [hf])] at hq
      have:=card_insert_le a (insert b (U.filter (Cst n)));omega
    · rw [ite_eq_right hcb];omega
  · rw [filter_insert,ite_eq_right hca,filter_insert]
    by_cases hcb:Cst n b
    · refine ⟨q,?_,hu.kill (inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    · refine ⟨q + 1,?_,hu.im hs⟩
      rw [ite_eq_right hcb];omega
lemma Min.proper {m tg k:ℕ} (hT:tg&&&m=tg) (hT0:tg≠0) (hT1:tg≠m) {S:Finset ℕ} (hS:∀ x∈S,x&&&m=x) (h:Min R m tg k S):0∉S/\m∉S:=by
 obtain ⟨q,hq,hs⟩:=h.const (n:=m) (by rwa [hT]) (by rwa [hT])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;simp only;rw [hS y hy];exact hy
  · intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key:∀ x∈S,¬ Cst m x:=by
  intro x hx hc
  have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q (by omega) hs
 exact ⟨fun h0=>key 0 h0 (inl (by simp)),fun h1=>key m h1 (inr (by simp))⟩
def l9 (w t f:ℕ):Prop:=w.testBit t=true/\w.testBit f=false
lemma W3 {d:Bool} {a b t f:ℕ} (h:l9 (op d a b) t f):l9 a t f\/l9 b t f:=by
 unfold l9 at h ⊢
 rw [F7,F7] at h
 cases d <;> cases ha:a.testBit t <;> cases hb:b.testBit t <;> cases ha':a.testBit f <;> cases hb':b.testBit f <;> simp_all
lemma Live.cov {m tg k:ℕ} {S:Finset ℕ} (hl:Live R m tg k S) {t f:ℕ} (ht:tg.testBit t=true) (hf:tg.testBit f=false):∃ w∈S,l9 w t f:=by
 induction hl with
 | stop=>exact ⟨tg,by simp,ht,hf⟩
 | @bi k d a b U _ _ _ ih =>
  obtain ⟨w,hw,hsep⟩:=ih
  simp only [mem_insert] at hw
  rcases hw with rfl | hw
  · rcases W3 hsep with h | h
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩
  · exact ⟨w,by simp [hw],hsep⟩
def Uq (S:Finset ℕ) (w t f:ℕ):Prop :=
 l9 w t f/\∀ x∈S,x≠w->¬ l9 x t f
def TF (tm fm t f:ℕ):Prop:=tm.testBit t=true/\fm.testBit f=true
def Ht (tm fm:ℕ) (S:Finset ℕ) (a b:ℕ):Prop :=
 (∃ t f1 f2,TF tm fm t f1/\TF tm fm t f2/\Uq S a t f1/\Uq S b t f2) /\
 (∃ f t1 t2,TF tm fm t1 f/\TF tm fm t2 f/\Uq S a t1 f/\Uq S b t2 f)
lemma X6 {m tg k a b c t f:ℕ} {d:Bool} {U:Finset ℕ} (ht:tg.testBit t=true) (hf:tg.testBit f=false) (hl:Live R m tg k (insert (op d a b) U)) (h1:c=a->a∉U) (h2:c=b->b∉U) (hu:Uq (insert a (insert b U)) c t f):Uq (insert (op d a b) U) (if c=a\/c=b then op d a b else c) t f:=by
 obtain ⟨w,hw,hs⟩:=hl.cov ht hf
 by_cases hcc:c=a\/c=b
 · rw [ite_eq_left hcc]
   have hcU:c∉U:=by rcases hcc with rfl | rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀ x∈U,¬ l9 x t f:=fun x hx=>hu.2 x (by simp [hx]) (fun e=>hcU (e▸hx))
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · refine ⟨hs,fun x hx hne=>?_⟩
     simp only [Finset.mem_insert] at hx
     exact hU x (hx.resolve_left hne)
   · exact absurd hs (hU w hw)
 · rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨hu.1,fun x hx hne=>?_⟩
   simp only [Finset.mem_insert] at hx
   rcases hx with rfl | hx
   · intro hsep
     rcases W3 hsep with h | h
     · exact hu.2 a (by simp) (Ne.symm hcc.1) h
     · exact hu.2 b (by simp) (Ne.symm hcc.2) h
   · exact hu.2 x (by simp [hx]) hne
def Dom (tm fm u o:ℕ):Prop :=
 (∀ t,tm.testBit t=true->o.testBit t=true->u.testBit t=true) /\
 (∀ f,fm.testBit f=true->o.testBit f=false->u.testBit f=false)
lemma Dom.refl (tm fm x:ℕ):Dom tm fm x x:=⟨fun _ _ h=>h,fun _ _ h=>h⟩
lemma Dom.op {tm fm a a' b b':ℕ} (d:Bool) (ha:Dom tm fm a' a) (hb:Dom tm fm b' b):Dom tm fm (op d a' b') (op d a b):=by
 constructor
 · intro t ht h
   rw [F7] at h ⊢
   cases d
   · simp only [Bool.cond_false,and_eq_true] at h ⊢
     exact ⟨ha.1 t ht h.1,hb.1 t ht h.2⟩
   · simp only [Bool.cond_true,or_eq_true] at h ⊢
     exact h.imp (ha.1 t ht) (hb.1 t ht)
 · intro f hf h
   rw [F7] at h ⊢
   cases d
   · simp only [Bool.cond_false,and_eq_false_iff] at h ⊢
     exact h.imp (ha.2 f hf) (hb.2 f hf)
   · simp only [Bool.cond_true,or_eq_false_iff] at h ⊢
     exact ⟨ha.2 f hf h.1,hb.2 f hf h.2⟩
lemma T8 {mz tm fm y:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hy:y&&&mz=y) (hd:Dom tm fm y tm):y=tm:=by
 apply eq_of_testBit_eq;intro i
 have hymz:y.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [← hy,testBit_and,and_eq_true] at h;exact h.2
 have htm_mz:tm.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [htm,testBit_and,and_eq_true] at h;exact h.2
 cases ht:tm.testBit i with
 | true=>exact hd.1 i ht ht
 | false =>
  cases hmz:mz.testBit i with
  | false =>
   cases hyi:y.testBit i with
   | false=>rfl
   | true=>exact absurd (hymz hyi) (by simp [hmz])
  | true =>
   have hf:fm.testBit i=true:=by rw [hfm,testBit_xor,hmz,ht];rfl
   exact hd.2 i hf ht
lemma Sol.dom_replace {mz tm fm q:ℕ} {V:Set ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (h:Sol Z0 mz tm q V):∀ {W:Set ℕ},(∀ x∈V,∃ y∈W,Dom tm fm y x)->(∀ y∈W,y&&&mz=y)->Sol Z0 mz tm q W:=by
 induction h with
 | done ht =>
  intro W hdom hsub
  obtain ⟨y,hyW,hyd⟩:=hdom tm ht
  rw [T8 htm hfm (hsub y hyW) hyd] at hyW
  exact .done hyW
 | @bi q V d a b ha hb _ _ ih =>
  intro W hdom hsub
  obtain ⟨a',ha'W,ha'd⟩:=hdom a ha
  obtain ⟨b',hb'W,hb'd⟩:=hdom b hb
  refine .bi (d:=d) ha'W hb'W (E5 _ _ _) (ih ?_ ?_)
  · intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hxV
    · exact ⟨op d a' b',Set.mem_insert _ _,Dom.op d ha'd hb'd⟩
    · obtain ⟨y,hyW,hyd⟩:=hdom x hxV
      exact ⟨y,Set.mem_insert_of_mem _ hyW,hyd⟩
  · intro y hy
    rcases Set.mem_insert_iff.1 hy with rfl | hyW
    · rw [r7,hsub a' ha'W,hsub b' hb'W]
    · exact hsub y hyW
lemma Bi.no_dom {mz tm fm a b k:ℕ} {d:Bool} {S S':Finset ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hSsub:∀ x∈S,x&&&mz=x) (h:Bi R d a b S S') (hl:Live R mz tm k S') (hm:∀ q < k + 1,¬ Sol Z0 mz tm q (C mz S)) {u:ℕ} (hu:u∈C mz S) (hdom:Dom tm fm u (op d a b)):False:=by
 refine hm k (by omega) (hl.sol.dom_replace htm hfm (W:=C mz S) ?_ ?_)
 · intro x hx
   have hsub:=h.sub.2.2 hx
   rw [mem_insert] at hsub
   rcases hsub with rfl | hxS
   · exact ⟨u,hu,hdom⟩
   · exact ⟨x,k8 _ _ (by simpa using hxS),Dom.refl tm fm x⟩
 · intro y hy
   rcases hy with hyS | (rfl | rfl)
   · exact hSsub y (by simpa using hyS)
   · simp
   · rw [Nat.and_self]
def C3 (P:ℕ->ℕ->Prop):Prop:=∀ t f t' f':ℕ,P t f->P t' f'->P t f'
lemma F1 (x:ℕ):C3 (l9 x):=fun _ _ _ _ h1 h2=>⟨h1.1,h2.2⟩
def KS (tm fm:ℕ) (D:Finset ℕ) (j:ℕ) (f:ℕ->ℕ->ℕ) (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ)
 (Pi:ℕ->ℕ->ℕ->Prop):Prop :=
 (∀ t i,TF tm fm t i->f t i∈D/\env (f t i) t i) /\
 (∀ x∈D,C3 (env x)) /\
 (∀ x∈D,∀ t i,env x t i->l9 x t i) /\
 (∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,env x t i->env y t i->False) /\
 (∀ x∈D,1 ≤ c x->∀ t i,env x t i->Pi (c x) t i) /\
 (∀ n,C3 (Pi n)) /\
 (∀ n t i,1 ≤ n->Pi n t i->∃ y∈D,1 ≤ c y/\c y ≤ n/\l9 y t i) /\
 (∀ x∈D,c x ≤ j)
lemma KS.own {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) :
 ∀ t i,TF tm fm t i->f t i∈D/\env (f t i) t i:=h.1
lemma KS.envR {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi):∀ x∈D,C3 (env x):=h.2.1
lemma KS.envP {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi):∀ x∈D,∀ t i,env x t i->l9 x t i:=h.2.2.1
lemma KS.s1 {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) :
 ∀ x∈D,∀ y∈D,x≠y->c x=c y->∀ t i,env x t i->env y t i->False:=h.2.2.2.1
lemma KS.s2 {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) :
 ∀ x∈D,1 ≤ c x->∀ t i,env x t i->Pi (c x) t i:=h.2.2.2.2.1
lemma KS.piR {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi):∀ n,C3 (Pi n):=h.2.2.2.2.2.1
lemma KS.s3 {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) :
 ∀ n t i,1 ≤ n->Pi n t i->∃ y∈D,1 ≤ c y/\c y ≤ n/\l9 y t i:=h.2.2.2.2.2.2.1
lemma KS.lab {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi):∀ x∈D,c x ≤ j:=h.2.2.2.2.2.2.2
lemma KS.uq_env {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) {x t i:ℕ} (htf:TF tm fm t i) (hu:Uq D x t i):env x t i:=by
 obtain ⟨hfD,hfe⟩:=h.own t i htf
 have hsep:=h.envP _ hfD t i hfe
 have heq:f t i=x:=by
  by_contra hne
  exact hu.2 _ hfD hne hsep
 rwa [heq] at hfe
lemma KS.ht_ne {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) {a b:ℕ} (ha:a∈D) (hb:b∈D) (hab:a≠b) (hh:Ht tm fm D a b):c a≠c b:=by
 intro hceq
 obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨i,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
 have ea:=h.envR a ha t f1 t1 i (h.uq_env tf1 u1) (h.uq_env tf3 u3)
 have eb:=h.envR b hb t f2 t2 i (h.uq_env tf2 u2) (h.uq_env tf4 u4)
 exact h.s1 a ha b hb hab hceq t i ea eb
lemma Z7 {tg tm fm:ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false):KS tm fm {tg} 0 (fun _ _=>tg) (fun _ t i=>l9 tg t i) (fun _=>0) (fun _ _ _=>False):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t i htf;exact ⟨by simp,htm t htf.1,hfm i htf.2⟩
 · intro x _;exact F1 tg
 · intro x hx t i h;rw [Finset.mem_singleton.1 hx];exact h
 · intro x hx y hy hxy;exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy
 · intro x _ h;simp at h
 · intro n t i t' i' h;exact h.elim
 · intro n t i _ h;exact h.elim
 · intro x _;exact le_rfl
def k5 (c:ℕ->ℕ) (x y:ℕ):ℕ:=if y=x then 1 else if c y=0 then 0 else c y + 1
lemma e9 (c:ℕ->ℕ) (x:ℕ):k5 c x x=1:=by
 unfold k5;exact ite_eq_left rfl
lemma d5 (c:ℕ->ℕ) (x y:ℕ) (h:y≠x):(c y=0/\k5 c x y=0)\/(1 ≤ c y/\k5 c x y=c y + 1):=by
 unfold k5;rw [ite_eq_right h]
 by_cases h0:c y=0
 · rw [ite_eq_left h0];exact inl ⟨h0,rfl⟩
 · rw [ite_eq_right h0];exact inr ⟨by omega,rfl⟩
lemma KS.promote {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) (x:ℕ) (hxD:x∈D):KS tm fm D (j + 1) f (fun y t i=>(y=x/\l9 x t i)\/(y≠x/\env y t i)) (k5 c x) (fun n t i=>(n=1/\l9 x t i)\/(2 ≤ n/\Pi (n - 1) t i)):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t i htf
   obtain ⟨h1,h2⟩:=h.own t i htf
   refine ⟨h1,?_⟩
   by_cases hx:f t i=x
   · exact inl ⟨hx,hx▸h.envP _ h1 t i h2⟩
   · exact inr ⟨hx,h2⟩
 · intro y hy t i t' i' h1 h2
   rcases h1 with ⟨hx,h1⟩ | ⟨hx,h1⟩ <;> rcases h2 with ⟨hx',h2⟩ | ⟨hx',h2⟩
   · exact inl ⟨hx,F1 x t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · exact inr ⟨hx,h.envR y hy t i t' i' h1 h2⟩
 · intro y hy t i h1
   rcases h1 with ⟨hx,h1⟩ | ⟨_,h1⟩
   · rw [hx];exact h1
   · exact h.envP y hy t i h1
 · intro y hy z hz hyz hc t i h1 h2
   by_cases hyx:y=x
   · have hzx:z≠x:=fun hh=>hyz (hyx.trans hh.symm)
     rw [hyx,e9] at hc
     rcases d5 c x z hzx with ⟨_,h3⟩ | ⟨_,h3⟩ <;> omega
   · by_cases hzx:z=x
     · rw [hzx,e9] at hc
       rcases d5 c x y hyx with ⟨_,h3⟩ | ⟨_,h3⟩ <;> omega
     · have hcc:c y=c z:=by
        rcases d5 c x y hyx with ⟨_,h3⟩ | ⟨_,h3⟩ <;>
         rcases d5 c x z hzx with ⟨_,h4⟩ | ⟨_,h4⟩ <;> omega
       rcases h1 with ⟨hx,_⟩ | ⟨_,h1⟩
       · exact hyx hx
       · rcases h2 with ⟨hx,_⟩ | ⟨_,h2⟩
         · exact hzx hx
         · exact h.s1 y hy z hz hyz hcc t i h1 h2
 · intro y hy hc t i h1
   rcases h1 with ⟨hx,h1⟩ | ⟨hx,h1⟩
   · rw [hx,e9];exact inl ⟨rfl,h1⟩
   · rcases d5 c x y hx with ⟨_,h3⟩ | ⟨h4,h3⟩
     · omega
     · rw [h3];refine inr ⟨by omega,?_⟩;rw [Nat.add_sub_cancel];exact h.s2 y hy h4 t i h1
 · intro n t i t' i' h1 h2
   rcases h1 with ⟨hn,h1⟩ | ⟨hn,h1⟩ <;> rcases h2 with ⟨hn',h2⟩ | ⟨hn',h2⟩
   · exact inl ⟨hn,F1 x t i t' i' h1 h2⟩
   · omega
   · omega
   · exact inr ⟨hn,h.piR _ t i t' i' h1 h2⟩
 · intro n t i hn h1
   rcases h1 with ⟨hn1,h1⟩ | ⟨hn2,h1⟩
   · exact ⟨x,hxD,by rw [e9],by rw [e9];omega,h1⟩
   · obtain ⟨y,hy,h3,h4,h5⟩:=h.s3 (n - 1) t i (by omega) h1
     by_cases hyx:y=x
     · exact ⟨y,hy,by rw [hyx,e9],by rw [hyx,e9];omega,h5⟩
     · rcases d5 c x y hyx with ⟨_,h6⟩ | ⟨_,h6⟩
       · omega
       · exact ⟨y,hy,by omega,by omega,h5⟩
 · intro y hy
   have:=h.lab y hy
   by_cases hyx:y=x
   · rw [hyx,e9];omega
   · rcases d5 c x y hyx with ⟨_,h6⟩ | ⟨_,h6⟩ <;> omega
def D4 (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ):Prop :=
 (∀ t i,l9 x t i->env x t i)/\1 ≤ c x/\(1 ≤ c w->c x ≤ c w)
lemma m0 (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x:ℕ) :
 D4 (fun y t i=>(y=x/\l9 x t i)\/(y≠x/\env y t i)) (k5 c x) w x :=
 ⟨fun _ _ h=>inl ⟨rfl,h⟩,by rw [e9],fun h=>by rw [e9];exact h⟩
lemma F3 (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x y:ℕ) (hyx:y≠x) (hwx:w≠x) (h:D4 env c w y):D4 (fun y t i=>(y=x/\l9 x t i)\/(y≠x/\env y t i)) (k5 c x) w y:=by
 obtain ⟨h1,h2,h3⟩:=h
 refine ⟨fun t i hp=>inr ⟨hyx,h1 t i hp⟩,?_,?_⟩
 · rcases d5 c x y hyx with ⟨_,h6⟩ | ⟨_,h6⟩ <;> omega
 · intro hw
   rcases d5 c x y hyx with ⟨_,h6⟩ | ⟨_,h6⟩ <;>
    rcases d5 c x w hwx with ⟨_,h7⟩ | ⟨_,h7⟩ <;> omega
lemma Z8 {tm fm:ℕ} {D':Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hK:KS tm fm D' j f env c Pi) (u v w:ℕ) (_huw:u≠w) (hvw:v≠w) (huv:u≠v) (ka kb:Bool) (hua:u∈D' ↔ ka=true) (hvb:v∈D' ↔ kb=true):∃ (j2:ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop),KS tm fm D' j2 f env2 c2 Pi2/\j2=j + ((bif ka then 1 else 0) + (bif kb then 1 else 0))/\(u∈D'->D4 env2 c2 w u)/\(v∈D'->D4 env2 c2 w v):=by
 cases ka <;> cases kb
 · exact ⟨j,env,c,Pi,hK,rfl,fun h=>Bool.noConfusion (hua.1 h),fun h=>Bool.noConfusion (hvb.1 h)⟩
 · exact ⟨_,_,_,_,hK.promote v (hvb.2 rfl),rfl,fun h=>Bool.noConfusion (hua.1 h),fun _=>m0 env c w v⟩
 · exact ⟨_,_,_,_,hK.promote u (hua.2 rfl),rfl,fun _=>m0 env c w u,fun h=>Bool.noConfusion (hvb.1 h)⟩
 · exact ⟨_,_,_,_,(hK.promote u (hua.2 rfl)).promote v (hvb.2 rfl),rfl,
    fun _=>F3 _ _ w v u huv (Ne.symm hvw) (m0 env c w u),fun _=>m0 _ _ w v⟩
lemma KS.step_c {tm fm:ℕ} {D D':Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f env c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D) (huv:u≠v) (hwD:w∉D) (hw:w∈D') (hD':∀ x∈D',x≠w->x∈D) (cc:ℕ->ℕ->Bool) (hcu:∀ t i,l9 w t i->cc t i=true->l9 u t i) (hcv:∀ t i,l9 w t i->cc t i=false->l9 v t i) (hcr:∀ (b:Bool) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b) (hku:u∈D'->D4 env c w u) (hkv:v∈D'->D4 env c w v):∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop),KS tm fm D j f2 env2 (fun x=>if x∈D' then c x else c w) Pi:=by
 classical
 have hc2a:∀ x,x∈D'->(if x∈D' then c x else c w)=c x:=fun x hx=>ite_eq_left hx
 have hc2b:∀ x,x∉D'->(if x∈D' then c x else c w)=c w:=fun x hx=>ite_eq_right hx
 refine ⟨fun t i=>if f t i=w then (bif cc t i then u else v) else f t i,
  fun x t i=>(x∈D'/\env x t i) \/
   (x∉D'/\env w t i/\((x=u/\cc t i=true)\/(x=v/\cc t i=false))),?_⟩
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t i htf
   obtain ⟨h1,h2⟩:=h.own t i htf
   dsimp only
   by_cases hfw:f t i=w
   · rw [ite_eq_left hfw]
     rw [hfw] at h2
     have hpw:=h.envP w hw t i h2
     cases hcc:cc t i
     · simp only [Bool.cond_false]
       refine ⟨hv,?_⟩
       by_cases hvD:v∈D'
       · exact inl ⟨hvD,(hkv hvD).1 t i (hcv t i hpw hcc)⟩
       · exact inr ⟨hvD,h2,inr ⟨trivial,trivial⟩⟩
     · simp only [Bool.cond_true]
       refine ⟨hu,?_⟩
       by_cases huD:u∈D'
       · exact inl ⟨huD,(hku huD).1 t i (hcu t i hpw hcc)⟩
       · exact inr ⟨huD,h2,inl ⟨trivial,trivial⟩⟩
   · rw [ite_eq_right hfw]
     exact ⟨hD' _ h1 hfw,inl ⟨h1,h2⟩⟩
 · intro x _ t i t' i' h1 h2
   rcases h1 with ⟨hx,h1⟩ | ⟨hx,h1,h1c⟩ <;> rcases h2 with ⟨hx',h2⟩ | ⟨hx',h2,h2c⟩
   · exact inl ⟨hx,h.envR x hx t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · refine inr ⟨hx,h.envR w hw t i t' i' h1 h2,?_⟩
     rcases h1c with ⟨hxu,hc1⟩ | ⟨hxv,hc1⟩ <;> rcases h2c with ⟨hxu',hc2⟩ | ⟨hxv',hc2⟩
     · exact inl ⟨hxu,hcr true t i t' i' hc1 hc2⟩
     · exact absurd (hxu.symm.trans hxv') huv
     · exact absurd (hxu'.symm.trans hxv) huv
     · exact inr ⟨hxv,hcr false t i t' i' hc1 hc2⟩
 · intro x _ t i h1
   rcases h1 with ⟨hx,h1⟩ | ⟨_,h1,h1c⟩
   · exact h.envP x hx t i h1
   · have hpw:=h.envP w hw t i h1
     rcases h1c with ⟨hxu,hc1⟩ | ⟨hxv,hc1⟩
     · rw [hxu];exact hcu t i hpw hc1
     · rw [hxv];exact hcv t i hpw hc1
 · intro x hx y hy hxy hc t i h1 h2
   have hxw:x≠w:=fun hh=>hwD (hh▸hx)
   have hyw:y≠w:=fun hh=>hwD (hh▸hy)
   have hc':(if x∈D' then c x else c w)=(if y∈D' then c y else c w):=hc
   rcases h1 with ⟨hx',h1⟩ | ⟨hx',h1,h1c⟩ <;> rcases h2 with ⟨hy',h2⟩ | ⟨hy',h2,h2c⟩
   · rw [hc2a x hx',hc2a y hy'] at hc';exact h.s1 x hx' y hy' hxy hc' t i h1 h2
   · rw [hc2a x hx',hc2b y hy'] at hc';exact h.s1 x hx' w hw hxw hc' t i h1 h2
   · rw [hc2b x hx',hc2a y hy'] at hc';exact h.s1 w hw y hy' (Ne.symm hyw) hc' t i h1 h2
   · rcases h1c with ⟨hxu,hc1⟩ | ⟨hxv,hc1⟩ <;> rcases h2c with ⟨hyu,hc2⟩ | ⟨hyv,hc2⟩
     · exact hxy (hxu.trans hyu.symm)
     · rw [hc1] at hc2;exact Bool.noConfusion hc2
     · rw [hc1] at hc2;exact Bool.noConfusion hc2
     · exact hxy (hxv.trans hyv.symm)
 · intro x _ hc t i h1
   have hc':1 ≤ (if x∈D' then c x else c w):=hc
   dsimp only
   rcases h1 with ⟨hx',h1⟩ | ⟨hx',h1,_⟩
   · rw [hc2a x hx'] at hc' ⊢;exact h.s2 x hx' hc' t i h1
   · rw [hc2b x hx'] at hc' ⊢;exact h.s2 w hw hc' t i h1
 · exact h.piR
 · intro n t i hn h1
   obtain ⟨y,hy,h3,h4,h5⟩:=h.s3 n t i hn h1
   dsimp only
   by_cases hyw:y=w
   · rw [hyw] at h3 h4 h5
     cases hcc:cc t i
     · refine ⟨v,hv,?_,?_,hcv t i h5 hcc⟩
       · by_cases hvD:v∈D'
         · rw [hc2a v hvD];exact (hkv hvD).2.1
         · rw [hc2b v hvD];exact h3
       · by_cases hvD:v∈D'
         · rw [hc2a v hvD];exact le_trans ((hkv hvD).2.2 h3) h4
         · rw [hc2b v hvD];exact h4
     · refine ⟨u,hu,?_,?_,hcu t i h5 hcc⟩
       · by_cases huD:u∈D'
         · rw [hc2a u huD];exact (hku huD).2.1
         · rw [hc2b u huD];exact h3
       · by_cases huD:u∈D'
         · rw [hc2a u huD];exact le_trans ((hku huD).2.2 h3) h4
         · rw [hc2b u huD];exact h4
   · exact ⟨y,hD' y hy hyw,by rw [hc2a y hy];exact h3,by rw [hc2a y hy];exact h4,h5⟩
 · intro x _
   dsimp only
   by_cases hx':x∈D'
   · rw [hc2a x hx'];exact h.lab x hx'
   · rw [hc2b x hx'];exact h.lab w hw
lemma KS.step {tm fm:ℕ} {D D':Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ}
 {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D' j f env c Pi) (u v w:ℕ) (hu:u∈D) (hv:v∈D)
 (huv:u≠v) (hwD:w∉D) (hw:w∈D') (hD':∀ x∈D',x≠w->x∈D)
 (cc:ℕ->ℕ->Bool)
 (hcu:∀ t i,l9 w t i->cc t i=true->l9 u t i)
 (hcv:∀ t i,l9 w t i->cc t i=false->l9 v t i)
 (hcr:∀ (b:Bool) (t i t' i':ℕ),cc t i=b->cc t' i'=b->cc t i'=b)
 (hku:u∈D'->D4 env c w u) (hkv:v∈D'->D4 env c w v) :
 ∃ (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ),KS tm fm D j f2 env2 c2 Pi :=
 let ⟨f2,env2,hK⟩:=h.step_c u v w hu hv huv hwD hw hD' cc hcu hcv hcr hku hkv;⟨f2,env2,_,hK⟩
lemma Min.ks {m tg tm fm k:ℕ} {S:Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hl:Live R m tg k S) (hm:∀ q < k,¬ Sol Z0 m tg q (C m (S:Set ℕ))):∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop),KS tm fm S j f env c Pi/\j + S.card=k + 1:=by
 classical
 induction hl with
 | stop=>exact ⟨0,_,_,_,_,Z7 htm hfm,by simp⟩
 | @bi k d a b U hab hal hl ih =>
  have hb_bi:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨j,f,env,c,Pi,hK,hj⟩:=ih (hb_bi.min hl hm).2
  have hwS:op d a b∉insert a (insert b U):=fun h=>hb_bi.fresh hl hm (k8 _ _ (by simpa using h))
  have hwU:op d a b∉U:=fun h=>hwS (by simp [h])
  have hwa:a≠op d a b:=fun e=>hwS (by rw [← e];simp)
  have hwb:b≠op d a b:=fun e=>hwS (by rw [← e];simp)
  rw [card_insert_of_notMem hwU] at hj
  set ka:=decide (a∈U)
  set kb:=decide (b∈U)
  have hua:a∈insert (op d a b) U ↔ ka=true:=by
   simp only [mem_insert,hwa,false_or,ka,decide_eq_true_eq]
  have hvb:b∈insert (op d a b) U ↔ kb=true:=by
   simp only [mem_insert,hwb,false_or,kb,decide_eq_true_eq]
  obtain ⟨j2,env2,c2,Pi2,hK2,hj2,hpu,hpv⟩ :=
   Z8 hK a b (op d a b) hwa hwb hab ka kb hua hvb
  have hD':∀ x∈insert (op d a b) U,x≠op d a b->x∈insert a (insert b U):=fun x hx hne=>by
   rcases Finset.mem_insert.1 hx with h | h
   · exact absurd h hne
   · simp [h]
  have hfin:∃ (f2:ℕ->ℕ->ℕ) (env3:ℕ->ℕ->ℕ->Prop) (c3:ℕ->ℕ),
   KS tm fm (insert a (insert b U)) j2 f2 env3 c3 Pi2:=by
   cases d
   · refine hK2.step a b (op false a b) (by simp) (by simp) hab hwS (Finset.mem_insert_self _ _) hD'
      (fun _ i=>!(a.testBit i)) ?_ ?_ (fun _ _ _ _ _ _ h2=>h2) hpu hpv
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_false,testBit_and,and_eq_true,and_eq_false_iff] at hsep
       exact ⟨hsep.1.1,by cases h:a.testBit i <;> simp_all⟩
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_false,testBit_and,and_eq_true,and_eq_false_iff] at hsep
       have ha1:a.testBit i=true:=by cases h:a.testBit i <;> simp_all
       exact ⟨hsep.1.2,hsep.2.resolve_left (by simp [ha1])⟩
   · refine hK2.step a b (op true a b) (by simp) (by simp) hab hwS (Finset.mem_insert_self _ _) hD'
      (fun t _=>a.testBit t) ?_ ?_ (fun _ _ _ _ _ h1 _=>h1) hpu hpv
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_true,testBit_or,or_eq_true,or_eq_false_iff] at hsep
       exact ⟨hcc,hsep.2.1⟩
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_true,testBit_or,or_eq_true,or_eq_false_iff] at hsep
       exact ⟨hsep.1.resolve_left (by simp [hcc]),hsep.2.2⟩
  obtain ⟨f2,env3,c3,hK3⟩:=hfin
  refine ⟨j2,f2,env3,c3,Pi2,hK3,?_⟩
  by_cases haU:a∈U <;> by_cases hbU:b∈U
  · have hka:ka=true:=by simp [ka,haU]
    have hkb:kb=true:=by simp [kb,hbU]
    have eS:insert a (insert b U)=U:=by rw [insert_eq_of_mem hbU,insert_eq_of_mem haU]
    rw [eS];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=true:=by simp [ka,haU]
    have hkb:kb=false:=by simp [kb,hbU]
    have eS:insert a (insert b U)=insert b U:=by rw [insert_comm,insert_eq_of_mem haU]
    rw [eS,card_insert_of_notMem hbU];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=false:=by simp [ka,haU]
    have hkb:kb=true:=by simp [kb,hbU]
    have eS:insert a (insert b U)=insert a U:=by rw [insert_eq_of_mem hbU]
    rw [eS,card_insert_of_notMem haU];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=false:=by simp [ka,haU]
    have hkb:kb=false:=by simp [kb,hbU]
    have ha':a∉insert b U:=by simp [hab,haU]
    rw [card_insert_of_notMem ha',card_insert_of_notMem hbU];rw [hka,hkb] at hj2;simp at hj2;omega
lemma Q4 {m tg tm fm k:ℕ} {S:Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ f,fm.testBit f=true->tg.testBit f=false) (hl:Live R m tg k S) (hm:∀ q < k,¬ Sol Z0 m tg q (C m (S:Set ℕ))):∃ (x:ℕ) (f:ℕ->ℕ),S.card + x=k + 1/\(∀ a∈S,f a ≤ x)/\∀ a∈S,∀ b∈S,a≠b->Ht tm fm S a b->f a≠f b:=by
 obtain ⟨j,_,_,c,_,hKS,hj⟩:=Min.ks htm hfm hl hm
 exact ⟨j,c,by omega,hKS.lab,fun a ha b hb hab hh=>hKS.ht_ne ha hb hab hh⟩
def k7 (tm fm:ℕ) (S P:Finset ℕ) (hasHi:Bool) (hi:ℕ)
 (f:ℕ->ℕ->ℕ) (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop):Prop :=
 KS tm fm S hi f env c Pi /\
 (hasHi=true->1 ≤ hi) /\
 (∀ x∈S,x∉P->c x=0\/(hasHi=true/\c x=hi))
lemma m7 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S'):∃ (j:ℕ) (f:ℕ->ℕ->ℕ) (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (Pi:ℕ->ℕ->ℕ->Prop) (j2:ℕ) (f2:ℕ->ℕ->ℕ) (env2:ℕ->ℕ->ℕ->Prop) (c2:ℕ->ℕ) (Pi2:ℕ->ℕ->ℕ->Prop),j + S'.card=k0 + 1/\KS tm fm S' j f env c Pi/\j2=j + ((bif decide (a∈S') then 1 else 0) + (bif decide (b∈S') then 1 else 0))/\KS tm fm S j2 f2 env2 c2 Pi2/\(a∈S'->b∉S'->∀ x∈S,x≠a->c2 x=0\/2 ≤ c2 x)/\(a∈S'->b∈S'->∀ x∈S,x≠a->x≠b->c2 x=0\/3 ≤ c2 x):=by
 classical
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 obtain ⟨j,f,env,c,Pi,hK,hj⟩:=Min.ks htm hfm hl (hb.min hl hm.2).2
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have hwb:b≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haS:a∈S:=by rw [e1];simp
 have hbS:b∈S:=by rw [e1];simp
 have hwS':op d a b∈S':=by rw [e2];simp
 have hD':∀ x∈S',x≠op d a b->x∈S:=fun x hx hne=>by
  rw [e2] at hx;rw [e1];rcases Finset.mem_insert.1 hx with h | h;exact absurd h hne;simp [h]
 have hstep:∀ {j2:ℕ} {env2:ℕ->ℕ->ℕ->Prop} {c2:ℕ->ℕ} {Pi2:ℕ->ℕ->ℕ->Prop},
  KS tm fm S' j2 f env2 c2 Pi2 ->
  (a∈S'->D4 env2 c2 (op d a b) a)->(b∈S'->D4 env2 c2 (op d a b) b) ->
  ∃ f3 env3,KS tm fm S j2 f3 env3 (fun x=>if x∈S' then c2 x else c2 (op d a b)) Pi2:=by
  intro j2 env2 c2 Pi2 hK2 hpu hpv
  cases d
  · exact hK2.step_c a b (op false a b) haS hbS hab hwS hwS' hD'
     (fun _ i=>!(a.testBit i))
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_false,testBit_and,and_eq_true,and_eq_false_iff] at hsep
      exact ⟨hsep.1.1,by cases h:a.testBit i <;> simp_all⟩)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_false,testBit_and,and_eq_true,and_eq_false_iff] at hsep
      have ha1:a.testBit i=true:=by cases h:a.testBit i <;> simp_all
      exact ⟨hsep.1.2,hsep.2.resolve_left (by simp [ha1])⟩)
     (fun _ _ _ _ _ _ h2=>h2) hpu hpv
  · exact hK2.step_c a b (op true a b) haS hbS hab hwS hwS' hD'
     (fun t _=>a.testBit t)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_true,testBit_or,or_eq_true,or_eq_false_iff] at hsep
      exact ⟨hcc,hsep.2.1⟩)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_true,testBit_or,or_eq_true,or_eq_false_iff] at hsep
      exact ⟨hsep.1.resolve_left (by simp [hcc]),hsep.2.2⟩)
     (fun _ _ _ _ _ h1 _=>h1) hpu hpv
 by_cases ha':a∈S' <;> by_cases hb':b∈S'
 · have hK2:=(hK.promote a ha').promote b hb'
   let env1:ℕ->ℕ->ℕ->Prop:=fun y t i=>(y=a/\l9 a t i)\/(y≠a/\env y t i)
   have hpu:a∈S'->D4 (fun y t i=>(y=b/\l9 b t i)\/(y≠b/\env1 y t i)) (k5 (k5 c a) b) (op d a b) a:=fun _ =>
    F3 env1 (k5 c a) (op d a b) b a hab (Ne.symm hwb) (m0 env c (op d a b) a)
   have hpv:b∈S'->D4 (fun y t i=>(y=b/\l9 b t i)\/(y≠b/\env1 y t i)) (k5 (k5 c a) b) (op d a b) b:=fun _ =>
    m0 env1 (k5 c a) (op d a b) b
   obtain ⟨f3,env3,hK3⟩:=hstep hK2 hpu hpv
   refine ⟨j,f,env,c,Pi,j + 2,f3,env3,_,_,hj,hK,by simp [ha',hb'],hK3,
    fun _ hnb=>absurd hb' hnb,fun _ _ x _ hxa hxb=>?_⟩
   by_cases hx':x∈S'
   · rw [ite_eq_left hx']
     rcases d5 (k5 c a) b x hxb with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact inl h1
     · rcases d5 c a x hxa with ⟨_,h2⟩ | ⟨_,h2⟩ <;> omega
   · rw [ite_eq_right hx']
     rcases d5 (k5 c a) b (op d a b) (Ne.symm hwb) with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact inl h1
     · rcases d5 c a (op d a b) (Ne.symm hwa) with ⟨_,h2⟩ | ⟨_,h2⟩ <;> omega
 · have hK2:=hK.promote a ha'
   obtain ⟨f3,env3,hK3⟩:=hstep hK2 (fun _=>m0 env c (op d a b) a) (fun h=>absurd h hb')
   refine ⟨j,f,env,c,Pi,j + 1,f3,env3,_,_,hj,hK,by simp [ha',hb'],hK3,
    fun _ _ x _ hxa=>?_,fun _ hbb=>absurd hbb hb'⟩
   by_cases hx':x∈S'
   · rw [ite_eq_left hx']
     rcases d5 c a x hxa with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact inl h1
     · exact inr (by omega)
   · rw [ite_eq_right hx']
     rcases d5 c a (op d a b) (Ne.symm hwa) with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact inl h1
     · exact inr (by omega)
 · have hK2:=hK.promote b hb'
   obtain ⟨f3,env3,hK3⟩:=hstep hK2 (fun h=>absurd h ha') (fun _=>m0 env c (op d a b) b)
   exact ⟨j,f,env,c,Pi,j + 1,f3,env3,_,_,hj,hK,by simp [ha',hb'],hK3,
    fun h=>absurd h ha',fun h=>absurd h ha'⟩
 · obtain ⟨f3,env3,hK3⟩:=hstep hK (fun h=>absurd h ha') (fun h=>absurd h hb')
   exact ⟨j,f,env,c,Pi,j,f3,env3,_,_,hj,hK,by simp [ha',hb'],hK3,
    fun h=>absurd h ha',fun h=>absurd h ha'⟩
lemma z5 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:S.card=k0 + 1) (ha':a∈S') (hb':b∉S'):∃ f env c Pi,k7 tm fm S {a} false 1 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∉U:=fun h=>hb' (by rw [e2];simp [h])
 have hS'card:S'.card=S.card:=by
  have eS:S=insert b U:=by rw [e1,insert_comm,insert_eq_of_mem haU]
  rw [e2,eS,card_insert_of_notMem hwU,card_insert_of_notMem hbU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,hk1,_⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,decide_false,Bool.cond_true,Bool.cond_false] at hj2
 have hj2_1:j2=1:=by omega
 subst hj2_1
 refine ⟨f2,env2,c2,Pi2,hK2,fun h=>Bool.noConfusion h,fun x hx hxa=>?_⟩
 have hne:x≠a:=fun e=>hxa (by simp [e])
 have hle:=hK2.lab x hx
 rcases hk1 ha' hb' x hx hne with h0 | hge
 · exact inl h0
 · omega
lemma z4 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:k0 ≤ S.card) (ha':a∈S') (hb':b∉S'):∃ f env c Pi,k7 tm fm S {a} true 2 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∉U:=fun h=>hb' (by rw [e2];simp [h])
 have hS'card:S'.card=S.card:=by
  have eS:S=insert b U:=by rw [e1,insert_comm,insert_eq_of_mem haU]
  rw [e2,eS,card_insert_of_notMem hwU,card_insert_of_notMem hbU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,hk1,_⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,decide_false,Bool.cond_true,Bool.cond_false] at hj2
 have hj2_le:j2 ≤ 2:=by omega
 have hKS2:KS tm fm S 2 f2 env2 c2 Pi2 :=
  ⟨hK2.own,hK2.envR,hK2.envP,hK2.s1,hK2.s2,hK2.piR,hK2.s3,fun x hx=>le_trans (hK2.lab x hx) hj2_le⟩
 refine ⟨f2,env2,c2,Pi2,hKS2,fun _=>by omega,fun x hx hxa=>?_⟩
 have hne:x≠a:=fun e=>hxa (by simp [e])
 have hle:=hKS2.lab x hx
 rcases hk1 ha' hb' x hx hne with h0 | hge
 · exact inl h0
 · exact inr ⟨rfl,by omega⟩
lemma H5 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:S.card=k0) (ha':a∈S') (hb':b∈S'):∃ f env c Pi,k7 tm fm S ({a,b}:Finset ℕ) false 2 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have hwb:b≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∈U:=by rw [e2,mem_insert] at hb';exact hb'.resolve_left hwb
 have hS'card:S'.card=S.card + 1:=by
  have eS:S=U:=by rw [e1,insert_eq_of_mem hbU,insert_eq_of_mem haU]
  rw [e2,eS,card_insert_of_notMem hwU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,_,hk2⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,Bool.cond_true] at hj2
 have hj2_2:j2=2:=by omega
 subst hj2_2
 refine ⟨f2,env2,c2,Pi2,hK2,fun h=>Bool.noConfusion h,fun x hx hxab=>?_⟩
 have hxa:x≠a:=fun e=>hxab (by simp [e])
 have hxb:x≠b:=fun e=>hxab (by simp [e])
 have hle:=hK2.lab x hx
 rcases hk2 ha' hb' x hx hxa hxb with h0 | hge
 · exact inl h0
 · omega
lemma H4 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:k0 ≤ S.card + 1) (ha':a∈S') (hb':b∈S'):∃ f env c Pi,k7 tm fm S ({a,b}:Finset ℕ) true 3 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have hwb:b≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∈U:=by rw [e2,mem_insert] at hb';exact hb'.resolve_left hwb
 have hS'card:S'.card=S.card + 1:=by
  have eS:S=U:=by rw [e1,insert_eq_of_mem hbU,insert_eq_of_mem haU]
  rw [e2,eS,card_insert_of_notMem hwU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,_,hk2⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,Bool.cond_true] at hj2
 have hj2_le:j2 ≤ 3:=by omega
 have hKS3:KS tm fm S 3 f2 env2 c2 Pi2 :=
  ⟨hK2.own,hK2.envR,hK2.envP,hK2.s1,hK2.s2,hK2.piR,hK2.s3,fun x hx=>le_trans (hK2.lab x hx) hj2_le⟩
 refine ⟨f2,env2,c2,Pi2,hKS3,fun _=>by omega,fun x hx hxab=>?_⟩
 have hxa:x≠a:=fun e=>hxab (by simp [e])
 have hxb:x≠b:=fun e=>hxab (by simp [e])
 have hle:=hKS3.lab x hx
 rcases hk2 ha' hb' x hx hxa hxb with h0 | hge
 · exact inl h0
 · exact inr ⟨rfl,by omega⟩
inductive LiveG (R:ℕ->ℕ) (m tg:ℕ):ℕ->Finset ℕ->Finset ℕ->Prop
 | stop:LiveG R m tg 0 {tg} ∅
 | bi {k:ℕ} {d:Bool} {a b:ℕ} {U G:Finset ℕ}:a≠b ->
  LiveG R m tg k (insert (op d a b) U) G ->
  LiveG R m tg (k + 1) (insert a (insert b U))
   (if R a≠0/\R b≠0 then insert (gkey (R a) (R b) d) G else G)
lemma Live.toG {m tg k:ℕ} {S:Finset ℕ} (h:Live Z0 m tg k S):∃ G,LiveG R m tg k S G:=by
 induction h with
 | stop=>exact ⟨∅,.stop⟩
 | bi hab _ _ ih=>obtain ⟨G,hG⟩:=ih;exact ⟨_,.bi hab hG⟩
lemma LiveG.toZ0 {m tg k:ℕ} {S G:Finset ℕ} (h:LiveG R m tg k S G):Live Z0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ ih=>exact .bi hab (E5 _ _ _) ih
lemma LiveG.toR {m tg k:ℕ} {S G:Finset ℕ} (h:LiveG R m tg k S G) (h0:G=∅):Live R m tg k S:=by
 induction h with
 | stop=>exact .stop
 | @bi k d a b U G' hab hl ih =>
  by_cases hW:R a≠0/\R b≠0
  · rw [ite_eq_left hW] at h0;exact absurd h0 (Finset.insert_ne_empty _ _)
  · rw [ite_eq_right hW] at h0
    have har:Al R d a b:=by by_contra hc;simp only [Al,not_or] at hc;exact hW hc
    exact .bi hab har (ih h0)
lemma LiveG.toLiveL {lb m tg k:ℕ} {S G:Finset ℕ} (h:LiveG R m tg k S G) (hlb:∀ g∈G,lb ≤ g):LiveL R lb m tg k S:=by
 induction h with
 | stop=>exact .stop
 | @bi k d a b U G' hab hl ih =>
  by_cases hW:R a≠0/\R b≠0
  · rw [ite_eq_left hW] at hlb
    refine .bi hab (inr (inr (hlb _ (by simp)))) (ih fun g hg=>hlb g (by simp [hg]))
  · rw [ite_eq_right hW] at hlb
    have har:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact hW hc
    exact .bi hab (har.imp id inl) (ih hlb)
lemma LiveG.mem_lt {m tg k:ℕ} {S G:Finset ℕ} (hRle:∀ x,R x ≤ 15) (h:LiveG R m tg k S G):∀ g∈G,g < 512:=by
 induction h with
 | stop=>simp
 | @bi k d a b U G' hab hl ih =>
  intro g hg
  by_cases hW:R a≠0/\R b≠0
  · rw [ite_eq_left hW,mem_insert] at hg
    rcases hg with rfl | hg
    · unfold gkey;have:=hRle a;have:=hRle b;cases d <;> cases ble (R a) (R b) <;> simp <;> omega
    · exact ih g hg
  · rw [ite_eq_right hW] at hg;exact ih g hg
lemma y6 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {m tg k:ℕ} {S G:Finset ℕ} (hl:LiveG R m tg k S G) (hm:∀ q < k,¬ Sol Z0 m tg q (C m ({x | R x≠0} ∪ (S:Set ℕ)))) (hG:G.Nonempty):∃ k0 d a b S1,k=k0 + 1/\R a≠0/\R b≠0/\gkey (R a) (R b) d=G.min' hG/\Bi Z0 d a b S S1/\LiveG R m tg k0 S1 (G.erase (G.min' hG)):=by
 classical
 induction hl with
 | stop=>simp at hG
 | @bi k d0 a b U G' hab hl ih =>
  set Q:Set ℕ:={x | R x≠0} with hQ
  have hfr:op d0 a b∉C m (Q ∪ ((insert a (insert b U):Finset ℕ):Set ℕ)):=by
   intro hg;apply hm k (by omega)
   refine hl.toZ0.sol.mono le_rfl fun x hx=>?_
   simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx
   rcases hx with rfl | hx;exact hg;exact inl (inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (inl (inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (inl (inl h))
  have hm':∀ q < k,¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q hq hs
   refine hm (q + 1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (inl (inr (by simp))) (inl (inr (by simp))) (E5 _ _ _) (hs.mono le_rfl ?_))
   rintro x ((hx | hx) | hx)
   · exact inr (inl (inl hx))
   · simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx
     rcases hx with rfl | hx;exact inl rfl;exact inr (inl (inr (by simp [hx])))
   · exact inr (inr hx)
  have swap_xy:∀ {k0:ℕ} {d:Bool} {x y:ℕ} {V G1:Finset ℕ},
   k=k0 + 1->R x≠0->R y≠0->x≠y ->
   insert (op d0 a b) U=insert x (insert y V) ->
   LiveG R m tg k0 (insert (op d x y) V) G1 ->
   ∃ S1',Bi Z0 d x y (insert a (insert b U)) S1' /\
    LiveG R m tg (k0 + 1) S1' (if R a≠0/\R b≠0 then insert (gkey (R a) (R b) d0) G1 else G1):=by
   intro k0 d x y V G1 _ hx hy hxy e1 hl1
   set o:=op d0 a b with ho
   have nx:x≠o:=fun e=>hx (e▸hfR)
   have ny:y≠o:=fun e=>hy (e▸hfR)
   have hmV:o∈V:=by
    have:o∈insert x (insert y V):=by rw [← e1];simp
    simp at this;rcases this with h | h | h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw [e1]
      simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine ⟨insert a (insert b (insert (op d x y) (V.erase o))),
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,E5 _ _ _⟩,?_⟩
   · rw [eU];ext z;simp only [mem_insert]
     constructor <;> (rintro (h | h | h | h | h) <;> simp only [h,true_or,or_true])
   · ext z;simp only [mem_insert]
     constructor <;> (rintro (h | h | h | h) <;> simp only [h,true_or,or_true])
   · refine .bi hab ?_
     have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
      rw [insert_comm,← ho,insert_erase hmV]
     rw [this];exact hl1
  by_cases hW:R a≠0/\R b≠0
  · simp only [ite_eq_left hW] at hG ⊢
    set g0:=gkey (R a) (R b) d0
    by_cases hGe:G'=∅
    · subst hGe
      have hmin:({g0}:Finset ℕ).min' hG=g0:=Finset.min'_singleton g0
      refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hmin.symm,⟨hab,U,rfl,rfl,E5 _ _ _⟩,?_⟩
      have her:({g0}:Finset ℕ).erase (({g0}:Finset ℕ).min' hG)=∅:=by rw [hmin];simp
      change LiveG R m tg k (insert (op d0 a b) U) (({g0}:Finset ℕ).erase (({g0}:Finset ℕ).min' hG))
      rw [her];exact hl
    · have hG':G'.Nonempty:=Finset.nonempty_iff_ne_empty.2 hGe
      set g':=G'.min' hG'
      rcases Nat.lt_trichotomy g0 g' with hlt | heq | hgt
      · have hmin:(insert g0 G').min' hG=g0:=by
         apply le_antisymm
         · exact min'_le _ _ (by simp)
         · exact le_min' _ _ _ fun z hz=>by
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact le_rfl
            · exact le_trans (le_of_lt hlt) (min'_le _ _ hz)
        have hnot:g0∉G':=fun hm=>by have:=min'_le G' g0 hm;omega
        refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hmin.symm,⟨hab,U,rfl,rfl,E5 _ _ _⟩,?_⟩
        rw [hmin,Finset.erase_insert hnot];exact hl
      · exfalso
        obtain ⟨k0,d,x,y,S1,rfl,hx,hy,hgx,⟨hxy,V,e1,rfl,_⟩,hl1⟩:=ih hm' hG'
        obtain ⟨rfl,⟨e1',e2'⟩ | ⟨e1',e2'⟩⟩:=M5 (hRle a) (hRle b) (hRle x) (hRle y) (heq.trans hgx.symm)
        · have e1a:a=x:=hRinj a x hW.1 e1'
          have e2b:b=y:=hRinj b y hW.2 e2'
          subst e1a e2b
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hz
          rcases hz with rfl | hz
          · exact inl (inr (by simp))
          · have:z∈insert a (insert b V):=mem_insert_of_mem (mem_insert_of_mem hz)
            rw [← e1] at this;exact inl (inr this)
        · have e1a:a=y:=hRinj a y hW.1 e1'
          have e2b:b=x:=hRinj b x hW.2 e2'
          subst e1a e2b
          rw [o0 d0 b a] at hl1
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hz
          rcases hz with rfl | hz
          · exact inl (inr (by simp))
          · have:z∈insert b (insert a V):=mem_insert_of_mem (mem_insert_of_mem hz)
            rw [← e1] at this;exact inl (inr this)
      · have hmin:(insert g0 G').min' hG=g':=by
         apply le_antisymm
         · exact min'_le _ _ (mem_insert_of_mem (min'_mem _ _))
         · exact le_min' _ _ _ fun z hz=>by
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact le_of_lt hgt
            · exact min'_le _ _ hz
        obtain ⟨k0,d,x,y,S1,hk,hx,hy,hgx,⟨hxy,V,e1,rfl,_⟩,hl1⟩:=ih hm' hG'
        obtain ⟨S1',hbi',hl'⟩:=swap_xy hk hx hy hxy e1 hl1
        rw [ite_eq_left hW] at hl'
        have her:(insert g0 G').erase ((insert g0 G').min' hG)=insert g0 (G'.erase g'):=by
         rw [hmin,Finset.erase_insert_of_ne (ne_of_gt hgt)]
        refine ⟨k0 + 1,d,x,y,S1',by omega,hx,hy,hgx.trans hmin.symm,hbi',her▸hl'⟩
  · simp only [ite_eq_right hW] at hG ⊢
    obtain ⟨k0,d,x,y,S1,hk,hx,hy,hgx,⟨hxy,V,e1,rfl,_⟩,hl1⟩:=ih hm' hG
    obtain ⟨S1',hbi',hl'⟩:=swap_xy hk hx hy hxy e1 hl1
    rw [ite_eq_right hW] at hl'
    exact ⟨k0 + 1,d,x,y,S1',by omega,hx,hy,hgx,hbi',hl'⟩
end CoreTheory
section Packed
def pk:ℕ->(ℕ->ℕ)->ℕ
 | 0,_=>0
 | n + 1,f=>(pk n (fun j=>f (j + 1))) * 16 + f 0
lemma p7 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,f j=g j):pk n f=pk n g:=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih =>
  simp only [pk,h 0 (Nat.zero_lt_succ n)]
  congr 2;exact ih fun j hj=>h (j + 1) (Nat.succ_lt_succ hj)
lemma W0 {n:ℕ} {f g:ℕ->ℕ}:pk n f + pk n g=pk n (fun j=>f j + g j):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih =>
  simp only [pk]
  rw [← ih (f:=fun j=>f (j + 1)) (g:=fun j=>g (j + 1))]
  omega
lemma J2 {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,g j ≤ f j):pk n f - pk n g=pk n (fun j=>f j - g j):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih =>
  have h0:=h 0 (Nat.zero_lt_succ n)
  have h1:=ih (f:=fun j=>f (j + 1)) (g:=fun j=>g (j + 1)) (fun j hj=>h (j + 1) (Nat.succ_lt_succ hj))
  have hle:pk n (fun j=>g (j + 1)) ≤ pk n (fun j=>f (j + 1)):=by
   have:=W0 (n:=n) (f:=fun j=>g (j + 1)) (g:=fun j=>f (j + 1) - g (j + 1))
   have heq:pk n (fun j=>g (j + 1) + (f (j + 1) - g (j + 1)))=pk n (fun j=>f (j + 1)) :=
    p7 fun j hj=>by have:=h (j + 1) (Nat.succ_lt_succ hj);omega
   omega
  simp only [pk];omega
lemma H7 (q r i:ℕ) (hr:r < 16):(q * 16 + r).testBit i=if i < 4 then r.testBit i else q.testBit (i - 4):=by
 by_cases hi:i < 4
 · rw [ite_eq_left hi,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
   have h1:2 ^ i * (2 * 2 ^ (3 - i))=16:=by
    have:i + (3 - i)=3:=by omega
    calc 2 ^ i * (2 * 2 ^ (3 - i))=2 * (2 ^ i * 2 ^ (3 - i)):=by ring
    _=2 * 2 ^ (i + (3 - i)):=by rw [← Nat.pow_add]
    _=2 * 2 ^ 3:=by rw [this]
    _=16:=by decide
   have hdiv:(q * 16 + r) / 2 ^ i=2 * (q * 2 ^ (3 - i)) + r / 2 ^ i:=by
    rw [show q * 16=2 ^ i * (2 * (q * 2 ^ (3 - i))) by rw [← h1];ring]
    exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
   rw [hdiv,Nat.mul_add_mod]
 · rw [ite_eq_right hi,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
   have hpow:2 ^ i=16 * 2 ^ (i - 4):=by
    rw [show (16:ℕ)=2 ^ 4 by rfl,← Nat.pow_add,show 4 + (i - 4)=i by omega]
   rw [hpow,← Nat.div_div_eq_div_mul]
   have hdiv:(q * 16 + r) / 16=q:=by
    rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hr,Nat.add_zero]
   rw [hdiv]
lemma e6 {n:ℕ} {f:ℕ->ℕ} (hb:∀ j < n,f j < 16) (i:ℕ):(pk n f).testBit i=if i / 4 < n then (f (i / 4)).testBit (i % 4) else false:=by
 induction n generalizing f i with
 | zero=>simp [pk]
 | succ n ih =>
  have h0:=hb 0 (Nat.zero_lt_succ n)
  simp only [pk]
  rw [H7 _ _ _ h0]
  by_cases hi:i < 4
  · have hd0:i / 4=0:=Nat.div_eq_of_lt hi
    have hm0:i % 4=i:=Nat.mod_eq_of_lt hi
    simp [hi,hd0,hm0]
  · rw [ite_eq_right hi,ih (fun j hj=>hb (j + 1) (Nat.succ_lt_succ hj)) (i - 4)]
    have hd1:i / 4=(i - 4) / 4 + 1:=by omega
    have hm1:i % 4=(i - 4) % 4:=by omega
    rw [hd1,hm1]
    by_cases hlt:(i - 4) / 4 < n <;> simp [hlt]
lemma N9 {n:ℕ} {f g:ℕ->ℕ} (hf:∀ j < n,f j < 16) (hg:∀ j < n,g j < 16):pk n f&&&pk n g=pk n (fun j=>f j&&&g j):=by
 apply eq_of_testBit_eq;intro i
 rw [testBit_and,e6 hf,e6 hg,e6 (fun j hj=>lt_of_le_of_lt Nat.and_le_left (hf j hj))]
 split_ifs <;> simp
lemma I9 {k:ℕ} (hk:k < 4) (h:(8:ℕ).testBit k=true):k=3:=by
 have:∀ j:Fin 4,(8:ℕ).testBit j.val=true->j.val=3:=by decide
 exact this ⟨k,hk⟩ h
lemma x9 {n:ℕ} {f:ℕ->ℕ} (hf:∀ j < n,f j < 16):(pk n f&&&pk n (fun _=>8)=pk n (fun _=>8)) ↔ ∀ j < n,8 ≤ f j:=by
 rw [N9 hf (fun _ _=>by omega)]
 constructor
 · intro h j hj
   have hb:=congrArg (fun x=>x.testBit (4 * j + 3)) h
   rw [e6 (fun k hk=>lt_of_le_of_lt Nat.and_le_left (hf k hk)),
    e6 (fun _ _=>by omega)] at hb
   have hd:(4 * j + 3) / 4=j:=by omega
   have hm:(4 * j + 3) % 4=3:=by omega
   rw [hd,hm,ite_eq_left hj,ite_eq_left hj] at hb
   simp only [testBit_and] at hb
   have h8:(8:ℕ).testBit 3=true:=by decide
   rw [h8,Bool.and_true] at hb
   have hlt:=hf j hj
   have hdiv:(f j) / 8 % 2=1:=by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
   omega
 · intro h
   apply eq_of_testBit_eq;intro i
   rw [e6 (fun k hk=>lt_of_le_of_lt Nat.and_le_left (hf k hk)),
    e6 (fun _ _=>by omega)]
   split_ifs with hi
   · rw [testBit_and]
     have hge:=h (i / 4) hi
     have hlt:=hf (i / 4) hi
     cases hm:(8:ℕ).testBit (i % 4)
     · simp
     · have h3:i % 4=3:=I9 (mod_lt _ (by omega)) hm
       rw [h3,Bool.and_true]
       rw [Nat.testBit_eq_decide_div_mod_eq]
       simp only [decide_eq_true_eq]
       omega
   · rfl
end Packed
structure W where
 tt:ℕ
 aux:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 r:ℕ
structure UF where
 tb:ℕ
 uf:ℕ
structure X where
 w:W
 x:ℕ
 y:ℕ
structure Cm where
 a:List X
 b:List X
structure Shard where
 h1:ℕ
 h2:ℕ
 ph2:ℕ
 h3:ℕ
 ph3:ℕ
noncomputable section FastEval
def st (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def I3 (ra rb:ℕ) (d:Bool):ℕ :=
 selectNat
  (add (add (mul rb 32) (mul ra 2)) (selectNat 0 1 d))
  (add (add (mul ra 32) (mul rb 2)) (selectNat 0 1 d))
  (ble ra rb)
def hb (H k:ℕ):Bool:=Nat.beq (land (Nat.shiftRight H k) 1) 1
def o7 (tb:ℕ) (v:List W) (z1 z2:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool) k
  (fun w _ ih z1 z2 =>
   selectBool
    (st (lor z2 (land z1 w.aux)) fun z2' =>
     st (lor z1 w.aux) fun z1' =>
     ih z1' z2')
    (ih z1 z2)
    (Nat.beq (land w.tt tb) 0))
  v z1 z2
def i6 (fm:ℕ) (tBits:List ℕ) (v:List W) (acc:List UF) (k:List UF->Bool):Bool :=
 @List.rec _ (fun _=>List UF->Bool) k
  (fun tb _ ih acc =>
   o7 tb v 0 0 fun z1 z2 =>
    selectBool
     false
     (st (xor fm z2) fun uf =>
      selectBool
       (ih (⟨tb,uf⟩::acc))
       (ih acc)
       (Nat.beq uf 0))
     (Nat.beq z1 fm))
  tBits acc
def l6 (tt aux:ℕ) (ufs:List UF) (x y:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool) k
  (fun u _ ih x y =>
   selectBool
    (st (land u.uf aux) fun uniq =>
     selectBool
      (st (lor x u.tb) fun x'=>st (lor y uniq) fun y'=>ih x' y')
      (ih x y)
      (Nat.beq uniq 0))
    (ih x y)
    (Nat.beq (land tt u.tb) 0))
  ufs x y
def B3 (ufs:List UF) (v:List W) (k:List X->Bool):Bool :=
 @List.rec _ (fun _=>(List X->Bool)->Bool)
  (fun k=>k [])
  (fun w _ ih k =>
   l6 w.tt w.aux ufs 0 0 fun x y =>
    ih fun rest=>k (⟨w,x,y⟩::rest))
  v k
def N4 (_mode:Bool) (dom:ℕ) (bits:List ℕ) (v:List W) (k:List X->Bool):Bool :=
 i6 dom bits v [] (fun ufs=>B3 ufs v k)
def stA {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
structure P2 where
 f1:ℕ
 f2:ℕ
def F2 (fm tb:ℕ) (v:List W):ℕ->ℕ->P2 :=
 @List.rec _ (fun _=>ℕ->ℕ->P2) P2.mk
  (fun w _ ih z1 z2 =>
   @Bool.rec (fun _=>P2)
    (stA (lor z2 (land z1 w.aux)) fun z2' =>
     @Bool.rec (fun _=>P2)
      (stA (lor z1 w.aux) fun z1'=>ih z1' z2')
      ⟨fm,fm⟩
      (Nat.beq z2' fm))
    (ih z1 z2)
    (Nat.beq (land w.tt tb) 0))
  v
def r5 (fm:ℕ) (tBits:List ℕ) (v:List W):List UF->Option (List UF) :=
 @List.rec _ (fun _=>List UF->Option (List UF)) some
  (fun tb _ ih acc =>
   P2.rec (motive:=fun _=>Option (List UF)) (fun z1 z2 =>
    @Bool.rec (fun _=>Option (List UF))
     none
     (stA (xor fm z2) fun uf =>
      @Bool.rec (fun _=>Option (List UF))
       (ih (⟨tb,uf⟩::acc))
       (ih acc)
       (Nat.beq uf 0))
     (Nat.beq z1 fm))
    (F2 fm tb v 0 0))
  tBits
def u8 (tt aux:ℕ) (ufs:List UF):ℕ->ℕ->P2 :=
 @List.rec _ (fun _=>ℕ->ℕ->P2) P2.mk
  (fun u _ ih x y =>
   @Bool.rec (fun _=>P2)
    (stA (land u.uf aux) fun uniq =>
     @Bool.rec (fun _=>P2)
      (stA (lor x u.tb) fun x'=>stA (lor y uniq) fun y'=>ih x' y')
      (ih x y)
      (Nat.beq uniq 0))
    (ih x y)
    (Nat.beq (land tt u.tb) 0))
  ufs
def O6 (ufs:List UF) (v:List W):List X :=
 @List.rec _ (fun _=>List X) []
  (fun w _ ih =>
   P2.rec (motive:=fun _=>List X) (fun x y=>⟨w,x,y⟩::ih)
    (u8 w.tt w.aux ufs 0 0))
  v
def i7 (_mode:Bool) (dom:ℕ) (bits:List ℕ) (v:List W) (k:List X->Bool):Bool :=
 Option.rec (motive:=fun _=>Bool) false (fun ufs=>k (O6 ufs v)) (r5 dom bits v [])
def j8 (a b:X):Bool :=
 selectBool
  (selectBool true false (Nat.beq (land a.y b.y) 0))
  false
  (Nat.beq (land a.x b.x) 0)
def g3 (f:X) (m:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun e _ ih=>selectBool ih true (j8 f e)) m
def b4 (x y:List X):List X :=
 @List.rec _ (fun _=>List X) y (fun e _ ih=>e::ih) x
def D8 (k:List Cm->Bool) (f:X) (cs:List Cm):List X->List X->List Cm->Bool :=
 @List.rec _ (fun _=>List X->List X->List Cm->Bool) (fun S O R=>k (⟨S,O⟩::R))
  (fun c _ ih S O R=>selectBool
   (selectBool (ih S O (c::R)) (ih (b4 c.a S) (b4 c.b O) R) (g3 f c.b))
   (selectBool (ih (b4 c.b S) (b4 c.a O) R) false (g3 f c.b)) (g3 f c.a)) cs
def b5 (tb:ℕ) (cov:List X):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun e _ ih=>selectNat (lor e.w.aux ih) ih (Nat.beq (land e.w.tt tb) 0))
  cov
def e7 (bits:List ℕ) (Xm Ym:ℕ) (cov:List X):Bool :=
 selectBool
  (@List.rec _ (fun _=>Bool) true
   (fun tb _ ih =>
    selectBool
     (selectBool false ih (Nat.beq (land Ym (b5 tb cov)) Ym))
     ih
     (Nat.beq (land Xm tb) 0))
   bits)
  true (Nat.beq Xm 0)
def Q0 (l:List X):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun e _ ih=>lor e.x ih) l
def P8 (l:List X):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun e _ ih=>lor e.y ih) l
def d7 (a:ℕ) (xs:List X):List X×List X :=
 @List.rec _ (fun _=>List X×List X) ([],[])
  (fun e _ ih=>@Bool.rec (fun _=>List X×List X) (ih.1,e::ih.2) (e::ih.1,ih.2) (Nat.beq e.w.tt a)) xs
def d4 (a b:ℕ) (xs:List X):List X×List X :=
 @List.rec _ (fun _=>List X×List X) ([],[])
  (fun e _ ih =>
   @Bool.rec (fun _=>List X×List X)
    (@Bool.rec (fun _=>List X×List X) (ih.1,e::ih.2) (e::ih.1,ih.2) (Nat.beq e.w.tt b))
    (e::ih.1,ih.2) (Nat.beq e.w.tt a)) xs
def M3 (bits:List ℕ) (cov:List X) (Xh Yh:ℕ) (freeM def0:List X):List X×List X×Bool :=
 @List.rec _ (fun _=>List X->List X->Bool->List X×List X×Bool)
  (fun fr d0 ch=>(fr,d0,ch))
  (fun e _ ih fr d0 ch =>
   @Bool.rec (fun _=>List X×List X×Bool)
    (@Bool.rec (fun _=>List X×List X×Bool)
     (ih fr (e::d0) true)
     (ih (e::fr) d0 ch)
     (e7 bits (lor Xh e.x) (lor Yh e.y) cov))
    (ih (e::fr) d0 ch)
    (Nat.beq e.x 0))
  freeM [] def0 false
def r9 (ett wx wy:ℕ) (def0:List X) (cand:ℕ):ℕ :=
 @List.rec _ (fun _=>ℕ->ℕ) (fun c=>c)
  (fun u _ ih c =>
   selectNat
    (selectNat
     (selectNat
      (selectNat
       (selectNat
        0
        (stA (xor c (land c u.y)) fun c'=>ih c')
        (Nat.beq (land u.y wy) 0))
       (ih c)
       (Nat.beq (land u.x wx) 0))
      (ih c)
      (Nat.beq u.x 0))
     (ih c)
     (Nat.beq u.w.tt ett))
    0
    (Nat.beq c 0))
  def0 cand
def g4 (tb:ℕ) (def0 poss0:List X) (uncov:ℕ):ℕ :=
 @List.rec _ (fun _=>ℕ->ℕ) (fun r=>r)
  (fun e _ ih r =>
   selectNat
    (selectNat
     (stA (land r e.w.aux) fun cand =>
      selectNat
       (stA (r9 e.w.tt (lor e.x tb) e.y def0 cand) fun okf =>
        stA (xor r (land r okf)) fun r'=>ih r')
       (ih r)
       (Nat.beq cand 0))
     (ih r)
     (Nat.beq (land e.w.tt tb) 0))
    0
    (Nat.beq r 0))
  poss0 uncov
def i5 (dom:ℕ) (prom def0 poss0 possHi covAll:List X) (hasHi:Bool) (allBits:List ℕ) :
 List ℕ->ℕ->ℕ->Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool)
  (fun Xh Yh=>selectBool true (e7 allBits Xh Yh covAll) hasHi)
  (fun tb _ ih Xh Yh =>
   stA (xor dom (land dom (b5 tb prom))) fun rem =>
    selectBool
     (stA (g4 tb def0 poss0 rem) fun mustHi =>
      selectBool
       (selectBool false
        (stA (b5 tb possHi) fun hiCov =>
         selectBool false
          (stA (lor Xh tb) fun Xh'=>stA (lor Yh mustHi) fun Yh'=>ih Xh' Yh')
          (Nat.beq (land mustHi hiCov) mustHi))
        hasHi)
       (ih Xh Yh)
       (Nat.beq mustHi 0))
     (ih Xh Yh)
     (Nat.beq rem 0))
def x6 (dom:ℕ) (bits:List ℕ) (prom sHi fr d0:List X) (ch:Bool) (Xh Yh:ℕ):Bool :=
 (fun pHi=>(fun cov1 =>
  selectBool
   (i5 dom prom d0 (b4 d0 fr) pHi cov1 true bits bits Xh Yh)
   (selectBool false
    (i5 dom prom d0 (b4 d0 fr) pHi cov1 true bits bits Xh Yh)
    (e7 bits Xh Yh cov1))
   ch) (b4 prom pHi)) (b4 sHi fr)
def y9 (dom:ℕ) (bits:List ℕ) (prom def0 sHi freeM:List X) (Xh Yh:ℕ) (cov0:List X):Bool :=
 selectBool false
  (let r:=M3 bits cov0 Xh Yh freeM def0
   x6 dom bits prom sHi r.1 r.2.1 r.2.2 Xh Yh)
  (e7 bits Xh Yh cov0)
def f4 (dom:ℕ) (bits:List ℕ) (prom def0 sHi freeM:List X) (Xh Yh:ℕ) (hasHi:Bool):Bool :=
 selectBool
  (i5 dom prom def0 def0 [] [] false bits bits 0 0)
  (y9 dom bits prom def0 sHi freeM Xh Yh (b4 prom (b4 sHi freeM)))
  hasHi
def y8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom def0:List X):Bool :=
 selectBool (f4 dom bits prom def0 [] [] 0 0 false) true mode
def c5 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom freeM:List X) (nt:List Cm) :
 ℕ->ℕ->List X->List X->Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->List X->List X->Bool)
  (fun x1 y1 sHi d0 =>
   selectBool
    (f4 dom bits prom d0 sHi freeM x1 y1 true)
    true
    mode)
  (fun c _ ih =>
   stA (Q0 c.a) fun xa=>stA (P8 c.a) fun ya =>
   stA (Q0 c.b) fun xb=>stA (P8 c.b) fun yb =>
   fun x1 y1 sHi d0 =>
    selectBool
     (stA (lor x1 xb) fun x1'=>stA (lor y1 yb) fun y1'=>ih x1' y1' (b4 c.b sHi) (b4 c.a d0))
     true
     (stA (lor x1 xa) fun x1'=>stA (lor y1 ya) fun y1'=>ih x1' y1' (b4 c.a sHi) (b4 c.b d0)))
  nt
def e5 (xs:List X):List X :=
 @List.rec _ (fun _=>List X) []
  (fun e _ ih=>@Bool.rec (fun _=>List X) ih (e::ih) (Nat.beq e.x 0)) xs
def A9 (cs:List Cm) (free:List X) (nt:List Cm):(List X×List Cm) :=
 @List.rec _ (fun _=>List X->List Cm->List X×List Cm) Prod.mk
  (fun c _ ih free nt =>
   @List.rec _ (fun _=>List X×List Cm)
    (ih (b4 c.a free) nt)
    (fun _ _ _=>ih free (c::nt))
    c.b)
  cs free nt
def u0 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom rem:List X):List X->List Cm->Bool :=
 @List.rec _ (fun _=>List Cm->Bool)
  (fun cs =>
   let pr:=A9 cs (e5 rem) []
   @List.rec _ (fun _=>Bool) true
    (fun _ _ _=>c5 mode dom bits prom pr.1 pr.2 0 0 [] [])
    pr.2)
  (fun f _ ih cs =>
   selectBool
    (D8 ih f cs [f] [] [])
    (ih cs)
    (Nat.beq f.x 0))
def c9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool :=
 selectBool
  (let pr:=d7 a xs;f4 dom bits pr.1 pr.2 [] [] 0 0 false) true mode
def k4 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool :=
 selectBool
  (let pr:=d4 a c' xs;f4 dom bits pr.1 pr.2 [] [] 0 0 false) true mode
def c8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool :=
 let pr:=d7 a xs;u0 mode dom bits pr.1 pr.2 pr.2 []
def j9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool :=
 let pr:=d4 a c' xs;u0 mode dom bits pr.1 pr.2 pr.2 []
def e4 (a c:ℕ) (xs:List X):List X->Bool :=
 @List.rec _ (fun _=>List X->Bool) (fun _=>true)
  (fun f _ ih m =>
   @Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) (ih (f::m)) false (g3 f m))
      (ih m) (Nat.beq f.x 0))
     (ih m) (Nat.beq f.w.tt c))
    (ih m) (Nat.beq f.w.tt a))
  xs
def b8 (v1 v2 t:ℕ):Bool := true
def conflictSeen : List X → List X → Bool
  | [], _ => false
  | f :: tl, seen => bif f.x == 0 then conflictSeen tl seen else g3 f seen || conflictSeen tl (f :: seen)
def v0 (mode:Bool) (dom:ℕ) (bits:List ℕ) (e n:ℕ) (xs:List X) (F:ℕ->ℕ->ℕ->Bool):Bool :=
 if n=e then (!conflictSeen xs [] && y8 mode dom bits [] xs) && F 0 1 1 else F 0 1 1
def r6 (ttT ttF:ℕ) (v:List W):Bool :=
 @List.rec _ (fun _=>Bool) false
  (fun w _ ih =>
   selectBool ih
    (selectBool ih true
     (Nat.beq (land ttF w.aux) ttF))
    (Nat.beq (land ttT w.tt) ttT))
  v
def V9 (ls a b s:ℕ):Bool :=
 selectBool
  (selectBool
   (selectBool
    (selectBool true false (ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def rm (x y:ℕ) (v:List W):(List W->Bool)->Bool :=
 @List.rec _ (fun _=>(List W->Bool)->Bool) (fun h=>h [])
  (fun w _ ih h=>selectBool (selectBool (ih (fun r=>h (w::r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 @List.rec _ (fun _=>(List W->Bool)->Bool) (fun h=>h [o])
  (fun w t ih h=>selectBool (ih (fun r=>h (w::r))) (selectBool (h (o::w::t)) false (Nat.beq o.tt w.tt)) (ble w.tt o.tt)) v
def M9 (f:ℕ->List W->Bool) (g:ℕ) (mk:(List W->Bool)->Bool) (z:ℕ):Bool :=
 selectBool false (st z (fun z=>mk (f z))) (Nat.beq (land z g) g)
def G9 (f:ℕ->List W->Bool) (g:ℕ) (cond:Bool) (mk:(List W->Bool)->Bool) (z:ℕ):Bool :=
 selectBool false (selectBool false (st z (fun z=>mk (f z))) cond) (Nat.beq (land z g) g)
def c6 (mode:Bool) (dom tt:ℕ):ℕ :=
 selectNat (xor dom (land tt dom)) (land tt dom) mode
def put (tt aux x y w:ℕ) (v:List W) (h:List W->Bool):Bool :=
 st x fun x1=>st y fun y1=>ins ⟨tt,aux,x1,y1,w,0⟩ v h
def W8 (c:Bool->((List W->Bool)->Bool)->ℕ->Bool) (mode:Bool) (dom:ℕ) (bits:List ℕ) (e n v1 v2 z x y a c':ℕ) (oa oc:Bool) (xs:List X) (mk:(List W->Bool)->Bool):Bool :=
 selectBool
  (selectBool
   (selectBool false
    (c (selectBool
     (selectBool true (j9 mode dom bits a c' xs) (Nat.beq (add n 2) e))
     (Bool.and (e4 a c' xs []) (k4 mode dom bits a c' xs))
     (Nat.beq (Nat.succ n) e))
     mk (Nat.sub (Nat.sub z x) y))
    (ble (Nat.succ n) e))
   true
   (selectBool false
    (selectBool
     (selectBool false
      (c (selectBool
       (selectBool true (c8 mode dom bits c' xs) (Nat.beq (Nat.succ n) e))
       (Bool.and (b8 v1 v2 c') (c9 mode dom bits c' xs))
       (Nat.beq n e))
       (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) oa)
     true
     (selectBool false
      (c (selectBool
       (selectBool true (c8 mode dom bits a xs) (Nat.beq (Nat.succ n) e))
       (Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs))
       (Nat.beq n e))
       (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) oc))
    (ble n e)))
  true
  (selectBool false (selectBool false (c true (fun h=>mk (fun r=>rm a c' r h)) z) oc) oa)
def Y0 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (f:ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 st tt fun tt =>
  selectBool
   (selectBool
    (st (lor x y) fun wxy =>
     st (Nat.sub (add z (land a.c c.c)) wxy) fun z' =>
      selectBool false
       (st (land tt tm) fun ttT =>
        selectBool
         (st (xor fm (land tt fm)) fun ttF =>
          selectBool
           (selectBool
            (W8 (G9 f g) mode dom bits e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put tt ttF x y wxy v))
            false (r6 ttT ttF v))
           false (Nat.beq ttF 0))
         false (Nat.beq ttT 0))
       (Nat.beq (land z' g) g))
    false (Nat.beq tt c.tt))
   false (Nat.beq tt a.tt)
def W7 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 st tt fun tt =>
  selectBool false
   (selectBool
    (selectBool
     (st (lor x y) fun wxy =>
      st (Nat.sub (add z (land a.c c.c)) wxy) fun z' =>
       selectBool false
        (st (land tt tm) fun ttT =>
         selectBool
          (st (xor fm (land tt fm)) fun ttF =>
           selectBool
            (selectBool
             (W8 (G9 (f tt) g) mode dom bits e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put tt ttF x y wxy v))
             false (r6 ttT ttF v))
            false (Nat.beq ttF 0))
          false (Nat.beq ttT 0))
        (Nat.beq (land z' g) g))
     false (Nat.beq tt c.tt))
    false (Nat.beq tt a.tt))
   (V9 ls a.tt c.tt tt)
def f0 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 selectBool false (selectBool false (h a c true true tt x y) oc) oa
def f1 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 selectBool (selectBool false (h a c false true tt x y) oc) (h a c true oc tt x y) oa
def f2 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 h a c oa oc tt x y
def T2 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  selectBool
   (h a c (Nat.beq (land ya c.tt) 0) (Nat.beq (land yc a.tt) 0) (lor a.tt c.tt) (land a.a c.a) (lor a.b c.b))
   true
   (h a c (Nat.beq (land xa c.tt) xa) (Nat.beq (land xc a.tt) xc) (land a.tt c.tt) (lor a.a c.a) (land a.b c.b))) cx) ax
def I2 (lb:ℕ) (h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  selectBool
   (st (I3 a.r c.r true) fun gk =>
    selectBool false
     (h (Nat.succ gk) a c (Nat.beq (land ya c.tt) 0) (Nat.beq (land yc a.tt) 0) (lor a.tt c.tt) (land a.a c.a) (lor a.b c.b))
     (ble lb gk))
   true
   (st (I3 a.r c.r false) fun gk =>
    selectBool false
     (h (Nat.succ gk) a c (Nat.beq (land xa c.tt) xa) (Nat.beq (land xc a.tt) xc) (land a.tt c.tt) (lor a.a c.a) (land a.b c.b))
     (ble lb gk))) cx) ax
def C9 (lb H:ℕ) (h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  selectBool
   (st (I3 a.r c.r true) fun gk =>
    selectBool false
     (selectBool false
      (h (Nat.succ gk) a c (Nat.beq (land ya c.tt) 0) (Nat.beq (land yc a.tt) 0) (lor a.tt c.tt) (land a.a c.a) (lor a.b c.b))
      (hb H gk))
     (ble lb gk))
   true
   (st (I3 a.r c.r false) fun gk =>
    selectBool false
     (selectBool false
      (h (Nat.succ gk) a c (Nat.beq (land xa c.tt) xa) (Nat.beq (land xc a.tt) xc) (land a.tt c.tt) (lor a.a c.a) (land a.b c.b))
      (hb H gk))
     (ble lb gk))) cx) ax
def K8 (p:X->Bool) (xs:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun c _ jh=>selectBool jh true (p c)) xs
def F5 (h:X->X->Bool) (xs:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun a r ih=>selectBool ih true (K8 (h a) r)) xs
def fr (xs:List X):List X :=
 @List.rec _ (fun _=>List X) [] (fun a _ ih=>@Bool.rec (fun _=>List X) ih (a::ih) (Nat.beq a.w.r 0)) xs
def fs (xs:List X):List X :=
 @List.rec _ (fun _=>List X) [] (fun a _ ih=>@Bool.rec (fun _=>List X) (a::ih) ih (Nat.beq a.w.r 0)) xs
def C8 (h:X->X->Bool) (xs:List X):Bool :=
 (fun r=>selectBool ((fun s=>K8 (fun a=>K8 (h a) s) r) (fs xs)) true (F5 h r)) (fr xs)
def y0 (h:X->X->Bool) (xs:List X):Bool:=F5 h (fs xs)
def t3 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls0:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>selectBool (C8 (T2 (f0 h)) xs)
  (selectBool (C8 (T2 (f1 h)) xs) (C8 (T2 (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
 (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs)
def M1 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>selectBool (y0 (I2 lb (fun nl=>f0 (h nl))) xs)
  (selectBool (y0 (I2 lb (fun nl=>f1 (h nl))) xs) (y0 (I2 lb (fun nl=>f2 (h nl))) xs) (ble (Nat.succ n) e)) (ble n e))
 (fun nl=>Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs)
def o6 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb H:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>selectBool (y0 (C9 lb H (fun nl=>f0 (h nl))) xs)
  (selectBool (y0 (C9 lb H (fun nl=>f1 (h nl))) xs) (y0 (C9 lb H (fun nl=>f2 (h nl))) xs) (ble (Nat.succ n) e)) (ble n e))
 (fun nl=>Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs)
def E2 (v:List W):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) v
class LiveCut where
 blocked : ℕ→ℕ→ℕ→List W→Bool
 sound : ∀ {m tm fm k v},fm=m^^^tm → blocked tm fm k v=true → ¬ Sol Z0 m tm k {x | ∃ w∈v,w.tt=x}
instance (priority := low) : LiveCut where
 blocked := fun _ _ _ _=>false
 sound := by intros; contradiction
variable [guard : LiveCut]
def withFrontier (mode:Bool) (dom:ℕ) (bits:List ℕ) (k:ℕ) (v:List W)
    (next:ℕ->ℕ->ℕ->ℕ->ℕ->List X->Bool):Bool :=
 st (E2 v) fun n => selectBool
  (i7 mode dom bits v fun xs =>
   v0 mode dom bits (k+1) n xs fun y v1 v2 =>
    st (k-1) fun k1 => st (k-y) fun e => next k1 e n v1 v2 xs)
  true (ble n 1)
def E1 (mode:Bool) (dom tm fm g:ℕ) (bits:List ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
  (fun _ ih k ls0 z v =>
   if guard.blocked tm fm k v then false else withFrontier mode dom bits k v (fun k1 e n v1 v2 xs =>
   t3 mode dom tm fm bits ls0 (ih k1) g e n v1 v2 z v xs))
  fuel
def A0 (mode:Bool) (dom tm fm g K:ℕ) (bits:List ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
  (fun _ ih k lb z v =>
   if guard.blocked tm fm k v then false else withFrontier mode dom bits k v (fun k1 e n v1 v2 xs =>
   selectBool
         (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
         true
         (M1 mode dom tm fm bits lb (ih k1) g e n v1 v2 z v xs)))
  fuel
def K6 (mode:Bool) (dom tm fm g K H3 ph3:ℕ) (bits:List ℕ) (k lb z:ℕ) (v:List W):Bool :=
 withFrontier mode dom bits k v (fun k1 e n v1 v2 xs =>
   selectBool
       (selectBool false
        (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
        (Nat.beq ph3 1))
       true
       (o6 mode dom tm fm bits lb H3 (A0 mode dom tm fm g K bits K k1) g e n v1 v2 z v xs))
def K7 (mode:Bool) (dom tm fm g K H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (k lb z:ℕ) (v:List W):Bool :=
 withFrontier mode dom bits k v (fun k1 e n v1 v2 xs =>
   selectBool
       (selectBool false
        (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
        (Nat.beq ph2 1))
       true
       (o6 mode dom tm fm bits lb H2
        (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
         (K6 mode dom tm fm g K H3 ph3 bits k1)
         (A0 mode dom tm fm g K bits K k1)
         (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
        g e n v1 v2 z v xs))
def Y4 (mode:Bool) (dom tm fm g K H1 H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (z:ℕ) (v:List W):Bool :=
 withFrontier mode dom bits K v (fun k1 e n v1 v2 xs =>
   o6 mode dom tm fm bits 0 H1 (K7 mode dom tm fm g K H2 ph2 H3 ph3 bits k1) g e n v1 v2 z v xs)
def pL (L:List ℕ):ℕ :=
 @List.rec _ (fun _=>ℕ) 0 (fun d _ ih=>add (Nat.shiftLeft ih 4) d) L
def I5 (b:Bool):ℕ:=selectNat 0 1 b
def f9 (P:List ℕ) (m s k:ℕ):ℕ:=match P with
 | []=>0
 | w::ws=>bif Nat.beq (land w m) s then k else f9 ws m s (k + 1)
def g9 (m s:ℕ):ℕ:=f9 rankP m s 1
def mkW (mode:Bool) (dom:ℕ) (P:List ℕ) (mz tt:ℕ):W :=
 let a:=pL (P.map fun n=>I5 (Nat.beq (land tt n) 0))
 let b:=pL (P.map fun n=>I5 (Nat.beq (land tt n) n))
 ⟨tt,c6 mode dom tt,a,b,lor a b,g9 mz tt⟩
def E6 (o:W) (v:List W):List W :=
 @List.rec _ (fun _=>List W) [o]
  (fun w t ih=>@Bool.rec (fun _=>List W) (w::ih)
   (@Bool.rec (fun _=>List W) (o::w::t) (w::t) (Nat.beq o.tt w.tt))
   (ble w.tt o.tt)) v
def Q5 (mode:Bool) (dom:ℕ) (P:List ℕ) (mz:ℕ) (L:List ℕ):List W :=
 @List.rec _ (fun _=>List W) []
  (fun w _ ih =>
   @Bool.rec (fun _=>List W)
    (@Bool.rec (fun _=>List W) (E6 (mkW mode dom P mz (land w mz)) ih) ih (Nat.beq (land w mz) mz))
    ih (Nat.beq (land w mz) 0)) L
def za2 (L:List ℕ) (k:List ℕ->Bool):Bool :=
 @List.rec _ (fun _=>(List ℕ->Bool)->Bool) (fun k=>k [])
  (fun x _ ih k=>st x fun x=>ih fun r=>k (x::r)) L k
def za0 (v:List W) (k:List W->Bool):Bool :=
 @List.rec _ (fun _=>(List W->Bool)->Bool) (fun k=>k [])
  (fun w _ ih k=>st w.tt fun tt=>st w.aux fun aux=>st w.a fun a=>st w.b fun b=>st w.c fun c=>st w.r fun r=>ih fun rs=>k (⟨tt,aux,a,b,c,r⟩::rs)) v k
def a6 (m:ℕ):List ℕ :=
 (List.range a8).foldr (fun i acc=>if Nat.testBit m i then (1<<<i)::acc else acc) []
def g6 (g K:ℕ) (xs:List X) (n z:ℕ) (h:ℕ->List W->Bool):Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->(ℕ->List W->Bool)->Bool)
  (fun n z h=>selectBool false (h z []) (ble 2 n))
  (fun e _ ih n z h =>
   selectBool
    (selectBool false (ih n z h) (Nat.beq e.x 0))
    (st (Nat.sub z e.w.c) fun z' =>
     selectBool
      (selectBool false (ih n z h) (Nat.beq e.x 0))
      (selectBool
       (selectBool false (ih n z h) (Nat.beq e.x 0))
       true
       (ih (Nat.succ n) z' (fun z0 r=>h z0 (e.w::r))))
      (Nat.beq (land z' g) g))
    (ble (Nat.succ n) (Nat.succ K)))
  xs n z h
def u7 (L:List ℕ) (mz tm:ℕ):Bool :=
 @List.rec _ (fun _=>Bool) false
  (fun w _ ih=>selectBool ih true (Nat.beq (land w mz) tm)) L
def chk (Q:List (ℕ×ℕ)) (mz K H1 H2 ph2 H3 ph3:ℕ):Bool :=
 let tm:=land T mz
 let fm:=xor mz tm
 selectBool
  (selectBool
   (selectBool
    (let tBits:=a6 tm
     let fBits:=a6 fm
     let mode:=false
     let dom:=bif mode then tm else fm
     let bits:=bif mode then fBits else tBits
     let P:=Q.map Prod.fst
     let g:=pL (Q.map fun _=>8)
     let B:=pL (Q.map fun e=>8 + (K - e.2))
     let v:=Q5 mode dom P mz rawP
     za0 v fun v=>za2 bits fun bits=>st dom fun dom=>st tm fun tm=>st fm fun fm=>st g fun g=>st B fun B =>
      i7 mode dom bits v fun xs =>
       g6 g K xs 0 B (fun z acc=>Y4 mode dom tm fm g K H1 H2 ph2 H3 ph3 bits z acc))
    true (u7 rawP mz tm))
   true (Nat.beq tm mz))
  true (Nat.beq tm 0)
end FastEval
variable [guard : LiveCut]
def allKeys:List ℕ :=
 ((List.range MAXR).flatMap fun i =>
  (List.range MAXR).flatMap fun j =>
   if i < j then [gkey (i + 1) (j + 1) false,gkey (i + 1) (j + 1) true] else [])
def symKey (π:ℕ->ℕ) (k:ℕ):ℕ :=
 gkey (π (k / 32)) (π ((k % 32) / 2)) (Nat.beq (k % 2) 1)
def n4 (k1:ℕ) (M:List Shard):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun p _ ih=>selectNat ih
   (selectNat ih (lor p.h2 ih) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
   (hb p.h1 k1)) M
def F9 (k1 k2:ℕ) (M:List Shard):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun p _ ih=>selectNat ih
   (selectNat ih (lor p.h3 ih) (hb p.h2 k2))
   (hb p.h1 k1)) M
def mFullSym (π:ℕ->ℕ) (M:List Shard):Bool :=
 allKeys.all fun k1 =>
  blt (symKey π k1) k1 ||
  M.any (fun p=>hb p.h1 k1 && Nat.beq p.h2 FF && Nat.beq p.ph2 1 && Nat.beq p.h3 FF && Nat.beq p.ph3 1) ||
  (M.any (fun p=>hb p.h1 k1 && Nat.beq p.ph2 1) &&
   st (n4 k1 M) fun u2 =>
    allKeys.all fun k2 =>
     ble k2 k1 ||
     (Nat.beq (symKey π k1) k1 && blt (symKey π k2) k2) ||
     hb u2 k2 ||
     (M.any (fun p=>hb p.h1 k1 && hb p.h2 k2 && Nat.beq p.ph3 1) &&
      st (F9 k1 k2 M) fun u3 =>
       allKeys.all fun k3=>ble k3 k2 || hb u3 k3))
def mFull (M:List Shard):Bool:=mFullSym id M
section Soundness
lemma bR (c e t:Bool):(selectBool e t c:Bool)=bif c then t else e:=by
 cases c <;> rfl
lemma nl (a b:ℕ):land a b=a&&&b:=rfl
lemma d9 (n:ℕ) (f:ℕ->Bool):st n f=f n:=by
 cases n <;> rfl
lemma M6 (ra rb:ℕ) (d:Bool):I3 ra rb d=gkey ra rb d:=by
 cases d <;> unfold I3 gkey <;> cases ble ra rb <;> rfl
lemma B4 (v:List W):E2 v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change Nat.succ (E2 _)=_;rw [ih];rfl
lemma za1 (L:List ℕ):∀ k:List ℕ->Bool,za2 L k=k L:=by
 induction L with
 | nil=>intro k;rfl
 | cons x xs ih=>intro k;change st x (fun x=>za2 xs (fun r=>k (x::r)))=_;rw [d9,ih]
lemma Z9 (v:List W):∀ k:List W->Bool,za0 v k=k v:=by
 induction v with
 | nil=>intro k;rfl
 | cons w ws ih =>
  intro k
  change st w.tt (fun tt=>st w.aux (fun aux=>st w.a (fun a=>st w.b (fun b=>st w.c (fun c=>st w.r (fun r=>za0 ws (fun rs=>k (⟨tt,aux,a,b,c,r⟩::rs))))))))=_
  simp only [d9,ih]
lemma W1 (L:List ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil=>rfl
 | cons d ds ih =>
  change (pL ds<<<4) + d=pk ds.length (fun j=>ds.getD j 0) * 16 + d
  rw [ih,Nat.shiftLeft_eq]
lemma l8 (fm tt f:ℕ):(c6 false fm tt).testBit f=(fm.testBit f && !tt.testBit f):=by
 change (fm^^^(tt&&&fm)).testBit f=_
 simp only [testBit_xor,testBit_and]
 cases fm.testBit f <;> cases tt.testBit f <;> rfl
lemma b9 (i j:ℕ):(1<<<i).testBit j=decide (j=i):=by
 rw [Nat.testBit_shiftLeft]
 by_cases h:i ≤ j
 · simp only [h,decide_true,Bool.true_and]
   cases hj:j - i with
   | zero =>
    have:j=i:=by omega
    subst this;simp
   | succ k =>
    have:j≠i:=by omega
    have h1:(1:ℕ).testBit (k + 1)=false:=Nat.testBit_lt_two_pow (by have:2 ≤ 2 ^ (k + 1):=Nat.le_self_pow (by omega) 2;omega)
    simp [this,h1]
 · have:j≠i:=by omega
   simp [h,this]
lemma d6 (x i:ℕ):Nat.beq (land x (1<<<i)) 0=!x.testBit i:=by
 rw [nl]
 cases h:x.testBit i
 · simp only [Bool.not_false]
   rw [Nat.beq_eq]
   apply eq_of_testBit_eq;intro j
   rw [testBit_and,b9,zero_testBit]
   by_cases hj:j=i
   · subst hj;simp [h]
   · simp [hj]
 · simp only [Bool.not_true]
   rw [eq_false_iff]
   intro he
   have he':=eq_of_beq_eq_true he
   have:=congrArg (fun n=>n.testBit i) he'
   rw [testBit_and,b9,zero_testBit] at this
   simp [h] at this
lemma t5 (m:ℕ) (b:ℕ):b∈a6 m ↔ ∃ i < a8,m.testBit i=true/\b=1<<<i:=by
 have aux:∀ (L:List ℕ) (x:ℕ),x∈L.foldr (fun i acc=>if Nat.testBit m i then (1<<<i)::acc else acc) [] ↔
  ∃ i∈L,m.testBit i=true/\x=1<<<i:=by
  intro L
  induction L with
  | nil=>simp
  | cons a as ih =>
   intro x;simp only [foldr_cons]
   split_ifs with h
   · simp only [mem_cons,ih,exists_eq_or_imp]
     constructor
     · rintro (rfl | ⟨i,hi,hm',rfl⟩)
       · exact inl ⟨h,rfl⟩
       · exact inr ⟨i,hi,hm',rfl⟩
     · rintro (⟨_,rfl⟩ | ⟨i,hi,hm',rfl⟩)
       · exact inl rfl
       · exact inr ⟨i,hi,hm',rfl⟩
   · simp only [ih,mem_cons,exists_eq_or_imp]
     constructor
     · rintro ⟨i,hi,hm',rfl⟩;exact inr ⟨i,hi,hm',rfl⟩
     · rintro (⟨hm',_⟩ | ⟨i,hi,hm',rfl⟩)
       · exact absurd hm' h
       · exact ⟨i,hi,hm',rfl⟩
 rw [a6,aux]
 simp only [List.mem_range]
lemma C4 {m i:ℕ} (hm:m < 2 ^ a8) (h:m.testBit i=true):i < a8:=by
 by_contra hc
 have hge:a8 ≤ i:=by omega
 have:m.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge))
 rw [this] at h;simp at h
def Rep (v:List W) (S:Finset ℕ):Prop :=
 (v.map W.tt).Nodup/\(v.map W.tt).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x∈S ↔ ∃ w∈v,w.tt=x:=by
 rw [← h.2,mem_toFinset,mem_map]
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw [← h.2,List.toFinset_card_of_nodup h.1,length_map]
def w7 (tm fm:ℕ) (S:Finset ℕ) (a:X):Prop :=
 (∀ t,a.x.testBit t=true ↔ ∃ f,TF tm fm t f/\Uq S a.w.tt t f) /\
 (∀ f,a.y.testBit f=true ↔ ∃ t,TF tm fm t f/\Uq S a.w.tt t f)
lemma N5 (fm t:ℕ) (v:List W) (haux:∀ w∈v,w.aux=c6 false fm w.tt) (hnd:(v.map W.tt).Nodup):∀ (z1 z2:ℕ) (k:ℕ->ℕ->Bool),∃ z1' z2',o7 (1<<<t) v z1 z2 k=k z1' z2'/\(∀ f,z1'.testBit f=true ↔ z1.testBit f=true\/(fm.testBit f=true/\∃ w∈v,l9 w.tt t f))/\(∀ f,z2'.testBit f=true ↔ z2.testBit f=true\/(z1.testBit f=true/\fm.testBit f=true/\∃ w∈v,l9 w.tt t f)\/(fm.testBit f=true/\∃ w1∈v,∃ w2∈v,w1.tt≠w2.tt/\l9 w1.tt t f/\l9 w2.tt t f)):=by
 induction v with
 | nil =>
  intro z1 z2 k
  exact ⟨z1,z2,rfl,fun f=>by simp,fun f=>by simp⟩
 | cons w ws ih =>
  intro z1 z2 k
  rw [map_cons,nodup_cons] at hnd
  have haux_w:w.aux=c6 false fm w.tt:=haux w (by simp)
  have haux_ws:∀ u∈ws,u.aux=c6 false fm u.tt:=fun u hu=>haux u (by simp [hu])
  have hstep:o7 (1<<<t) (w::ws) z1 z2 k =
   selectBool
    (st (lor z2 (land z1 w.aux)) fun z2' =>
     st (lor z1 w.aux) fun z1'=>o7 (1<<<t) ws z1' z2' k)
    (o7 (1<<<t) ws z1 z2 k)
    (Nat.beq (land w.tt (1<<<t)) 0):=rfl
  simp only [hstep,bR,d6]
  cases hwt:w.tt.testBit t with
  | false =>
   simp only [Bool.not_false,Bool.cond_true]
   obtain ⟨z1',z2',heq,hz1,hz2⟩:=ih haux_ws hnd.2 z1 z2 k
   refine ⟨z1',z2',heq,fun f=>?_,fun f=>?_⟩
   · rw [hz1];constructor
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact inl h
       · exact inr ⟨hf,u,by simp [hu],hs⟩
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact inl h
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact absurd hs.1 (by simp [hwt])
         · exact inr ⟨hf,u,hu,hs⟩
   · rw [hz2];constructor
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact inl h
       · exact inr (inl ⟨h1,hf,u,by simp [hu],hs⟩)
       · exact inr (inr ⟨hf,u1,by simp [hu1],u2,by simp [hu2],hne,hs1,hs2⟩)
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact inl h
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact absurd hs.1 (by simp [hwt])
         · exact inr (inl ⟨h1,hf,u,hu,hs⟩)
       · rcases List.mem_cons.1 hu1 with rfl | hu1
         · exact absurd hs1.1 (by simp [hwt])
         · rcases List.mem_cons.1 hu2 with rfl | hu2
           · exact absurd hs2.1 (by simp [hwt])
           · exact inr (inr ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
  | true =>
   simp only [Bool.not_true,Bool.cond_false,d9]
   obtain ⟨z1',z2',heq,hz1,hz2⟩:=ih haux_ws hnd.2 (lor z1 w.aux) (lor z2 (land z1 w.aux)) k
   have hwaux:∀ f,w.aux.testBit f=true ↔ fm.testBit f=true/\l9 w.tt t f:=by
    intro f;rw [haux_w,l8];simp [l9,hwt]
   refine ⟨z1',z2',heq,fun f=>?_,fun f=>?_⟩
   · rw [hz1];change (z1|||w.aux).testBit f=true\/_ ↔ _
     rw [testBit_or,or_eq_true,hwaux]
     constructor
     · rintro ((h | ⟨hf,hs⟩) | ⟨hf,u,hu,hs⟩)
       · exact inl h
       · exact inr ⟨hf,w,by simp,hs⟩
       · exact inr ⟨hf,u,by simp [hu],hs⟩
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact inl (inl h)
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact inl (inr ⟨hf,hs⟩)
         · exact inr ⟨hf,u,hu,hs⟩
   · rw [hz2]
     change (z2|||(z1&&&w.aux)).testBit f=true\/((z1|||w.aux).testBit f=true/\_)\/_ ↔ _
     simp only [testBit_or,testBit_and,or_eq_true,and_eq_true,hwaux]
     constructor
     · rintro ((h | ⟨h1,hf,hs⟩) | ⟨(h1 | ⟨hf,hsw⟩),hf',u,hu,hsu⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact inl h
       · exact inr (inl ⟨h1,hf,w,by simp,hs⟩)
       · exact inr (inl ⟨h1,hf',u,by simp [hu],hsu⟩)
       · have hne:w.tt≠u.tt:=fun e=>hnd.1 (List.mem_map.2 ⟨u,hu,e.symm⟩)
         exact inr (inr ⟨hf,w,by simp,u,by simp [hu],hne,hsw,hsu⟩)
       · exact inr (inr ⟨hf,u1,by simp [hu1],u2,by simp [hu2],hne,hs1,hs2⟩)
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact inl (inl h)
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact inl (inr ⟨h1,hf,hs⟩)
         · exact inr (inl ⟨inl h1,hf,u,hu,hs⟩)
       · rcases List.mem_cons.1 hu1 with e1 | hu1'
         · subst e1
           rcases List.mem_cons.1 hu2 with e2 | hu2'
           · subst e2;exact absurd rfl hne
           · exact inr (inl ⟨inr ⟨hf,hs1⟩,hf,u2,hu2',hs2⟩)
         · rcases List.mem_cons.1 hu2 with e2 | hu2'
           · subst e2;exact inr (inl ⟨inr ⟨hf,hs2⟩,hf,u1,hu1',hs1⟩)
           · exact inr (inr ⟨hf,u1,hu1',u2,hu2',hne,hs1,hs2⟩)
def H6 (tm fm:ℕ) (S:Finset ℕ) (Tset:Set ℕ) (ufs:List UF):Prop :=
 (∀ u∈ufs,∃ t,t∈Tset/\tm.testBit t=true/\u.tb=1<<<t /\
  ∀ f,u.uf.testBit f=true ↔ fm.testBit f=true/\∃ w∈S,Uq S w t f) /\
 (∀ t∈Tset,∀ w∈S,∀ f,fm.testBit f=true->Uq S w t f ->
  ∃ u∈ufs,u.tb=1<<<t/\u.uf.testBit f=true)
lemma H0 {tm fm:ℕ} {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 false fm w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f):∀ (tBits:List ℕ) (T0:Set ℕ) (acc:List UF) (k:List UF->Bool),(∀ b∈tBits,∃ t,tm.testBit t=true/\b=1<<<t)->H6 tm fm S T0 acc->∃ ufs,i6 fm tBits v acc k=k ufs/\H6 tm fm S (T0 ∪ {t | (1<<<t)∈tBits}) ufs:=by
 intro tBits
 induction tBits with
 | nil =>
  intro T0 acc k _ hacc
  exact ⟨acc,rfl,by simpa using hacc⟩
 | cons tb rest ih =>
  intro T0 acc k hbits hacc
  obtain ⟨t,ht,rfl⟩:=hbits tb (by simp)
  have hstep:i6 fm ((1<<<t)::rest) v acc k=o7 (1<<<t) v 0 0 (fun z1 z2 =>
   selectBool false
    (st (xor fm z2) fun uf =>
     selectBool
      (i6 fm rest v (⟨1<<<t,uf⟩::acc) k)
      (i6 fm rest v acc k)
      (Nat.beq uf 0))
    (Nat.beq z1 fm)):=rfl
  obtain ⟨z1',z2',hsc,hz1,hz2⟩:=N5 fm t v haux hrep.1 0 0 (fun z1 z2 =>
   selectBool false
    (st (xor fm z2) fun uf =>
     selectBool
      (i6 fm rest v (⟨1<<<t,uf⟩::acc) k)
      (i6 fm rest v acc k)
      (Nat.beq uf 0))
    (Nat.beq z1 fm))
  simp only [hstep,hsc]
  have hz1_eq:z1'=fm:=by
   apply eq_of_testBit_eq;intro f
   cases hf:fm.testBit f
   · cases h:z1'.testBit f
     · rfl
     · have:=(hz1 f).1 h;simp [hf] at this
   · apply (hz1 f).2;right;refine ⟨hf,?_⟩
     obtain ⟨x,hxS,hsep⟩:=hcov t f ⟨ht,hf⟩
     obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hxS
     exact ⟨w,hw,hsep⟩
  have hbeq:Nat.beq z1' fm=true:=hz1_eq▸beq_refl fm
  rw [bR,hbeq,Bool.cond_true,d9,bR]
  set uf:=xor fm z2' with huf
  have huf_bit:∀ f,uf.testBit f=true ↔ fm.testBit f=true/\∃ w∈S,Uq S w t f:=by
   intro f
   have hz2':z2'.testBit f=true ↔ fm.testBit f=true/\∃ w1∈S,∃ w2∈S,w1≠w2/\l9 w1 t f/\l9 w2 t f:=by
    rw [hz2];simp only [zero_testBit,false_eq_true,false_and,false_or]
    constructor
    · rintro ⟨hf,w1,hw1,w2,hw2,hne,hs1,hs2⟩
      exact ⟨hf,w1.tt,hrep.mem.2 ⟨w1,hw1,rfl⟩,w2.tt,hrep.mem.2 ⟨w2,hw2,rfl⟩,hne,hs1,hs2⟩
    · rintro ⟨hf,x1,hx1,x2,hx2,hne,hs1,hs2⟩
      obtain ⟨w1,hw1,rfl⟩:=hrep.mem.1 hx1
      obtain ⟨w2,hw2,rfl⟩:=hrep.mem.1 hx2
      exact ⟨hf,w1,hw1,w2,hw2,hne,hs1,hs2⟩
   change (fm^^^z2').testBit f=true ↔ _
   rw [testBit_xor]
   cases hf:fm.testBit f
   · simp only [Bool.false_xor]
     constructor
     · intro h;exact absurd ((hz2'.1 h).1) (by simp [hf])
     · rintro ⟨h,_⟩;exact absurd h (by simp)
   · simp only [Bool.true_xor,not_eq_true']
     constructor
     · intro h
       refine ⟨trivial,?_⟩
       obtain ⟨w,hwS,hsw⟩:=hcov t f ⟨ht,hf⟩
       refine ⟨w,hwS,hsw,fun x hxS hne hsx=>?_⟩
       have:z2'.testBit f=true:=hz2'.2 ⟨hf,x,hxS,w,hwS,hne,hsx,hsw⟩
       rw [this] at h;simp at h
     · rintro ⟨_,w,hwS,huq⟩
       cases h:z2'.testBit f
       · rfl
       · obtain ⟨_,x1,hx1,x2,hx2,hne,hs1,hs2⟩:=hz2'.1 h
         by_cases e1:x1=w
         · subst e1;exact absurd hs2 (huq.2 x2 hx2 hne.symm)
         · exact absurd hs1 (huq.2 x1 hx1 e1)
  have hrest_bits:∀ b∈rest,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>hbits b (by simp [hb])
  have hunion:(T0 ∪ {t}) ∪ {t' | (1<<<t')∈rest}=T0 ∪ {t' | (1<<<t')∈(1<<<t)::rest}:=by
   ext x;simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,mem_cons]
   have inj_shl:∀ a b,(1<<<a:ℕ)=1<<<b ↔ a=b:=fun a b=>by
    constructor
    · intro he
      have:=congrArg (fun n=>n.testBit a) he
      rw [b9,b9] at this
      simpa using this
    · rintro rfl;rfl
   rw [inj_shl];tauto
  cases h0:Nat.beq uf 0 with
  | true =>
   have huf0:uf=0:=eq_of_beq_eq_true h0
   simp only [Bool.cond_true]
   have hacc':H6 tm fm S (T0 ∪ {t}) acc:=by
    refine ⟨fun u hu=>?_,fun t' ht' w hw f hf huq=>?_⟩
    · obtain ⟨t',ht0,htm',htb,hspec⟩:=hacc.1 u hu
      exact ⟨t',inl ht0,htm',htb,hspec⟩
    · rcases ht' with ht0 | rfl
      · exact hacc.2 t' ht0 w hw f hf huq
      · have:=(huf_bit f).2 ⟨hf,w,hw,huq⟩
        rw [huf0,zero_testBit] at this;simp at this
   obtain ⟨ufs,heq,hok⟩:=ih (T0 ∪ {t}) acc k hrest_bits hacc'
   exact ⟨ufs,heq,hunion▸hok⟩
  | false =>
   simp only [Bool.cond_false]
   have hacc':H6 tm fm S (T0 ∪ {t}) (⟨1<<<t,uf⟩::acc):=by
    refine ⟨fun u hu=>?_,fun t' ht' w hw f hf huq=>?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨t,inr rfl,ht,rfl,huf_bit⟩
      · obtain ⟨t',ht0,htm',htb,hspec⟩:=hacc.1 u hu
        exact ⟨t',inl ht0,htm',htb,hspec⟩
    · rcases ht' with ht0 | rfl
      · obtain ⟨u,hu,htb,hbit⟩:=hacc.2 t' ht0 w hw f hf huq
        exact ⟨u,by simp [hu],htb,hbit⟩
      · exact ⟨⟨1<<<t',uf⟩,List.mem_cons_self,rfl,(huf_bit f).2 ⟨hf,w,hw,huq⟩⟩
   obtain ⟨ufs,heq,hok⟩:=ih (T0 ∪ {t}) (⟨1<<<t,uf⟩::acc) k hrest_bits hacc'
   exact ⟨ufs,heq,hunion▸hok⟩
lemma I7 {tm fm:ℕ} {S:Finset ℕ} {w:W} (_hwS:w.tt∈S) (haux:w.aux=c6 false fm w.tt):∀ (ufs:List UF) (x y:ℕ) (k:ℕ->ℕ->Bool),(∀ u∈ufs,∃ t,tm.testBit t=true/\u.tb=1<<<t/\∀ f,u.uf.testBit f=true ↔ fm.testBit f=true/\∃ z∈S,Uq S z t f)->∃ x' y',l6 w.tt w.aux ufs x y k=k x' y'/\(∀ t,x'.testBit t=true ↔ x.testBit t=true\/∃ u∈ufs,u.tb=1<<<t/\∃ f,u.uf.testBit f=true/\l9 w.tt t f)/\(∀ f,y'.testBit f=true ↔ y.testBit f=true\/∃ u∈ufs,∃ t,u.tb=1<<<t/\u.uf.testBit f=true/\l9 w.tt t f):=by
 intro ufs
 induction ufs with
 | nil =>
  intro x y k _;exact ⟨x,y,rfl,fun t=>by simp,fun f=>by simp⟩
 | cons u us ih =>
  intro x y k hufs
  obtain ⟨tu,htu,hutb,huspec⟩:=hufs u (by simp)
  have hstep:l6 w.tt w.aux (u::us) x y k=selectBool
   (st (land u.uf w.aux) fun uniq =>
    selectBool
     (st (lor x u.tb) fun x'=>st (lor y uniq) fun y'=>l6 w.tt w.aux us x' y' k)
     (l6 w.tt w.aux us x y k)
     (Nat.beq uniq 0))
   (l6 w.tt w.aux us x y k)
   (Nat.beq (land w.tt u.tb) 0):=rfl
  simp only [hstep,bR,hutb,d6]
  have hrest:∀ u'∈us,∃ t,tm.testBit t=true/\u'.tb=1<<<t /\
   ∀ f,u'.uf.testBit f=true ↔ fm.testBit f=true/\∃ z∈S,Uq S z t f:=fun u' hu'=>hufs u' (by simp [hu'])
  have inj_shl:∀ a b,(1<<<a:ℕ)=1<<<b ↔ a=b:=fun a b=>by
   constructor
   · intro he;have:=congrArg (fun n=>n.testBit a) he;rw [b9,b9] at this;simpa using this
   · rintro rfl;rfl
  cases hwt:w.tt.testBit tu with
  | false =>
   simp only [Bool.not_false,Bool.cond_true]
   obtain ⟨x',y',heq,hx,hy⟩:=ih x y k hrest
   refine ⟨x',y',heq,fun t=>?_,fun f=>?_⟩
   · rw [hx];constructor
     · rintro (h | ⟨u',hu',htb',hsep⟩);exacts [inl h,inr ⟨u',by simp [hu'],htb',hsep⟩]
     · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
       · exact inl h
       · rcases List.mem_cons.1 hu' with rfl | hu'
         · rw [hutb,inj_shl] at htb';subst htb';exact absurd hsep.1 (by simp [hwt])
         · exact inr ⟨u',hu',htb',f,huf,hsep⟩
   · rw [hy];constructor
     · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩);exacts [inl h,inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩]
     · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
       · exact inl h
       · rcases List.mem_cons.1 hu' with rfl | hu'
         · rw [hutb,inj_shl] at htb';subst htb';exact absurd hsep.1 (by simp [hwt])
         · exact inr ⟨u',hu',t',htb',huf,hsep⟩
  | true =>
   simp only [Bool.not_true,Bool.cond_false,d9]
   set uniq:=land u.uf w.aux
   have huniq_bit:∀ f,uniq.testBit f=true ↔ u.uf.testBit f=true/\l9 w.tt tu f:=by
    intro f;change (u.uf&&&w.aux).testBit f=true ↔ _
    rw [testBit_and,haux,l8]
    simp only [and_eq_true,not_eq_true',l9,hwt,true_and]
    constructor
    · rintro ⟨h1,_,h3⟩;exact ⟨h1,h3⟩
    · rintro ⟨h1,h3⟩;exact ⟨h1,(huspec f).1 h1 |>.1,h3⟩
   cases h0:Nat.beq uniq 0 with
   | true =>
    have hu0:uniq=0:=eq_of_beq_eq_true h0
    simp only [Bool.cond_true]
    obtain ⟨x',y',heq,hx,hy⟩:=ih x y k hrest
    refine ⟨x',y',heq,fun t=>?_,fun f=>?_⟩
    · rw [hx];constructor
      · rintro (h | ⟨u',hu',htb',hsep⟩);exacts [inl h,inr ⟨u',by simp [hu'],htb',hsep⟩]
      · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
        · exact inl h
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb'
            have:=(huniq_bit f).2 ⟨huf,hsep⟩;rw [hu0,zero_testBit] at this;simp at this
          · exact inr ⟨u',hu',htb',f,huf,hsep⟩
    · rw [hy];constructor
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩);exacts [inl h,inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩]
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact inl h
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb'
            have:=(huniq_bit f).2 ⟨huf,hsep⟩;rw [hu0,zero_testBit] at this;simp at this
          · exact inr ⟨u',hu',t',htb',huf,hsep⟩
   | false =>
    have hne0:uniq≠0:=fun e=>by rw [e,beq_refl] at h0;simp at h0
    have hexF:∃ f,uniq.testBit f=true:=by
     by_contra hc;push Not at hc
     apply hne0;apply eq_of_testBit_eq;intro f
     rw [zero_testBit];cases h:uniq.testBit f
     · rfl
     · exact absurd h (hc f)
    simp only [Bool.cond_false]
    obtain ⟨x',y',heq,hx,hy⟩:=ih (lor x (1<<<tu)) (lor y uniq) k hrest
    refine ⟨x',y',heq,fun t=>?_,fun f=>?_⟩
    · rw [hx];change (x|||(1<<<tu)).testBit t=true\/_ ↔ _
      rw [testBit_or,or_eq_true,b9,decide_eq_true_eq]
      constructor
      · rintro ((h | rfl) | ⟨u',hu',htb',hsep⟩)
        · exact inl h
        · obtain ⟨f,hf⟩:=hexF
          exact inr ⟨u,by simp,hutb,f,(huniq_bit f).1 hf⟩
        · exact inr ⟨u',by simp [hu'],htb',hsep⟩
      · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
        · exact inl (inl h)
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';exact inl (inr htb'.symm)
          · exact inr ⟨u',hu',htb',f,huf,hsep⟩
    · rw [hy];change (y|||uniq).testBit f=true\/_ ↔ _
      rw [testBit_or,or_eq_true,huniq_bit]
      constructor
      · rintro ((h | ⟨huf,hsep⟩) | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact inl h
        · exact inr ⟨u,by simp,tu,hutb,huf,hsep⟩
        · exact inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact inl (inl h)
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb';exact inl (inr ⟨huf,hsep⟩)
          · exact inr ⟨u',hu',t',htb',huf,hsep⟩
lemma O5 {tm fm:ℕ} {S:Finset ℕ} {ufs:List UF} (hufs:H6 tm fm S {t | tm.testBit t=true} ufs):∀ (v:List W) (k:List X->Bool),(∀ w∈v,w.tt∈S/\w.aux=c6 false fm w.tt)->∃ xs,B3 ufs v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 intro v
 induction v with
 | nil=>intro k _;exact ⟨[],rfl,rfl,by simp⟩
 | cons w ws ih =>
  intro k hw
  have hw0:=hw w (by simp)
  have hstep:B3 ufs (w::ws) k=l6 w.tt w.aux ufs 0 0 (fun x y=>B3 ufs ws (fun rest=>k (⟨w,x,y⟩::rest))):=rfl
  obtain ⟨x,y,hxy,hx,hy⟩:=I7 hw0.1 hw0.2 ufs 0 0 (fun x y=>B3 ufs ws (fun rest=>k (⟨w,x,y⟩::rest))) (fun u hu=>by
   obtain ⟨t,_,htm,htb,hsp⟩:=hufs.1 u hu;exact ⟨t,htm,htb,hsp⟩)
  simp only [hstep,hxy]
  obtain ⟨rest,hrest,hmap,hok⟩:=ih (fun rest=>k (⟨w,x,y⟩::rest)) (fun u hu=>hw u (by simp [hu]))
  have inj_shl:∀ a b,(1<<<a:ℕ)=1<<<b ↔ a=b:=fun a b=>by
   constructor
   · intro he;have:=congrArg (fun n=>n.testBit a) he;rw [b9,b9] at this;simpa using this
   · rintro rfl;rfl
  have huniq_w:∀ {t f},(∃ z∈S,Uq S z t f)->l9 w.tt t f->Uq S w.tt t f:=by
   rintro t f ⟨z,_,huz⟩ hsw
   by_cases e:w.tt=z
   · exact e▸huz
   · exact absurd hsw (huz.2 w.tt hw0.1 e)
  refine ⟨⟨w,x,y⟩::rest,hrest,by simp [hmap],fun a ha=>?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · constructor
    · intro t;rw [hx];simp only [zero_testBit,false_eq_true,false_or]
      constructor
      · rintro ⟨u,hu,htb,f,huf,hsep⟩
        obtain ⟨t',_,htm',htb',hsp⟩:=hufs.1 u hu
        rw [htb',inj_shl] at htb;subst htb
        obtain ⟨hf,hz⟩:=(hsp f).1 huf
        exact ⟨f,⟨htm',hf⟩,huniq_w hz hsep⟩
      · rintro ⟨f,⟨ht,hf⟩,huq⟩
        obtain ⟨u,hu,htb,huf⟩:=hufs.2 t ht w.tt hw0.1 f hf huq
        exact ⟨u,hu,htb,f,huf,huq.1⟩
    · intro f;rw [hy];simp only [zero_testBit,false_eq_true,false_or]
      constructor
      · rintro ⟨u,hu,t,htb,huf,hsep⟩
        obtain ⟨t',_,htm',htb',hsp⟩:=hufs.1 u hu
        rw [htb',inj_shl] at htb;subst htb
        obtain ⟨hf,hz⟩:=(hsp f).1 huf
        exact ⟨t',⟨htm',hf⟩,huniq_w hz hsep⟩
      · rintro ⟨t,⟨ht,hf⟩,huq⟩
        obtain ⟨u,hu,htb,huf⟩:=hufs.2 t ht w.tt hw0.1 f hf huq
        exact ⟨u,hu,t,htb,huf,huq.1⟩
  · exact hok a ha
lemma K4 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=land T mz) (hfm_eq:fm=xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,N4 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 have htm_lt:tm < 2 ^ a8:=by rw [htm_eq];exact lt_of_le_of_lt and_le_right hmz
 simp only [N4,Bool.cond_false]
 have hbits:∀ b∈a6 tm,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>by
  obtain ⟨t,_,ht,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,ht,rfl⟩
 have hset:∅ ∪ {t | (1<<<t)∈a6 tm}={t | tm.testBit t=true}:=by
  ext t;simp only [Set.empty_union,Set.mem_ofPred_eq,t5 tm]
  constructor
  · rintro ⟨i,_,hi,he⟩
    have:t=i:=by
     have:=congrArg (fun n=>n.testBit t) he
     rw [b9,b9] at this;simpa using this
    exact this▸hi
  · intro ht;exact ⟨t,C4 htm_lt ht,ht,rfl⟩
 have haux':∀ w∈v,w.aux=c6 false fm w.tt:=haux
 obtain ⟨ufs,hbu,hok⟩:=H0 hrep haux' hcov (a6 tm) ∅ [] (fun ufs=>B3 ufs v k) hbits ⟨by simp,by simp⟩
 simp only [hbu];rw [hset] at hok
 exact O5 hok v k fun w hw=>⟨hrep.mem.2 ⟨w,hw,rfl⟩,haux w hw⟩
lemma m5 {α:Type} (n:ℕ) (f:ℕ->α):stA n f=f n:=by cases n <;> rfl
lemma N6 (fm tb:ℕ):∀ (v:List W),(∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true)->∀ (k:ℕ->ℕ->Bool),o7 tb v fm fm k=k fm fm:=by
 intro v
 induction v with
 | nil=>intro _ _;rfl
 | cons w ws ih =>
  intro haux k
  have hws:∀ u∈ws,∀ f,u.aux.testBit f=true->fm.testBit f=true:=fun u hu=>haux u (by simp [hu])
  have hw:∀ f,w.aux.testBit f=true->fm.testBit f=true:=haux w (by simp)
  change selectBool
   (st (lor fm (land fm w.aux)) fun z2' =>
    st (lor fm w.aux) fun z1'=>o7 tb ws z1' z2' k)
   (o7 tb ws fm fm k) (Nat.beq (land w.tt tb) 0)=k fm fm
  cases Nat.beq (land w.tt tb) 0 with
  | true=>exact ih hws k
  | false =>
   simp only [d9]
   have h1:lor fm w.aux=fm:=eq_of_testBit_eq fun f=>by
    change (fm|||w.aux).testBit f=fm.testBit f
    rw [testBit_or];cases h:w.aux.testBit f;simp;simp [hw f h]
   have h2:lor fm (land fm w.aux)=fm:=eq_of_testBit_eq fun f=>by
    change (fm|||(fm&&&w.aux)).testBit f=fm.testBit f
    rw [testBit_or,testBit_and];cases fm.testBit f <;> simp
   rw [h1,h2];exact ih hws k
lemma Q6 (fm tb:ℕ):∀ (v:List W),(∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true)->∀ z1 z2,(∀ f,z1.testBit f=true->fm.testBit f=true)->(∀ f,z2.testBit f=true->z1.testBit f=true)->∃ z1' z2',F2 fm tb v z1 z2=⟨z1',z2'⟩/\∀ k,o7 tb v z1 z2 k=k z1' z2':=by
 intro v
 induction v with
 | nil=>intro _ z1 z2 _ _;exact ⟨z1,z2,rfl,fun _=>rfl⟩
 | cons w ws ih =>
  intro haux z1 z2 h1 h2
  have hw:∀ f,w.aux.testBit f=true->fm.testBit f=true:=haux w (by simp)
  have hws:∀ u∈ws,∀ f,u.aux.testBit f=true->fm.testBit f=true:=fun u hu=>haux u (by simp [hu])
  change ∃ z1' z2',
   @Bool.rec (fun _=>P2)
    (stA (lor z2 (land z1 w.aux)) fun z2' =>
     @Bool.rec (fun _=>P2)
      (stA (lor z1 w.aux) fun z1'=>F2 fm tb ws z1' z2')
      ⟨fm,fm⟩
      (Nat.beq z2' fm))
    (F2 fm tb ws z1 z2) (Nat.beq (land w.tt tb) 0)=⟨z1',z2'⟩/\_
  cases hb:Nat.beq (land w.tt tb) 0 with
  | true =>
   obtain ⟨z1',z2',heq,hk⟩:=ih hws z1 z2 h1 h2
   refine ⟨z1',z2',heq,fun k=>?_⟩
   change selectBool _ (o7 tb ws z1 z2 k) (Nat.beq (land w.tt tb) 0)=_
   rw [hb];exact hk k
  | false =>
   simp only [m5]
   have hz1':∀ f,(lor z1 w.aux).testBit f=true->fm.testBit f=true:=fun f hf=>by
    change (z1|||w.aux).testBit f=true at hf
    rw [testBit_or,or_eq_true] at hf;exact hf.elim (h1 f) (hw f)
   have hz2':∀ f,(lor z2 (land z1 w.aux)).testBit f=true->(lor z1 w.aux).testBit f=true:=fun f hf=>by
    change (z2|||(z1&&&w.aux)).testBit f=true at hf
    change (z1|||w.aux).testBit f=true
    simp only [testBit_or,testBit_and,or_eq_true,and_eq_true] at hf ⊢
    exact hf.elim (fun q=>inl (h2 f q)) (fun q=>inl q.1)
   cases hzeq:Nat.beq (lor z2 (land z1 w.aux)) fm with
   | true =>
    have h2eq:lor z2 (land z1 w.aux)=fm:=eq_of_beq_eq_true hzeq
    have h1eq:lor z1 w.aux=fm:=eq_of_testBit_eq fun f=>by
     cases hf:fm.testBit f
     · cases h':(lor z1 w.aux).testBit f;rfl;exact absurd (hz1' f h') (by simp [hf])
     · exact hz2' f (h2eq.symm▸hf)
    refine ⟨fm,fm,rfl,fun k=>?_⟩
    change selectBool
     (st (lor z2 (land z1 w.aux)) fun z2' =>
      st (lor z1 w.aux) fun z1'=>o7 tb ws z1' z2' k)
     (o7 tb ws z1 z2 k) (Nat.beq (land w.tt tb) 0)=_
    rw [hb];simp only [d9,h1eq,h2eq];exact N6 fm tb ws hws k
   | false =>
    obtain ⟨z1',z2',heq,hk⟩:=ih hws (lor z1 w.aux) (lor z2 (land z1 w.aux)) hz1' hz2'
    refine ⟨z1',z2',heq,fun k=>?_⟩
    change selectBool
     (st (lor z2 (land z1 w.aux)) fun z2' =>
      st (lor z1 w.aux) fun z1'=>o7 tb ws z1' z2' k)
     (o7 tb ws z1 z2 k) (Nat.beq (land w.tt tb) 0)=_
    rw [hb];simp only [d9];exact hk k
lemma I1 (fm:ℕ) (v:List W) (haux:∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true):∀ (tBits:List ℕ) (acc:List UF) (k:List UF->Bool),Option.rec (motive:=fun _=>Bool) false k (r5 fm tBits v acc)=i6 fm tBits v acc k:=by
 intro tBits
 induction tBits with
 | nil=>intro acc k;rfl
 | cons tb rest ih =>
  intro acc k
  obtain ⟨z1',z2',heq,hsc⟩:=Q6 fm tb v haux 0 0 (fun _ h=>by simp at h) (fun _ h=>by simp at h)
  change Option.rec (motive:=fun _=>Bool) false k
   (P2.rec (motive:=fun _=>Option (List UF)) (fun z1 z2 =>
    @Bool.rec (fun _=>Option (List UF))
     none
     (stA (xor fm z2) fun uf =>
      @Bool.rec (fun _=>Option (List UF))
       (r5 fm rest v (⟨tb,uf⟩::acc))
       (r5 fm rest v acc)
       (Nat.beq uf 0))
     (Nat.beq z1 fm))
    (F2 fm tb v 0 0)) =
   o7 tb v 0 0 fun z1 z2 =>
    selectBool
     false
     (st (xor fm z2) fun uf =>
      selectBool
       (i6 fm rest v (⟨tb,uf⟩::acc) k)
       (i6 fm rest v acc k)
       (Nat.beq uf 0))
     (Nat.beq z1 fm)
  rw [heq,hsc];dsimp only
  cases Nat.beq z1' fm with
  | false=>rfl
  | true =>
   simp only [m5,d9]
   cases Nat.beq (xor fm z2') 0 with
   | false=>exact ih (⟨tb,xor fm z2'⟩::acc) k
   | true=>exact ih acc k
lemma K5 (tt aux:ℕ):∀ (ufs:List UF) (x y:ℕ),∃ x' y',u8 tt aux ufs x y=⟨x',y'⟩/\∀ k,l6 tt aux ufs x y k=k x' y':=by
 intro ufs
 induction ufs with
 | nil=>intro x y;exact ⟨x,y,rfl,fun _=>rfl⟩
 | cons u us ih =>
  intro x y
  change ∃ x' y',
   @Bool.rec (fun _=>P2)
    (stA (land u.uf aux) fun uniq =>
     @Bool.rec (fun _=>P2)
      (stA (lor x u.tb) fun x'=>stA (lor y uniq) fun y'=>u8 tt aux us x' y')
      (u8 tt aux us x y)
      (Nat.beq uniq 0))
    (u8 tt aux us x y) (Nat.beq (land tt u.tb) 0)=⟨x',y'⟩/\_
  cases hb:Nat.beq (land tt u.tb) 0 with
  | true =>
   obtain ⟨x',y',heq,hk⟩:=ih x y
   refine ⟨x',y',heq,fun k=>?_⟩
   change selectBool _ (l6 tt aux us x y k) (Nat.beq (land tt u.tb) 0)=_
   rw [hb];exact hk k
  | false =>
   simp only [m5]
   cases hu:Nat.beq (land u.uf aux) 0 with
   | true =>
    obtain ⟨x',y',heq,hk⟩:=ih x y
    refine ⟨x',y',heq,fun k=>?_⟩
    change selectBool
     (st (land u.uf aux) fun uniq =>
      selectBool _ (l6 tt aux us x y k) (Nat.beq uniq 0))
     _ (Nat.beq (land tt u.tb) 0)=_
    rw [hb];simp only [d9,hu];exact hk k
   | false =>
    obtain ⟨x',y',heq,hk⟩:=ih (lor x u.tb) (lor y (land u.uf aux))
    refine ⟨x',y',heq,fun k=>?_⟩
    change selectBool
     (st (land u.uf aux) fun uniq =>
      selectBool
       (st (lor x u.tb) fun x'=>st (lor y uniq) fun y'=>l6 tt aux us x' y' k)
       _ (Nat.beq uniq 0))
     _ (Nat.beq (land tt u.tb) 0)=_
    rw [hb];simp only [d9,hu];exact hk k
lemma T4 (ufs:List UF):∀ (v:List W) (k:List X->Bool),k (O6 ufs v)=B3 ufs v k:=by
 intro v
 induction v with
 | nil=>intro k;rfl
 | cons w ws ih =>
  intro k
  obtain ⟨x',y',heq,hw⟩:=K5 w.tt w.aux ufs 0 0
  change k (P2.rec (motive:=fun _=>List X) (fun x y=>⟨w,x,y⟩::O6 ufs ws)
   (u8 w.tt w.aux ufs 0 0)) =
   l6 w.tt w.aux ufs 0 0 fun x y=>B3 ufs ws fun rest=>k (⟨w,x,y⟩::rest)
  rw [heq,hw]
  exact ih (fun rest=>k (⟨w,x',y'⟩::rest))
lemma j0 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=land T mz) (hfm_eq:fm=xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,i7 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 obtain ⟨xs,heq,hmap,hok⟩:=K4 hmz htm_eq hfm_eq false rfl hrep haux hcov k
 refine ⟨xs,?_,hmap,hok⟩
 rw [← heq]
 simp only [i7,N4,Bool.cond_false]
 have haux_sub:∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true:=fun w hw f hf=>by
  rw [haux w hw,l8] at hf;simp only [Bool.cond_false,and_eq_true] at hf;exact hf.1
 have heq1:=I1 fm v haux_sub (a6 tm) [] (fun ufs=>B3 ufs v k)
 rw [← heq1]
 cases r5 fm (a6 tm) v [] with
 | none=>rfl
 | some ufs=>dsimp only;exact T4 ufs v k
lemma n6 {tm fm:ℕ} {S:Finset ℕ} {a b:X} (ha:w7 tm fm S a) (hb:w7 tm fm S b) (h:j8 a b=true):Ht tm fm S a.w.tt b.w.tt:=by
 unfold j8 at h;rw [bR,bR] at h
 cases hx:Nat.beq (land a.x b.x) 0
 · rw [hx,Bool.cond_false] at h
   cases hy:Nat.beq (land a.y b.y) 0
   · have hnx:a.x&&&b.x≠0:=fun e=>by rw [nl,e,beq_refl] at hx;simp at hx
     have hny:a.y&&&b.y≠0:=fun e=>by rw [nl,e,beq_refl] at hy;simp at hy
     have hexX:∃ t,(a.x&&&b.x).testBit t=true:=by
      by_contra hc;push Not at hc;apply hnx;apply eq_of_testBit_eq;intro t
      rw [zero_testBit];cases h':(a.x&&&b.x).testBit t
      · rfl
      · exact absurd h' (hc t)
     have hexY:∃ f,(a.y&&&b.y).testBit f=true:=by
      by_contra hc;push Not at hc;apply hny;apply eq_of_testBit_eq;intro f
      rw [zero_testBit];cases h':(a.y&&&b.y).testBit f
      · rfl
      · exact absurd h' (hc f)
     obtain ⟨t,ht⟩:=hexX;rw [testBit_and,and_eq_true] at ht
     obtain ⟨f1,tf1,u1⟩:=(ha.1 t).1 ht.1
     obtain ⟨f2,tf2,u2⟩:=(hb.1 t).1 ht.2
     obtain ⟨f,hf⟩:=hexY;rw [testBit_and,and_eq_true] at hf
     obtain ⟨t1,tf3,u3⟩:=(ha.2 f).1 hf.1
     obtain ⟨t2,tf4,u4⟩:=(hb.2 f).1 hf.2
     exact ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f,t1,t2,tf3,tf4,u3,u4⟩⟩
   · rw [hy] at h;simp at h
 · rw [hx] at h;simp at h
lemma l4 (a b:X):j8 a b=j8 b a:=by
 unfold j8;simp only [nl,Nat.and_comm]
lemma M4 {tm fm:ℕ} {S:Finset ℕ} {a:X} (ha:w7 tm fm S a) (hne:a.x≠0):j8 a a=true:=by
 have hexX:∃ t,a.x.testBit t=true:=by
  by_contra hc;push Not at hc;apply hne;apply eq_of_testBit_eq;intro t
  rw [zero_testBit];cases h:a.x.testBit t
  · rfl
  · exact absurd h (hc t)
 obtain ⟨t,ht⟩:=hexX
 obtain ⟨f,tf,hu⟩:=(ha.1 t).1 ht
 have hf:a.y.testBit f=true:=(ha.2 f).2 ⟨t,tf,hu⟩
 have hny:a.y≠0:=fun e=>by rw [e,zero_testBit] at hf;simp at hf
 have hx0:Nat.beq (land a.x a.x) 0=false:=by
  cases h:Nat.beq (land a.x a.x) 0
  · rfl
  · have:=eq_of_beq_eq_true h;change a.x&&&a.x=0 at this;rw [Nat.and_self] at this;exact absurd this hne
 have hy0:Nat.beq (land a.y a.y) 0=false:=by
  cases h:Nat.beq (land a.y a.y) 0
  · rfl
  · have:=eq_of_beq_eq_true h;change a.y&&&a.y=0 at this;rw [Nat.and_self] at this;exact absurd this hny
 unfold j8;rw [bR,bR,hx0,hy0];rfl
lemma j7 {f:X} {m:List X}:g3 f m=true ↔ ∃ e∈m,j8 f e=true:=by
 induction m with
 | nil=>simp [g3]
 | cons e m ih =>
  change (selectBool (g3 f m) true (j8 f e))=true ↔ _
  rw [bR]
  cases h:j8 f e <;> simp [ih,h]
theorem conflictSeen_false {xs seen : List X}
    (hp : xs.Pairwise fun a b => j8 b a = false)
    (hm : ∀ a ∈ xs, ∀ b ∈ seen, j8 a b = false) : conflictSeen xs seen = false := by
  induction xs generalizing seen with
  | nil => rfl
  | cons f tl ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hp
    have hg : g3 f seen = false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨b, hb, hh⟩ := j7.mp h
      simp [hm f (by simp) b hb] at hh
    cases h : f.x == 0 <;> simp only [conflictSeen, h, cond, hg, Bool.false_or] <;>
      apply ih ht <;> grind

lemma a7 {x y:List X} {e:X}:e∈b4 x y ↔ e∈x\/e∈y:=by
 induction x with
 | nil=>simp [b4]
 | cons a x ih=>change e∈a::b4 x y ↔ _;simp only [mem_cons,ih,or_assoc]
lemma k9 {α β:Type} {f:α->β} {L:List α} (h:(L.map f).Nodup):∀ a∈L,∀ b∈L,f a=f b->a=b:=by
 induction L with
 | nil=>simp
 | cons x xs ih =>
  rw [map_cons,nodup_cons] at h
  intro a ha b hb he
  rcases List.mem_cons.1 ha with rfl | ha'
  · rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exfalso;exact h.1 (List.mem_map.2 ⟨b,hb',he.symm⟩)
  · rcases List.mem_cons.1 hb with rfl | hb'
    · exfalso;exact h.1 (List.mem_map.2 ⟨a,ha',he⟩)
    · exact ih h.2 a ha' b hb' he
lemma w6 {x y:List X} (hx:x.Nodup) (hy:y.Nodup) (hd:∀ e∈x,e∉y):(b4 x y).Nodup:=by
 induction x with
 | nil=>exact hy
 | cons a x ih =>
  rw [nodup_cons] at hx
  change (a::b4 x y).Nodup
  rw [nodup_cons]
  refine ⟨fun hmem=>?_,ih hx.2 (fun e he=>hd e (by simp [he]))⟩
  rcases a7.1 hmem with h1 | h2
  · exact hx.1 h1
  · exact hd a (by simp) h2
def v6 (r:List X) (col:ℕ->ℕ) (c:Cm):Prop :=
 (∃ κ ≤ 1,(∀ e∈c.a,e∈r/\e.x≠0/\col e.w.tt=κ)/\(∀ e∈c.b,e∈r/\e.x≠0/\col e.w.tt=1 - κ)) /\
 ((c.b=[]->∃ x,c.a=[x])/\(c.b≠[]->(∀ e∈c.a,∃ e'∈c.b,j8 e e'=true)/\(∀ e'∈c.b,∃ e∈c.a,j8 e e'=true))) /\
 c.a.Nodup/\c.b.Nodup
def g7 (cs:List Cm):Prop :=
 cs.Pairwise (fun c1 c2=>∀ e1∈c1.a++c1.b,∀ e2∈c2.a++c2.b,j8 e1 e2=false)
lemma b7 {mz tm:ℕ} (htm:tm=T&&&mz) {f:ℕ} (hf:(mz^^^tm).testBit f=true):tm.testBit f=false:=by
 rw [testBit_xor] at hf
 cases h:tm.testBit f
 · rfl
 · have hmz:mz.testBit f=true:=by rw [htm,testBit_and,and_eq_true] at h;exact h.2
   rw [hmz,h] at hf;simp at hf


def A2 (tm fm:ℕ) (S:Finset ℕ) (x y:ℕ):Prop :=
 ∃ p q,p∈S/\q∈S/\p≠q/\p≠x/\q≠x/\p≠y/\q≠y/\Ht tm fm S p q
lemma T6 {mz tm fm k0:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hm:Min R mz tm (k0 + 1) S) (hb:Bi R d a b S S1) (hl:Live R mz tm k0 S1) (hcard:S.card=k0) (haS1:a∈S1) (hbS1:b∈S1) (hav:A2 tm fm S a b):False:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hba:op d a b≠a:=fun e=>hfS (by rw [e,e1];simp)
 have hbb:op d a b≠b:=fun e=>hfS (by rw [e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at haS1;exact haS1.resolve_left hba.symm
 have hbU:b∈U:=by rw [e2,Finset.mem_insert] at hbS1;exact hbS1.resolve_left hbb.symm
 have eS:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
 obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
 rw [e2,Finset.card_insert_of_notMem hf] at h1
 rw [eS] at hcard
 obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hpb,hqb,hh⟩:=hav
 have mapU:∀ {u t0 f0},u≠a->u≠b->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
  Uq (insert (op d a b) U) u t0 f0:=by
  intro u t0 f0 hua hub htf hu
  have hres:=X6 htf.1 (hfm_f f0 htf.2) (e2▸hl) (fun e=>absurd e hua) (fun e=>absurd e hub) hu
  rwa [ite_eq_right (by rintro (rfl | rfl);exacts [hua rfl,hub rfl])] at hres
 have hht':Ht tm fm S1 p q:=by
  rw [e2];rw [e1] at hh
  obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
  exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa hpb tf1 u1,mapU hqa hqb tf2 u2⟩,
   ⟨f0,t1,t2,tf3,tf4,mapU hpa hpb tf3 u3,mapU hqa hqb tf4 u4⟩⟩
 have mp:p∈S1:=by rw [e2];rw [eS] at hp;simp [hp]
 have mq:q∈S1:=by rw [e2];rw [eS] at hq;simp [hq]
 have k1:=h3 _ mp _ mq hpq hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
lemma y7 {fm t:ℕ} {cov:List X} (haux:∀ e∈cov,e.w.aux=c6 false fm e.w.tt) (f:ℕ):(b5 (1<<<t) cov).testBit f=true ↔ fm.testBit f=true/\∃ e∈cov,l9 e.w.tt t f:=by
 induction cov with
 | nil=>simp [b5]
 | cons e es ih =>
  have haux_e:=haux e (by simp)
  have ih':=ih fun e' he'=>haux e' (by simp [he'])
  change (selectNat (lor e.w.aux (b5 (1<<<t) es)) (b5 (1<<<t) es)
   (Nat.beq (land e.w.tt (1<<<t)) 0)).testBit f=true ↔ _
  rw [d6]
  cases het:e.w.tt.testBit t with
  | false =>
   simp only [Bool.not_false,ih']
   constructor
   · rintro ⟨hf,e',he',hs⟩;exact ⟨hf,e',by simp [he'],hs⟩
   · rintro ⟨hf,e',he',hs⟩
     rcases List.mem_cons.1 he' with rfl | he'
     · exact absurd hs.1 (by simp [het])
     · exact ⟨hf,e',he',hs⟩
  | true =>
   simp only [Bool.not_true]
   change (e.w.aux|||b5 (1<<<t) es).testBit f=true ↔ _
   rw [testBit_or,or_eq_true,haux_e,l8,ih']
   simp only [and_eq_true,not_eq_true']
   constructor
   · rintro (⟨hf,hef⟩ | ⟨hf,e',he',hs⟩)
     · exact ⟨hf,e,by simp,het,hef⟩
     · exact ⟨hf,e',by simp [he'],hs⟩
   · rintro ⟨hf,e',he',hs⟩
     rcases List.mem_cons.1 he' with rfl | he'
     · exact inl ⟨hf,hs.2⟩
     · exact inr ⟨hf,e',he',hs⟩
lemma P9 {l:List X} {t:ℕ}:(Q0 l).testBit t=true ↔ ∃ e∈l,e.x.testBit t=true:=by
 induction l with
 | nil=>simp [Q0]
 | cons e es ih =>
  change (e.x|||Q0 es).testBit t=true ↔ _
  rw [testBit_or,or_eq_true,ih]
  simp
lemma P7 {l:List X} {f:ℕ}:(P8 l).testBit f=true ↔ ∃ e∈l,e.y.testBit f=true:=by
 induction l with
 | nil=>simp [P8]
 | cons e es ih =>
  change (e.y|||P8 es).testBit f=true ↔ _
  rw [testBit_or,or_eq_true,ih]
  simp
lemma m4 (a b i:ℕ):(xor a (land a b)).testBit i=(a.testBit i && !b.testBit i):=by
 change (a^^^(a&&&b)).testBit i=_
 rw [testBit_xor,testBit_and]
 cases a.testBit i <;> cases b.testBit i <;> rfl
lemma k6 {a:ℕ} (h:a≠0):∃ i,a.testBit i=true:=by
 by_contra hc
 push_neg at hc
 exact h (eq_of_testBit_eq fun i=>by rw [zero_testBit];cases hi:a.testBit i with | false=>rfl | true=>exact absurd hi (hc i))
lemma v4 {a b:ℕ} (h:∀ i,a.testBit i=true->b.testBit i=true):Nat.beq (land a b) a=true:=by
 have heq:land a b=a:=eq_of_testBit_eq fun i=>by
  change (a&&&b).testBit i=a.testBit i
  rw [testBit_and]
  cases hi:a.testBit i with
  | false=>simp
  | true=>simp [h i hi]
 rw [heq];exact beq_refl a
lemma w9 (a:ℕ) (xs:List X):(∀ e∈(d7 a xs).1,e∈xs/\e.w.tt=a)/\(∀ e∈(d7 a xs).2,e∈xs/\e.w.tt≠a)/\(∀ e∈xs,e.w.tt=a->e∈(d7 a xs).1)/\(∀ e∈xs,e.w.tt≠a->e∈(d7 a xs).2)/\((d7 a xs).2.map (fun e=>e.w.tt)).Sublist (xs.map (fun e=>e.w.tt)):=by
 induction xs with
 | nil=>simp [d7]
 | cons e rest ih =>
  obtain ⟨h1,h2,h3,h4,h5⟩:=ih
  have hsp:d7 a (e::rest)=@Bool.rec (fun _=>List X×List X) ((d7 a rest).1,e::(d7 a rest).2) (e::(d7 a rest).1,(d7 a rest).2) (Nat.beq e.w.tt a):=rfl
  rw [hsp]
  cases hq:Nat.beq e.w.tt a with
  | true =>
   have heq:=eq_of_beq_eq_true hq
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu hua=>?_,fun u hu hua=>?_,by simp only [map_cons];exact List.Sublist.cons _ h5⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact mem_cons_of_mem _ (h3 u hu hua)
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hua;exact h4 u hu hua
  | false =>
   have hne:e.w.tt≠a:=fun h=>by rw [h,beq_refl] at hq;simp at hq
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu hua=>?_,fun u hu hua=>?_,by simp only [map_cons];exact List.Sublist.cons_cons _ h5⟩
   · exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,hne⟩;exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd hua hne;exact h3 u hu hua
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact mem_cons_of_mem _ (h4 u hu hua)
lemma w8 (a b:ℕ) (xs:List X):(∀ e∈(d4 a b xs).1,e∈xs/\(e.w.tt=a\/e.w.tt=b))/\(∀ e∈(d4 a b xs).2,e∈xs/\e.w.tt≠a/\e.w.tt≠b)/\(∀ e∈xs,e.w.tt=a\/e.w.tt=b->e∈(d4 a b xs).1)/\(∀ e∈xs,e.w.tt≠a->e.w.tt≠b->e∈(d4 a b xs).2)/\((d4 a b xs).2.map (fun e=>e.w.tt)).Sublist (xs.map (fun e=>e.w.tt)):=by
 induction xs with
 | nil=>simp [d4]
 | cons e rest ih =>
  obtain ⟨h1,h2,h3,h4,h5⟩:=ih
  have hsp:d4 a b (e::rest)=@Bool.rec (fun _=>List X×List X)
   (@Bool.rec (fun _=>List X×List X) ((d4 a b rest).1,e::(d4 a b rest).2) (e::(d4 a b rest).1,(d4 a b rest).2) (Nat.beq e.w.tt b))
   (e::(d4 a b rest).1,(d4 a b rest).2) (Nat.beq e.w.tt a):=rfl
  rw [hsp]
  cases ha:Nat.beq e.w.tt a with
  | true =>
   have heq:=eq_of_beq_eq_true ha
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [map_cons];exact List.Sublist.cons _ h5⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,inl heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact mem_cons_of_mem _ (h3 u hu huab)
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hua;exact h4 u hu hua hub
  | false =>
   have hnea:e.w.tt≠a:=fun h=>by rw [h,beq_refl] at ha;simp at ha
   dsimp only
   cases hb:Nat.beq e.w.tt b with
   | true =>
    have heq:=eq_of_beq_eq_true hb
    dsimp only
    refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [map_cons];exact List.Sublist.cons _ h5⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,inr heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
    · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;simp;exact mem_cons_of_mem _ (h3 u hu huab)
    · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hub;exact h4 u hu hua hub
   | false =>
    have hneb:e.w.tt≠b:=fun h=>by rw [h,beq_refl] at hb;simp at hb
    dsimp only
    refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [map_cons];exact List.Sublist.cons_cons _ h5⟩
    · exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,hnea,hneb⟩;exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact huab.elim (fun h=>absurd h hnea) (fun h=>absurd h hneb);exact h3 u hu huab
    · rcases List.mem_cons.1 hu with rfl | hu;simp;exact mem_cons_of_mem _ (h4 u hu hua hub)
lemma g5 {tm fm:ℕ} {S:Finset ℕ} {j hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) (hhi:1 ≤ hi) {Xm Ym:ℕ} {cov:List X} (haux:∀ e∈cov,e.w.aux=c6 false fm e.w.tt) (hX:∀ t,Xm.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i) (hY:∀ i,Ym.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i) (hcov:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ e∈cov,e.w.tt=y):e7 (a6 tm) Xm Ym cov=true:=by
 unfold e7;rw [bR]
 cases Nat.beq Xm 0 with
 | true=>rfl
 | false =>
  simp only [Bool.cond_false]
  have aux:∀ bs:List ℕ,(∀ b∈bs,∃ t,b=1<<<t) ->
   @List.rec _ (fun _=>Bool) true
    (fun tb _ ih=>selectBool
     (selectBool false ih (Nat.beq (land Ym (b5 tb cov)) Ym))
     ih (Nat.beq (land Xm tb) 0)) bs=true:=by
   intro bs hbs
   induction bs with
   | nil=>rfl
   | cons tb rest ih =>
    obtain ⟨t,rfl⟩:=hbs tb (by simp)
    change selectBool
     (selectBool false _ (Nat.beq (land Ym (b5 (1<<<t) cov)) Ym))
     _ (Nat.beq (land Xm (1<<<t)) 0)=true
    rw [d6]
    cases hxt:Xm.testBit t with
    | false=>exact ih fun b hb=>hbs b (by simp [hb])
    | true =>
     have heq:land Ym (b5 (1<<<t) cov)=Ym:=by
      apply eq_of_testBit_eq;intro i
      change (Ym&&&b5 (1<<<t) cov).testBit i=Ym.testBit i
      rw [testBit_and]
      cases hyi:Ym.testBit i with
      | false=>simp
      | true =>
       obtain ⟨_,i1,hp1⟩:=hX t hxt
       obtain ⟨hfi,t1,hp2⟩:=hY i hyi
       have hpt:=hKS.piR hi t i1 t1 i hp1 hp2
       obtain ⟨y,hyS,hc1,hc2,hsep⟩:=hKS.s3 hi t i hhi hpt
       obtain ⟨e,hec,hey⟩:=hcov y hyS hc1 hc2
       have hcr:=(y7 haux i).2 ⟨hfi,e,hec,hey▸hsep⟩
       simp [hcr]
     rw [heq,beq_refl];exact ih fun b hb=>hbs b (by simp [hb])
  exact aux (a6 tm) fun b hb=>by obtain ⟨t,_,_,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,rfl⟩
lemma H9 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ}
 {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop}
 (hKP:k7 tm fm S P true hi f env c Pi)
 {xs cov:List X} (hmemS:∀ e∈xs,e.w.tt∈S) (hxok:∀ e∈xs,w7 tm fm S e)
 (haux:∀ e∈cov,e.w.aux=c6 false fm e.w.tt)
 (hcov:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ e∈cov,e.w.tt=y)
 {Xh Yh:ℕ}
 (hX:∀ t,Xh.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i)
 (hY:∀ i,Yh.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i) :
 ∀ (freeM fr0 d0:List X) (ch0:Bool),
  (∀ e∈freeM,e∈xs/\(c e.w.tt=0\/c e.w.tt=hi)) ->
  (∀ e∈fr0,e∈xs/\(c e.w.tt=0\/c e.w.tt=hi)) ->
  (∀ e∈d0,e∈xs/\c e.w.tt=0) ->
  let r:=@List.rec _ (fun _=>List X->List X->Bool->List X×List X×Bool)
   (fun fr d0 ch=>(fr,d0,ch))
   (fun e _ ih fr d0 ch =>
    @Bool.rec (fun _=>List X×List X×Bool)
     (@Bool.rec (fun _=>List X×List X×Bool)
      (ih fr (e::d0) true) (ih (e::fr) d0 ch)
      (e7 (a6 tm) (lor Xh e.x) (lor Yh e.y) cov))
     (ih (e::fr) d0 ch) (Nat.beq e.x 0)) freeM fr0 d0 ch0
  (∀ e∈r.1,e∈xs/\(c e.w.tt=0\/c e.w.tt=hi)) /\
  (∀ e∈r.2.1,e∈xs/\c e.w.tt=0) /\
  (∀ e∈freeM++fr0,e∈r.1\/e∈r.2.1) /\
  (∀ e∈d0,e∈r.2.1) /\
  (∀ e∈freeM++fr0,c e.w.tt=hi->e∈r.1):=by
 intro freeM
 induction freeM with
 | nil =>
  intro fr0 d0 ch0 _ hfr hd0
  exact ⟨hfr,hd0,fun e he=>inl he,fun e he=>he,fun e he _=>he⟩
 | cons e rest ih =>
  intro fr0 d0 ch0 hfm' hfr hd0
  have hexs:=(hfm' e (by simp)).1
  have hec:=(hfm' e (by simp)).2
  have hrest:∀ u∈rest,u∈xs/\(c u.w.tt=0\/c u.w.tt=hi):=fun u hu=>hfm' u (by simp [hu])
  dsimp only
  cases hx0:Nat.beq e.x 0 with
  | true =>
   dsimp only
   obtain ⟨a1,a2,a3,a4,a5⟩:=ih (e::fr0) d0 ch0 hrest
    (fun u hu=>by rcases List.mem_cons.1 hu with rfl | hu;exact ⟨hexs,hec⟩;exact hfr u hu) hd0
   refine ⟨a1,a2,fun u hu=>a3 u (by simp at hu ⊢;tauto),a4,fun u hu hc=>a5 u (by simp at hu ⊢;tauto) hc⟩
  | false =>
   dsimp only
   cases hrc:e7 (a6 tm) (lor Xh e.x) (lor Yh e.y) cov with
   | true =>
    dsimp only
    obtain ⟨a1,a2,a3,a4,a5⟩:=ih (e::fr0) d0 ch0 hrest
     (fun u hu=>by rcases List.mem_cons.1 hu with rfl | hu;exact ⟨hexs,hec⟩;exact hfr u hu) hd0
    refine ⟨a1,a2,fun u hu=>a3 u (by simp at hu ⊢;tauto),a4,fun u hu hc=>a5 u (by simp at hu ⊢;tauto) hc⟩
   | false =>
    dsimp only
    have hce0:c e.w.tt=0:=by
     rcases hec with h0 | hhi
     · exact h0
     · exfalso
       have h1:=hKP.2.1 rfl
       have hX':∀ t,(lor Xh e.x).testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i:=by
        intro t ht;change (Xh|||e.x).testBit t=true at ht;rw [testBit_or,or_eq_true] at ht
        rcases ht with ht | ht
        · exact hX t ht
        · obtain ⟨i,htf,huq⟩:=(hxok e hexs).1 t |>.1 ht
          exact ⟨htf.1,i,hhi▸hKP.1.s2 e.w.tt (hmemS e hexs) (by omega) t i (hKP.1.uq_env htf huq)⟩
       have hY':∀ i,(lor Yh e.y).testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i:=by
        intro i hi';change (Yh|||e.y).testBit i=true at hi';rw [testBit_or,or_eq_true] at hi'
        rcases hi' with hi' | hi'
        · exact hY i hi'
        · obtain ⟨t,htf,huq⟩:=(hxok e hexs).2 i |>.1 hi'
          exact ⟨htf.2,t,hhi▸hKP.1.s2 e.w.tt (hmemS e hexs) (by omega) t i (hKP.1.uq_env htf huq)⟩
       have hrt:=g5 hKP.1 h1 haux hX' hY' hcov
       rw [hrt] at hrc;exact Bool.noConfusion hrc
    obtain ⟨a1,a2,a3,a4,a5⟩:=ih fr0 (e::d0) true hrest hfr
     (fun u hu=>by rcases List.mem_cons.1 hu with rfl | hu;exact ⟨hexs,hce0⟩;exact hd0 u hu)
    refine ⟨a1,a2,fun u hu=>?_,fun u hu=>a4 u (by simp [hu]),fun u hu hc=>?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact inr (a4 u (by simp))
      · exact a3 u hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · have:=hKP.2.1 rfl;omega
      · exact a5 u hu hc
lemma L9 {tm fm:ℕ} {S:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) {xs:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) {e:X} (hexs:e∈xs) (hce:c e.w.tt=0) {t i:ℕ} (henv:env e.w.tt t i):∀ (def0:List X) (cand:ℕ),(∀ u∈def0,u∈xs/\c u.w.tt=0)->cand.testBit i=true->(r9 e.w.tt (lor e.x (1<<<t)) e.y def0 cand).testBit i=true:=by
 intro def0
 induction def0 with
 | nil=>intro cand _ hci;exact hci
 | cons u rest ih =>
  intro cand hd0 hci
  have huxs:=(hd0 u (by simp)).1
  have hcu:=(hd0 u (by simp)).2
  have hrest:∀ u'∈rest,u'∈xs/\c u'.w.tt=0:=fun u' hu'=>hd0 u' (by simp [hu'])
  have hcne0:Nat.beq cand 0=false:=eq_false_iff.2 fun h=>by
   have h0:=eq_of_beq_eq_true h;rw [h0,zero_testBit] at hci;exact Bool.noConfusion hci
  change (selectNat
   (selectNat
    (selectNat
     (selectNat
      (selectNat
       0
       (stA (xor cand (land cand u.y)) fun c'=>r9 e.w.tt (lor e.x (1<<<t)) e.y rest c')
       (Nat.beq (land u.y e.y) 0))
      (r9 e.w.tt (lor e.x (1<<<t)) e.y rest cand)
      (Nat.beq (land u.x (lor e.x (1<<<t))) 0))
     (r9 e.w.tt (lor e.x (1<<<t)) e.y rest cand)
     (Nat.beq u.x 0))
    (r9 e.w.tt (lor e.x (1<<<t)) e.y rest cand)
    (Nat.beq u.w.tt e.w.tt))
   0
   (Nat.beq cand 0)).testBit i=true
  rw [hcne0];simp only [selectBool, selectNat, bR,Bool.cond_false]
  cases hueq:Nat.beq u.w.tt e.w.tt with
  | true=>exact ih cand hrest hci
  | false =>
   have hune:u.w.tt≠e.w.tt:=fun h=>by rw [h,beq_refl] at hueq;simp at hueq
   cases hux0:Nat.beq u.x 0 with
   | true=>exact ih cand hrest hci
   | false =>
    cases hxov:Nat.beq (land u.x (lor e.x (1<<<t))) 0 with
    | true=>exact ih cand hrest hci
    | false =>
     have hne0:land u.x (lor e.x (1<<<t))≠0:=fun h=>by rw [h,beq_refl] at hxov;simp at hxov
     obtain ⟨t',ht'⟩:=k6 hne0
     change (u.x&&&(e.x|||(1<<<t))).testBit t'=true at ht'
     rw [testBit_and,and_eq_true,testBit_or,or_eq_true] at ht'
     obtain ⟨f1,htf1,huq1⟩:=(hxok u huxs).1 t' |>.1 ht'.1
     have h_u_t':env u.w.tt t' f1:=hKS.uq_env htf1 huq1
     have h_e_t':env e.w.tt t' i:=by
      rcases ht'.2 with he' | hshl
      · obtain ⟨f2,htf2,huq2⟩:=(hxok e hexs).1 t' |>.1 he'
        exact hKS.envR e.w.tt (hmemS e hexs) t' f2 t i (hKS.uq_env htf2 huq2) henv
      · rw [b9,decide_eq_true_eq] at hshl
        exact hshl▸henv
     have hyv:Nat.beq (land u.y e.y) 0=true:=by
      cases hy:Nat.beq (land u.y e.y) 0 with
      | true=>rfl
      | false =>
       exfalso
       have hyne0:land u.y e.y≠0:=fun h=>by rw [h,beq_refl] at hy;simp at hy
       obtain ⟨f',hf'⟩:=k6 hyne0
       change (u.y&&&e.y).testBit f'=true at hf'
       rw [testBit_and,and_eq_true] at hf'
       obtain ⟨t1,htfu,huqu⟩:=(hxok u huxs).2 f' |>.1 hf'.1
       obtain ⟨t2,htfe,huqe⟩:=(hxok e hexs).2 f' |>.1 hf'.2
       have eu:=hKS.envR u.w.tt (hmemS u huxs) t' f1 t1 f' h_u_t' (hKS.uq_env htfu huqu)
       have ee:=hKS.envR e.w.tt (hmemS e hexs) t' i t2 f' h_e_t' (hKS.uq_env htfe huqe)
       exact hKS.s1 u.w.tt (hmemS u huxs) e.w.tt (hmemS e hexs) hune (hcu.trans hce.symm) t' f' eu ee
     have huyi:u.y.testBit i=false:=by
      cases hui:u.y.testBit i with
      | false=>rfl
      | true =>
       exfalso
       obtain ⟨t1,htfu,huqu⟩:=(hxok u huxs).2 i |>.1 hui
       have eu:=hKS.envR u.w.tt (hmemS u huxs) t' f1 t1 i h_u_t' (hKS.uq_env htfu huqu)
       exact hKS.s1 u.w.tt (hmemS u huxs) e.w.tt (hmemS e hexs) hune (hcu.trans hce.symm) t' i eu h_e_t'
     rw [hyv];simp only [Bool.cond_true,m5]
     exact ih _ hrest (by rw [m4,hci,huyi];rfl)
lemma m3 (tb:ℕ) (def0 poss0:List X):∀ (r:ℕ) (i:ℕ),(g4 tb def0 poss0 r).testBit i=true->r.testBit i=true:=by
 induction poss0 with
 | nil=>intro r i h;exact h
 | cons e rest ih =>
  intro r i h
  change (selectNat
   (selectNat
    (stA (land r e.w.aux) fun cand =>
     selectNat
      (stA (r9 e.w.tt (lor e.x tb) e.y def0 cand) fun okf =>
       stA (xor r (land r okf)) fun r'=>g4 tb def0 rest r')
      (g4 tb def0 rest r) (Nat.beq cand 0))
    (g4 tb def0 rest r) (Nat.beq (land e.w.tt tb) 0))
   0 (Nat.beq r 0)).testBit i=true at h
  simp only [bR,m5] at h
  cases hr:Nat.beq r 0 with
  | true=>rw [hr] at h;simp at h
  | false =>
   rw [hr] at h;simp only [selectBool, selectNat, Bool.cond_false] at h
   cases ht:Nat.beq (land e.w.tt tb) 0 with
   | true=>rw [ht] at h;exact ih r i h
   | false =>
    rw [ht] at h;simp only [Bool.cond_false] at h
    cases hc:Nat.beq (land r e.w.aux) 0 with
    | true=>rw [hc] at h;exact ih r i h
    | false =>
     rw [hc] at h;simp only [Bool.cond_false] at h
     have h':=ih _ i h
     rw [m4,and_eq_true] at h'
     exact h'.1
lemma E0 {tm fm:ℕ} {S:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) {xs def0:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ u∈xs,u.w.aux=c6 false fm u.w.tt) (hd0:∀ u∈def0,u∈xs/\c u.w.tt=0) {e:X} (hexs:e∈xs) (hce:c e.w.tt=0) {t i:ℕ} (htf:TF tm fm t i) (henv:env e.w.tt t i):∀ (poss0:List X) (r:ℕ),e∈poss0->(g4 (1<<<t) def0 poss0 r).testBit i=false:=by
 intro poss0
 induction poss0 with
 | nil=>intro r h;simp at h
 | cons u rest ih =>
  intro r he
  change (selectNat
   (selectNat
    (stA (land r u.w.aux) fun cand =>
     selectNat
      (stA (r9 u.w.tt (lor u.x (1<<<t)) u.y def0 cand) fun okf =>
       stA (xor r (land r okf)) fun r'=>g4 (1<<<t) def0 rest r')
      (g4 (1<<<t) def0 rest r) (Nat.beq cand 0))
    (g4 (1<<<t) def0 rest r) (Nat.beq (land u.w.tt (1<<<t)) 0))
   0 (Nat.beq r 0)).testBit i=false
  simp only [bR,m5]
  cases hr:Nat.beq r 0 with
  | true=>simp
  | false =>
   simp only [selectBool, selectNat, Bool.cond_false]
   rcases List.mem_cons.1 he with rfl | he
   · have hsep:=hKS.envP e.w.tt (hmemS e hexs) t i henv
     have htb:Nat.beq (land e.w.tt (1<<<t)) 0=false:=by
      rw [d6,hsep.1];rfl
     rw [htb];simp only [Bool.cond_false]
     have hauxi:e.w.aux.testBit i=true:=by
      rw [haux e hexs];simp only [c6,Bool.cond_false]
      change (fm^^^(e.w.tt&&&fm)).testBit i=true
      rw [testBit_xor,testBit_and,htf.2,hsep.2];rfl
     cases hri:r.testBit i with
     | false =>
      cases hcand:Nat.beq (land r e.w.aux) 0 with
      | true =>
       by_contra hne;simp only [not_eq_false] at hne
       have:=m3 (1<<<t) def0 rest r i hne;rw [hri] at this;exact Bool.noConfusion this
      | false =>
       by_contra hne;simp only [not_eq_false] at hne
       have:=m3 (1<<<t) def0 rest _ i hne
       rw [m4,hri] at this;simp at this
     | true =>
      have hci:(land r e.w.aux).testBit i=true:=by
       change (r&&&e.w.aux).testBit i=true;rw [testBit_and,hri,hauxi];rfl
      have hcne0:Nat.beq (land r e.w.aux) 0=false:=eq_false_iff.2 fun h=>by
       have h0:=eq_of_beq_eq_true h;rw [h0,zero_testBit] at hci;exact Bool.noConfusion hci
      rw [hcne0];simp only [Bool.cond_false]
      have hok:=L9 hKS hmemS hxok hexs hce henv def0 (land r e.w.aux) hd0 hci
      by_contra hne;simp only [not_eq_false] at hne
      have h1:=m3 (1<<<t) def0 rest _ i hne
      rw [m4,hok] at h1;simp at h1
   · cases Nat.beq (land u.w.tt (1<<<t)) 0 with
     | true=>exact ih r he
     | false =>
      cases Nat.beq (land r u.w.aux) 0 with
      | true=>exact ih r he
      | false=>exact ih _ he
lemma t7 {tm fm:ℕ} {S P:Finset ℕ} {hasHi:Bool} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P hasHi hi f env c Pi) {xs prom def0 poss0 possHi covAll:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ u∈xs,u.w.aux=c6 false fm u.w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hd0:∀ u∈def0,u∈xs/\c u.w.tt=0) (hp0Sub:∀ u∈poss0,u∈xs) (hp0Cov:∀ y∈S,y∉P->c y=0->∃ u∈poss0,u.w.tt=y) (hpHiSub:∀ u∈possHi,u∈xs) (hpHiCov:hasHi=true->∀ y∈S,y∉P->c y=hi->∃ u∈possHi,u.w.tt=y) (hcovSub:∀ u∈covAll,u∈xs) (hcovAll:hasHi=true->∀ y∈S,1 ≤ c y->c y ≤ hi->∃ u∈covAll,u.w.tt=y):∀ (bs:List ℕ) (Xh Yh:ℕ),(∀ b∈bs,∃ t,tm.testBit t=true/\b=1<<<t)->(hasHi=true->∀ t,Xh.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i)->(hasHi=true->∀ i,Yh.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i)->i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) bs Xh Yh=true:=by
 have hauxP:∀ u∈prom,u.w.aux=c6 false fm u.w.tt:=fun u hu=>haux u (hpromSub u hu)
 have hauxH:∀ u∈possHi,u.w.aux=c6 false fm u.w.tt:=fun u hu=>haux u (hpHiSub u hu)
 have hauxC:∀ u∈covAll,u.w.aux=c6 false fm u.w.tt:=fun u hu=>haux u (hcovSub u hu)
 intro bs
 induction bs with
 | nil =>
  intro Xh Yh _ hX hY
  cases hasHi with
  | false=>rfl
  | true=>exact g5 hKP.1 (hKP.2.1 rfl) hauxC (hX rfl) (hY rfl) (hcovAll rfl)
 | cons tb rest ih =>
  intro Xh Yh hbs hX hY
  obtain ⟨t,htm_t,rfl⟩:=hbs tb (by simp)
  have hrest:∀ b∈rest,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>hbs b (by simp [hb])
  change (stA (xor fm (land fm (b5 (1<<<t) prom))) fun rem =>
   selectBool
    (stA (g4 (1<<<t) def0 poss0 rem) fun mustHi =>
     selectBool
      (selectBool false
       (stA (b5 (1<<<t) possHi) fun hiCov =>
        selectBool false
         (stA (lor Xh (1<<<t)) fun Xh'=>stA (lor Yh mustHi) fun Yh'=>i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh' Yh')
         (Nat.beq (land mustHi hiCov) mustHi))
       hasHi)
      (i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh Yh)
      (Nat.beq mustHi 0))
    (i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh Yh)
    (Nat.beq rem 0))=true
  simp only [m5,bR]
  set rem:=xor fm (land fm (b5 (1<<<t) prom))
  cases hrem:Nat.beq rem 0 with
  | true=>exact ih Xh Yh hrest hX hY
  | false =>
   simp only [Bool.cond_false]
   set mustHi:=g4 (1<<<t) def0 poss0 rem
   cases hmh:Nat.beq mustHi 0 with
   | true=>exact ih Xh Yh hrest hX hY
   | false =>
    simp only [Bool.cond_false]
    have hmh_ne:mustHi≠0:=fun h=>by rw [h,beq_refl] at hmh;simp at hmh
    have hbit:∀ i,mustHi.testBit i=true ->
     fm.testBit i=true/\hasHi=true/\c (f t i)=hi/\f t i∉P/\f t i∈S/\env (f t i) t i:=by
     intro i hi_m
     have hri:=m3 (1<<<t) def0 poss0 rem i hi_m
     rw [m4,and_eq_true] at hri
     have hfm_i:fm.testBit i=true:=hri.1
     have hnp_i:(b5 (1<<<t) prom).testBit i=false:=by cases hc:(b5 (1<<<t) prom).testBit i <;> simp_all
     have htf:TF tm fm t i:=⟨htm_t,hfm_i⟩
     obtain ⟨hfS,hfe⟩:=hKP.1.own t i htf
     have hsep:=hKP.1.envP _ hfS t i hfe
     have hnotP:f t i∉P:=fun hfP=>by
      obtain ⟨u,hup,hueq⟩:=hpromCov (f t i) hfS hfP
      have hc1:=(y7 hauxP i).2 ⟨hfm_i,u,hup,hueq.symm▸hsep⟩
      rw [hc1] at hnp_i;exact Bool.noConfusion hnp_i
     rcases hKP.2.2 (f t i) hfS hnotP with hc0 | ⟨hhiT,hchi⟩
     · exfalso
       obtain ⟨u,hup0,hueq⟩:=hp0Cov (f t i) hfS hnotP hc0
       have huxs:=hp0Sub u hup0
       have hclr:=E0 hKP.1 hmemS hxok haux hd0 huxs (hueq.symm▸hc0) htf (hueq.symm▸hfe) poss0 rem hup0
       rw [hclr] at hi_m;exact Bool.noConfusion hi_m
     · exact ⟨hfm_i,hhiT,hchi,hnotP,hfS,hfe⟩
    obtain ⟨i0,hi0⟩:=k6 hmh_ne
    obtain ⟨_,hhiT,_,_,_,_⟩:=hbit i0 hi0
    subst hhiT;simp only [Bool.cond_true]
    have h1:1 ≤ hi:=hKP.2.1 rfl
    have hcovH:Nat.beq (land mustHi (b5 (1<<<t) possHi)) mustHi=true:=by
     refine v4 fun i hi_m=>?_
     obtain ⟨hfm_i,_,hchi,hnotP,hfS,hfe⟩:=hbit i hi_m
     obtain ⟨u,huH,hueq⟩:=hpHiCov rfl (f t i) hfS hnotP hchi
     exact (y7 hauxH i).2 ⟨hfm_i,u,huH,hueq.symm▸hKP.1.envP _ hfS t i hfe⟩
    rw [hcovH];simp only [Bool.cond_true]
    refine ih (lor Xh (1<<<t)) (lor Yh mustHi) hrest ?_ ?_
    · intro _ t' ht'
      change (Xh|||(1<<<t)).testBit t'=true at ht';rw [testBit_or,or_eq_true] at ht'
      rcases ht' with ht' | hshl
      · exact hX rfl t' ht'
      · rw [b9,decide_eq_true_eq] at hshl
        rw [hshl]
        obtain ⟨_,_,hchi,_,hfS,hfe⟩:=hbit i0 hi0
        exact ⟨htm_t,i0,hchi▸hKP.1.s2 (f t i0) hfS (by omega) t i0 hfe⟩
    · intro _ i' hi'
      change (Yh|||mustHi).testBit i'=true at hi';rw [testBit_or,or_eq_true] at hi'
      rcases hi' with hi' | hi_m
      · exact hY rfl i' hi'
      · obtain ⟨hfm_i,_,hchi,_,hfS,hfe⟩:=hbit i' hi_m
        exact ⟨hfm_i,t,hchi▸hKP.1.s2 (f t i') hfS (by omega) t i' hfe⟩
lemma q9 {tm fm:ℕ} {S P:Finset ℕ} {hasHi:Bool} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P hasHi hi f env c Pi) {xs prom def0 sHi freeM:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ u∈xs,u.w.aux=c6 false fm u.w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hd0:∀ u∈def0,u∈xs/\c u.w.tt=0) (hsHi:hasHi=true->∀ u∈sHi,u∈xs/\c u.w.tt=hi) (hfr:hasHi=true->∀ u∈freeM,u∈xs/\(c u.w.tt=0\/c u.w.tt=hi)) (hremCov0:∀ y∈S,y∉P->c y=0->∃ u∈def0++(bif hasHi then freeM else []),u.w.tt=y) (hremCovH:hasHi=true->∀ y∈S,y∉P->c y=hi->∃ u∈sHi++freeM,u.w.tt=y) {Xh Yh:ℕ} (hX:hasHi=true->∀ t,Xh.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i) (hY:hasHi=true->∀ i,Yh.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i):f4 fm (a6 tm) prom def0 sHi freeM Xh Yh hasHi=true:=by
 have hbs:∀ b∈a6 tm,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>by
  obtain ⟨t,_,htm_t,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,htm_t,rfl⟩
 cases hasHi with
 | false =>
  unfold f4;simp only [selectBool, selectNat, bR,Bool.cond_false]
  refine t7 hKP hmemS hxok haux hpromSub hpromCov hd0
   (fun u hu=>(hd0 u hu).1) (fun y hyS hnotP hc0=>by simpa using hremCov0 y hyS hnotP hc0)
   (by simp) (fun h=>Bool.noConfusion h) (by simp) (fun h=>Bool.noConfusion h)
   (a6 tm) 0 0 hbs (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)
 | true =>
  unfold f4 y9;simp only [bR,Bool.cond_true]
  set cov0:=b4 prom (b4 sHi freeM)
  have hcov0Sub:∀ u∈cov0,u∈xs:=fun u hu=>by
   rcases a7.1 hu with hp | hsh
   · exact hpromSub u hp
   · rcases a7.1 hsh with hs | hf
     · exact (hsHi rfl u hs).1
     · exact (hfr rfl u hf).1
  have hcov0All:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ u∈cov0,u.w.tt=y:=fun y hyS hc1 _=>by
   by_cases hyP:y∈P
   · obtain ⟨u,hu,heq⟩:=hpromCov y hyS hyP;exact ⟨u,a7.2 (inl hu),heq⟩
   · rcases hKP.2.2 y hyS hyP with hc0 | ⟨_,hchi⟩
     · omega
     · obtain ⟨u,hu,heq⟩:=hremCovH rfl y hyS hyP hchi
       rcases List.mem_append.1 hu with hs | hf
       · exact ⟨u,a7.2 (inr (a7.2 (inl hs))),heq⟩
       · exact ⟨u,a7.2 (inr (a7.2 (inr hf))),heq⟩
  have hrc0:e7 (a6 tm) Xh Yh cov0=true :=
   g5 hKP.1 (hKP.2.1 rfl) (fun u hu=>haux u (hcov0Sub u hu)) (hX rfl) (hY rfl) hcov0All
  rw [hrc0];simp only [Bool.cond_true]
  have hiso:=H9 hKP hmemS hxok (fun u hu=>haux u (hcov0Sub u hu)) hcov0All (hX rfl) (hY rfl)
   freeM [] def0 false (hfr rfl) (by simp) hd0
  set r:=M3 (a6 tm) cov0 Xh Yh freeM def0
  obtain ⟨hr1,hr2,hr3,hr4,hr5⟩:=hiso
  have hp0Sub:∀ u∈b4 r.2.1 r.1,u∈xs:=fun u hu=>by
   rcases a7.1 hu with h1 | h2;exact (hr2 u h1).1;exact (hr1 u h2).1
  have hp0Cov:∀ y∈S,y∉P->c y=0->∃ u∈b4 r.2.1 r.1,u.w.tt=y:=fun y hyS hnotP hc0=>by
   obtain ⟨u,hu,heq⟩:=hremCov0 y hyS hnotP hc0
   simp only [Bool.cond_true,mem_append] at hu
   rcases hu with hd | hf
   · exact ⟨u,a7.2 (inl (hr4 u hd)),heq⟩
   · rcases hr3 u (by simp [hf]) with h1 | h2
     · exact ⟨u,a7.2 (inr h1),heq⟩
     · exact ⟨u,a7.2 (inl h2),heq⟩
  have hpHiSub:∀ u∈b4 sHi r.1,u∈xs:=fun u hu=>by
   rcases a7.1 hu with h1 | h2;exact (hsHi rfl u h1).1;exact (hr1 u h2).1
  have hpHiCov:∀ y∈S,y∉P->c y=hi->∃ u∈b4 sHi r.1,u.w.tt=y:=fun y hyS hnotP hchi=>by
   obtain ⟨u,hu,heq⟩:=hremCovH rfl y hyS hnotP hchi
   rcases List.mem_append.1 hu with hs | hf
   · exact ⟨u,a7.2 (inl hs),heq⟩
   · exact ⟨u,a7.2 (inr (hr5 u (by simp [hf]) (heq.symm▸hchi))),heq⟩
  have hcov1Sub:∀ u∈b4 prom (b4 sHi r.1),u∈xs:=fun u hu=>by
   rcases a7.1 hu with h1 | h2;exact hpromSub u h1;exact hpHiSub u h2
  have hcov1All:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ u∈b4 prom (b4 sHi r.1),u.w.tt=y:=fun y hyS hc1 _=>by
   by_cases hyP:y∈P
   · obtain ⟨u,hu,heq⟩:=hpromCov y hyS hyP;exact ⟨u,a7.2 (inl hu),heq⟩
   · rcases hKP.2.2 y hyS hyP with hc0 | ⟨_,hchi⟩
     · omega
     · obtain ⟨u,hu,heq⟩:=hpHiCov y hyS hyP hchi;exact ⟨u,a7.2 (inr hu),heq⟩
  have hloop:=t7 hKP hmemS hxok haux hpromSub hpromCov hr2 hp0Sub hp0Cov hpHiSub (fun _=>hpHiCov) hcov1Sub (fun _=>hcov1All) (a6 tm) Xh Yh hbs hX hY
  unfold x6;dsimp only;rw [bR]
  cases r.2.2 with
  | false=>exact hloop
  | true =>
   have hrc1:=g5 hKP.1 (hKP.2.1 rfl) (fun u hu=>haux u (hcov1Sub u hu)) (hX rfl) (hY rfl) hcov1All
   rw [bR,hrc1];exact hloop
lemma m2 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P true hi f env c Pi) {mode:Bool} {v:List W} {xs prom rem freeM:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hremSub:∀ u∈rem,u∈xs/\u.w.tt∉P) (hfrSub:∀ u∈freeM,u∈rem):∀ (nt:List Cm) (x1 y1:ℕ) (sHi d0:List X),(∀ cm∈nt,v6 rem (fun z=>if c z=0 then 0 else 1) cm)->(∀ e∈sHi,e∈rem/\c e.w.tt=hi)->(∀ e∈d0,e∈rem/\c e.w.tt=0)->(∀ e∈rem,e∈freeM\/e∈sHi\/e∈d0\/∃ cm∈nt,e∈cm.a\/e∈cm.b)->(∀ y∈S,y∉P->∃ e∈rem,e.w.tt=y)->(∀ t,x1.testBit t=true->∃ a∈S,c a=hi/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y1.testBit i=true->∃ a∈S,c a=hi/\∃ t,TF tm fm t i/\Uq S a t i)->c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM nt x1 y1 sHi d0=true:=by
 have hauxX:∀ e∈xs,e.w.aux=c6 mode (bif mode then tm else fm) e.w.tt:=fun e he =>
  haux e.w (hmap▸mem_map_of_mem he)
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸mem_map_of_mem he,rfl⟩
 have hhi1:1 ≤ hi:=hKP.2.1 rfl
 intro nt
 induction nt with
 | nil =>
  intro x1 y1 sHi d0 _ hsHi hd0 hall hremAll hx1 hy1
  change selectBool
   (f4 (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom d0 sHi freeM x1 y1 true)
   true mode=true
  cases mode with
  | false =>
   simp only [Bool.cond_false]
   have hX':∀ t,x1.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i:=fun t ht=>by
    obtain ⟨a,haS,hca,i,htf,huq⟩:=hx1 t ht
    exact ⟨htf.1,i,hca▸hKP.1.s2 a haS (by omega) t i (hKP.1.uq_env htf huq)⟩
   have hY':∀ i,y1.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i:=fun i hi'=>by
    obtain ⟨a,haS,hca,t,htf,huq⟩:=hy1 i hi'
    exact ⟨htf.2,t,hca▸hKP.1.s2 a haS (by omega) t i (hKP.1.uq_env htf huq)⟩
   refine q9 hKP hmemS hxok hauxX hpromSub hpromCov
    (fun u hu=>⟨(hremSub u (hd0 u hu).1).1,(hd0 u hu).2⟩)
    (fun _ u hu=>⟨(hremSub u (hsHi u hu).1).1,(hsHi u hu).2⟩)
    (fun _ u hu=>⟨(hremSub u (hfrSub u hu)).1,by rcases hKP.2.2 u.w.tt (hmemS u (hremSub u (hfrSub u hu)).1) (hremSub u (hfrSub u hu)).2 with h0 | ⟨_,h1⟩;exact inl h0;exact inr h1⟩)
    (fun y hyS hnotP hc0=>by
     obtain ⟨e,her,rfl⟩:=hremAll y hyS hnotP
     rcases hall e her with hf | hs | hd | ⟨_,hcm,_⟩
     · exact ⟨e,List.mem_append.2 (inr hf),rfl⟩
     · have:=(hsHi e hs).2;omega
     · exact ⟨e,List.mem_append.2 (inl hd),rfl⟩
     · simp at hcm)
    (fun _ y hyS hnotP hchi=>by
     obtain ⟨e,her,rfl⟩:=hremAll y hyS hnotP
     rcases hall e her with hf | hs | hd | ⟨_,hcm,_⟩
     · exact ⟨e,List.mem_append.2 (inr hf),rfl⟩
     · exact ⟨e,List.mem_append.2 (inl hs),rfl⟩
     · have:=(hd0 e hd).2;omega
     · simp at hcm)
    (fun _=>hX') (fun _=>hY')
  | true=>rfl
 | cons cm rest ih =>
  intro x1 y1 sHi d0 hnt hsHi hd0 hall hremAll hx1 hy1
  obtain ⟨⟨κ,hκ,hca,hcb⟩,_,_⟩:=hnt cm (by simp)
  have hsuba:∀ e∈cm.a,e∈rem:=fun e he=>(hca e he).1
  have hsubb:∀ e∈cm.b,e∈rem:=fun e he=>(hcb e he).1
  have hrest:∀ cm'∈rest,v6 rem (fun z=>if c z=0 then 0 else 1) cm':=fun cm' h'=>hnt cm' (by simp [h'])
  change (stA (Q0 cm.a) fun xa=>stA (P8 cm.a) fun ya =>
   stA (Q0 cm.b) fun xb=>stA (P8 cm.b) fun yb =>
   fun x1 y1 sHi d0 =>
    selectBool
     (stA (lor x1 xb) fun x1'=>stA (lor y1 yb) fun y1'=>c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest x1' y1' (b4 cm.b sHi) (b4 cm.a d0))
     true
     (stA (lor x1 xa) fun x1'=>stA (lor y1 ya) fun y1'=>c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest x1' y1' (b4 cm.a sHi) (b4 cm.b d0))) x1 y1 sHi d0=true
  simp only [m5,bR]
  have hc_of_0:∀ e∈rem,(if c e.w.tt=0 then 0 else 1)=0->c e.w.tt=0:=fun e _ h=>by
   by_contra hne;rw [ite_eq_right hne] at h;omega
  have hc_of_1:∀ e∈rem,(if c e.w.tt=0 then 0 else 1)=1->c e.w.tt=hi:=fun e he h=>by
   have hne:c e.w.tt≠0:=fun h0=>by rw [ite_eq_left h0] at h;omega
   rcases hKP.2.2 e.w.tt (hmemS e (hremSub e he).1) (hremSub e he).2 with h0 | ⟨_,hhi⟩
   · exact absurd h0 hne
   · exact hhi
  have hκ01:κ=0\/κ=1:=by omega
  rcases hκ01 with rfl | rfl
  ·
    have hsec:c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest
     (lor x1 (Q0 cm.b)) (lor y1 (P8 cm.b)) (b4 cm.b sHi) (b4 cm.a d0)=true:=by
     refine ih (lor x1 (Q0 cm.b)) (lor y1 (P8 cm.b)) (b4 cm.b sHi) (b4 cm.a d0) hrest
      (fun e he=>by rcases a7.1 he with hb | hs;exact ⟨hsubb e hb,hc_of_1 e (hsubb e hb) (by simpa using (hcb e hb).2.2)⟩;exact hsHi e hs)
      (fun e he=>by rcases a7.1 he with ha | hd;exact ⟨hsuba e ha,hc_of_0 e (hsuba e ha) (hca e ha).2.2⟩;exact hd0 e hd)
      (fun e he=>by
       rcases hall e he with hf | hs | hd | ⟨cm',hcm',hmem⟩
       · exact inl hf
       · exact inr (inl (a7.2 (inr hs)))
       · exact inr (inr (inl (a7.2 (inr hd))))
       · rcases List.mem_cons.1 hcm' with rfl | hcm'
         · rcases hmem with ha | hb
           · exact inr (inr (inl (a7.2 (inl ha))))
           · exact inr (inl (a7.2 (inl hb)))
         · exact inr (inr (inr ⟨cm',hcm',hmem⟩)))
      hremAll
      (fun t ht=>by
       change (x1|||Q0 cm.b).testBit t=true at ht;rw [testBit_or,or_eq_true] at ht
       rcases ht with ht | hb
       · exact hx1 t ht
       · obtain ⟨e,heb,het⟩:=P9.1 hb
         exact ⟨e.w.tt,hmemS e (hremSub e (hsubb e heb)).1,hc_of_1 e (hsubb e heb) (by simpa using (hcb e heb).2.2),(hxok e (hremSub e (hsubb e heb)).1).1 t |>.1 het⟩)
      (fun i hi'=>by
       change (y1|||P8 cm.b).testBit i=true at hi';rw [testBit_or,or_eq_true] at hi'
       rcases hi' with hi' | hb
       · exact hy1 i hi'
       · obtain ⟨e,heb,hei⟩:=P7.1 hb
         exact ⟨e.w.tt,hmemS e (hremSub e (hsubb e heb)).1,hc_of_1 e (hsubb e heb) (by simpa using (hcb e heb).2.2),(hxok e (hremSub e (hsubb e heb)).1).2 i |>.1 hei⟩)
    rw [hsec];cases c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest
     (lor x1 (Q0 cm.a)) (lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0) <;> rfl
  ·
    have hfst:c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest
     (lor x1 (Q0 cm.a)) (lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0)=true:=by
     refine ih (lor x1 (Q0 cm.a)) (lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0) hrest
      (fun e he=>by rcases a7.1 he with ha | hs;exact ⟨hsuba e ha,hc_of_1 e (hsuba e ha) (hca e ha).2.2⟩;exact hsHi e hs)
      (fun e he=>by rcases a7.1 he with hb | hd;exact ⟨hsubb e hb,hc_of_0 e (hsubb e hb) (by simpa using (hcb e hb).2.2)⟩;exact hd0 e hd)
      (fun e he=>by
       rcases hall e he with hf | hs | hd | ⟨cm',hcm',hmem⟩
       · exact inl hf
       · exact inr (inl (a7.2 (inr hs)))
       · exact inr (inr (inl (a7.2 (inr hd))))
       · rcases List.mem_cons.1 hcm' with rfl | hcm'
         · rcases hmem with ha | hb
           · exact inr (inl (a7.2 (inl ha)))
           · exact inr (inr (inl (a7.2 (inl hb))))
         · exact inr (inr (inr ⟨cm',hcm',hmem⟩)))
      hremAll
      (fun t ht=>by
       change (x1|||Q0 cm.a).testBit t=true at ht;rw [testBit_or,or_eq_true] at ht
       rcases ht with ht | ha
       · exact hx1 t ht
       · obtain ⟨e,hea,het⟩:=P9.1 ha
         exact ⟨e.w.tt,hmemS e (hremSub e (hsuba e hea)).1,hc_of_1 e (hsuba e hea) (hca e hea).2.2,(hxok e (hremSub e (hsuba e hea)).1).1 t |>.1 het⟩)
      (fun i hi'=>by
       change (y1|||P8 cm.a).testBit i=true at hi';rw [testBit_or,or_eq_true] at hi'
       rcases hi' with hi' | ha
       · exact hy1 i hi'
       · obtain ⟨e,hea,hei⟩:=P7.1 ha
         exact ⟨e.w.tt,hmemS e (hremSub e (hsuba e hea)).1,hc_of_1 e (hsuba e hea) (hca e hea).2.2,(hxok e (hremSub e (hsuba e hea)).1).2 i |>.1 hei⟩)
    rw [hfst];rfl
lemma l7 {xs:List X} {e:X}:e∈e5 xs ↔ e∈xs/\e.x=0:=by
 induction xs with
 | nil=>simp [e5]
 | cons a rest ih =>
  change e∈@Bool.rec (fun _=>List X) (e5 rest) (a::e5 rest) (Nat.beq a.x 0) ↔ _
  cases h0:Nat.beq a.x 0 with
  | true =>
   have ha0:a.x=0:=eq_of_beq_eq_true h0
   simp only [mem_cons,ih]
   constructor
   · rintro (rfl | ⟨h1,h2⟩);exact ⟨inl rfl,ha0⟩;exact ⟨inr h1,h2⟩
   · rintro ⟨rfl | h1,h2⟩;exact inl rfl;exact inr ⟨h1,h2⟩
  | false =>
   have ha0:a.x≠0:=fun h=>by rw [h,beq_refl] at h0;simp at h0
   simp only [ih,mem_cons]
   constructor
   · rintro ⟨h1,h2⟩;exact ⟨inr h1,h2⟩
   · rintro ⟨rfl | h1,h2⟩;exact absurd h2 ha0;exact ⟨h1,h2⟩
lemma A8 {r:List X} {col:ℕ->ℕ} :
 ∀ (cs:List Cm) (free:List X) (nt:List Cm),
  (∀ e∈free,e∈r) ->
  (∀ c∈cs,v6 r col c)->g7 cs ->
  (∀ c∈nt,v6 r col c/\c.b≠[])->g7 nt ->
  (∀ c1∈cs,∀ c2∈nt,∀ e1∈c1.a++c1.b,∀ e2∈c2.a++c2.b,j8 e1 e2=false) ->
  let pr:=A9 cs free nt
  (∀ e∈pr.1,e∈r)/\(∀ e∈free,e∈pr.1) /\
  (∀ c∈cs,c.b=[]->∀ e∈c.a,e∈pr.1) /\
  (∀ c∈cs,c.b≠[]->c∈pr.2)/\(∀ c∈nt,c∈pr.2) /\
  (∀ c∈pr.2,v6 r col c/\c.b≠[])/\g7 pr.2:=by
 intro cs
 induction cs with
 | nil =>
  intro free nt hfr _ _ hnt hntd _
  exact ⟨hfr,fun _ h=>h,by simp,by simp,fun _ h=>h,hnt,hntd⟩
 | cons c rest ih =>
  intro free nt hfr hcs hcsd hnt hntd hcross
  have hc:=hcs c (by simp)
  have hrest:∀ c'∈rest,v6 r col c':=fun c' hc'=>hcs c' (by simp [hc'])
  rw [g7,pairwise_cons] at hcsd
  rcases c with ⟨ca,cb⟩
  cases cb with
  | nil =>
   have hfr':∀ e∈b4 ca free,e∈r:=fun e he=>by
    rcases a7.1 he with h1 | h2
    · obtain ⟨⟨_,_,hca,_⟩,_⟩:=hc;exact (hca e h1).1
    · exact hfr e h2
   obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (b4 ca free) nt hfr' hrest hcsd.2 hnt hntd
    (fun c1 hc1 c2 hc2=>hcross c1 (by simp [hc1]) c2 hc2)
   refine ⟨q1,fun e he=>q2 e (a7.2 (inr he)),?_,?_,q5,q6,q7⟩
   · intro c' hc' hc'b e he
     rcases List.mem_cons.1 hc' with rfl | hc'
     · exact q2 e (a7.2 (inl he))
     · exact q3 c' hc' hc'b e he
   · intro c' hc' hc'b
     rcases List.mem_cons.1 hc' with rfl | hc'
     · exact absurd rfl hc'b
     · exact q4 c' hc' hc'b
  | cons b1 tb =>
   have hcne:(b1::tb)≠[]:=by simp
   have hnt':∀ c'∈(⟨ca,b1::tb⟩:Cm)::nt,v6 r col c'/\c'.b≠[]:=fun c' hc' =>
    (List.mem_cons.1 hc').elim (fun e=>e▸⟨hc,hcne⟩) (hnt c')
   have hntd':g7 (⟨ca,b1::tb⟩::nt):=List.pairwise_cons.2 ⟨fun c2 hc2=>hcross ⟨ca,b1::tb⟩ (by simp) c2 hc2,hntd⟩
   have hcross':∀ c1∈rest,∀ c2∈(⟨ca,b1::tb⟩:Cm)::nt,∀ e1∈c1.a++c1.b,∀ e2∈c2.a++c2.b,j8 e1 e2=false:=by
    intro c1 hc1 c2 hc2 e1 he1 e2 he2
    rcases List.mem_cons.1 hc2 with rfl | hc2
    · rw [l4];exact hcsd.1 c1 hc1 e2 he2 e1 he1
    · exact hcross c1 (by simp [hc1]) c2 hc2 e1 he1 e2 he2
   obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih free (⟨ca,b1::tb⟩::nt) hfr hrest hcsd.2 hnt' hntd' hcross'
   refine ⟨q1,q2,?_,?_,fun c' hc'=>q5 c' (by simp [hc']),q6,q7⟩
   · intro c' hc' hc'b
     rcases List.mem_cons.1 hc' with rfl | hc'
     · exact absurd hc'b hcne
     · exact q3 c' hc' hc'b
   · intro c' hc' hc'b
     rcases List.mem_cons.1 hc' with rfl | hc'
     · exact q5 ⟨ca,b1::tb⟩ (by simp)
     · exact q4 c' hc' hc'b
lemma A1 {col:ℕ->ℕ}:∀ (xs r:List X) (cs:List Cm),(∀ w∈xs,col w.w.tt ≤ 1)->(∀ e1∈xs++r,∀ e2∈xs++r,e1.w.tt=e2.w.tt->e1=e2)->(∀ e∈xs++r,e.x≠0->j8 e e=true)->(∀ c∈cs,v6 r col c)->g7 cs->(∀ e∈r,e.x≠0->∃ c∈cs,e∈c.a\/e∈c.b)->(∀ w∈xs,∀ w'∈r,w.x≠0->w'.x≠0->j8 w w'=true->col w.w.tt≠col w'.w.tt)->xs.Pairwise (fun a b=>a.x≠0->b.x≠0->j8 b a=true->col b.w.tt≠col a.w.tt)->∃ cs',(∀ k:List Cm->Bool,@List.rec _ (fun _=>List Cm->Bool) k (fun f _ ih cs=>selectBool (D8 ih f cs [f] [] []) (ih cs) (Nat.beq f.x 0)) xs cs=k cs')/\(∀ c∈cs',v6 (xs++r) col c)/\g7 cs'/\(∀ e∈xs++r,e.x≠0->∃ c∈cs',e∈c.a\/e∈c.b):=by
 intro xs
 induction xs with
 | nil=>intro r cs _ _ _ h2 h2d hcov _ _;exact ⟨cs,fun _=>rfl,h2,h2d,hcov⟩
 | cons f xs ih =>
  intro r cs h1 hinj hrefl h2 h2d hcov h3 h4
  rw [pairwise_cons] at h4
  have hinj':∀ e1∈xs++(f::r),∀ e2∈xs++(f::r),e1.w.tt=e2.w.tt->e1=e2:=fun e1 he1 e2 he2 =>
   hinj e1 (by simp at he1 ⊢;tauto) e2 (by simp at he2 ⊢;tauto)
  have hrefl':∀ e∈xs++(f::r),e.x≠0->j8 e e=true:=fun e he=>hrefl e (by simp at he ⊢;tauto)
  have mv:∀ x,x∈xs++(f::r) ↔ x∈(f::xs)++r:=fun x=>by simp;tauto
  have liftCm:∀ {c:Cm},v6 (xs++(f::r)) col c->v6 ((f::xs)++r) col c:=fun {c} h=>by
   obtain ⟨⟨κ,hκ,ha,hb⟩,rest⟩:=h
   exact ⟨⟨κ,hκ,fun e he=>by obtain ⟨q1,q2,q3⟩:=ha e he;exact ⟨(mv e).1 q1,q2,q3⟩,
    fun e he=>by obtain ⟨q1,q2,q3⟩:=hb e he;exact ⟨(mv e).1 q1,q2,q3⟩⟩,rest⟩
  cases h0:Nat.beq f.x 0 with
  | true =>
   have hfx0:f.x=0:=eq_of_beq_eq_true h0
   have liftC:∀ c∈cs,v6 (f::r) col c:=fun c hc=>by
    obtain ⟨⟨κ,hκ,ha,hb⟩,hrest⟩:=h2 c hc
    exact ⟨⟨κ,hκ,fun e he=>by obtain ⟨q1,q2,q3⟩:=ha e he;exact ⟨by simp [q1],q2,q3⟩,
     fun e he=>by obtain ⟨q1,q2,q3⟩:=hb e he;exact ⟨by simp [q1],q2,q3⟩⟩,hrest⟩
   have hcov':∀ e∈f::r,e.x≠0->∃ c∈cs,e∈c.a\/e∈c.b:=fun e he hex=>by
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd hfx0 hex
    · exact hcov e he hex
   obtain ⟨cs',hk,hcm,hd,hcov2⟩:=ih (f::r) cs (fun x hx=>h1 x (by simp [hx])) hinj' hrefl' liftC h2d hcov'
    (fun x hx w' hw'=>by
     simp only [mem_cons] at hw';rcases hw' with rfl | hw'
     · intro _ hfx;exact absurd hfx0 hfx
     · exact h3 x (by simp [hx]) w' hw') h4.2
   refine ⟨cs',fun k=>?_,fun c hc=>liftCm (hcm c hc),hd,fun e he hex=>hcov2 e ((mv e).2 he) hex⟩
   change selectBool _ _ (Nat.beq f.x 0)=_
   rw [h0];exact hk k
  | false =>
   have hfx:f.x≠0:=fun e=>by rw [e,beq_refl] at h0;simp at h0
   have hf1:col f.w.tt ≤ 1:=h1 f (by simp)
   have hstep:∀ (cs0:List Cm) (S O:List X) (Q:List Cm),
    (∀ c∈cs0,v6 r col c)->g7 cs0 ->
    (∀ c∈Q,v6 (f::r) col c)->g7 Q ->
    (∀ c1∈cs0,∀ c2∈Q,∀ e1∈c1.a++c1.b,∀ e2∈c2.a++c2.b,j8 e1 e2=false) ->
    (∀ e∈S,e∈f::r/\e.x≠0/\col e.w.tt=col f.w.tt) ->
    (∀ e∈O,e∈f::r/\e.x≠0/\col e.w.tt=1 - col f.w.tt) ->
    S.Nodup->O.Nodup->f∈S ->
    (O=[]->S=[f]) ->
    (O≠[]->(∀ e∈S,∃ e'∈O,j8 e e'=true)/\(∀ e'∈O,∃ e∈S,j8 e e'=true)) ->
    (∀ c∈cs0,∀ e1∈c.a++c.b,(∀ e2∈O,j8 e1 e2=false)/\(∀ e2∈S,e2≠f->j8 e1 e2=false)) ->
    (∀ c∈Q,∀ e1∈c.a++c.b,∀ e2∈S++O,j8 e1 e2=false) ->
    (∀ e∈f::r,e.x≠0->e∈S\/e∈O\/(∃ c∈cs0,e∈c.a\/e∈c.b)\/(∃ c∈Q,e∈c.a\/e∈c.b)) ->
    ∃ cs',(∀ k:List Cm->Bool,D8 k f cs0 S O Q=k cs') /\
     (∀ c∈cs',v6 (f::r) col c)/\g7 cs' /\
     (∀ e∈f::r,e.x≠0->∃ c∈cs',e∈c.a\/e∈c.b):=by
    intro cs0
    induction cs0 with
    | nil =>
     intro S O Q _ _ hQ hQd _ hS hO hSnd hOnd hfS hO0 hO1 _ hQSO hcov0
     refine ⟨⟨S,O⟩::Q,fun _=>rfl,?_,?_,?_⟩
     · intro c hc;rcases List.mem_cons.1 hc with rfl | hc
       · exact ⟨⟨col f.w.tt,hf1,hS,hO⟩,⟨fun h0'=>⟨f,hO0 h0'⟩,hO1⟩,hSnd,hOnd⟩
       · exact hQ c hc
     · rw [g7,pairwise_cons]
       exact ⟨fun c2 hc2 e1 he1 e2 he2=>by rw [l4];exact hQSO c2 hc2 e2 he2 e1 he1,hQd⟩
     · intro e he hex
       rcases hcov0 e he hex with h | h | ⟨c,hc,_⟩ | ⟨c,hc,hce⟩
       · exact ⟨⟨S,O⟩,by simp,inl h⟩
       · exact ⟨⟨S,O⟩,by simp,inr h⟩
       · simp at hc
       · exact ⟨c,by simp [hc],hce⟩
    | cons c cs0 ih0 =>
     intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO hcov0
     have hc:=hcs0 c (by simp)
     have hcs':∀ c'∈cs0,v6 r col c':=fun c' h'=>hcs0 c' (by simp [h'])
     rw [g7,pairwise_cons] at hcsd0
     obtain ⟨⟨κ,hκ,ha,hb⟩,⟨hcb0,hcb1⟩,hnda,hndb⟩:=hc
     have hA:g3 f c.a=true->κ=1 - col f.w.tt:=by
      intro h;obtain ⟨x,hx,hhx⟩:=j7.1 h;obtain ⟨xr,xx,xc⟩:=ha x hx
      have:=h3 f (by simp) x xr hfx xx hhx;omega
     have hB:g3 f c.b=true->κ=col f.w.tt:=by
      intro h;obtain ⟨x,hx,hhx⟩:=j7.1 h;obtain ⟨xr,xx,xc⟩:=hb x hx
      have:=h3 f (by simp) x xr hfx xx hhx;omega
     have up:∀ {κ':ℕ} {L:List X},(∀ e∈L,e∈r/\e.x≠0/\col e.w.tt=κ')->∀ e∈L,e∈f::r/\e.x≠0/\col e.w.tt=κ':=by
      intro κ' L h e he;obtain ⟨q1,q2,q3⟩:=h e he;exact ⟨by simp [q1],q2,q3⟩
     have hc_refl:∀ e∈c.a++c.b,j8 e e=true:=by
      intro e he;rw [mem_append] at he
      rcases he with ha' | hb'
      · obtain ⟨er,ex,_⟩:=ha e ha';exact hrefl e (by simp [er]) ex
      · obtain ⟨er,ex,_⟩:=hb e hb';exact hrefl e (by simp [er]) ex
     have hcs_so:∀ c'∈cs0,∀ e1∈c'.a++c'.b,∀ e2∈c.a++c.b,j8 e1 e2=false:=fun c' hc' e1 he1 e2 he2=>by
      rw [l4];exact hcsd0.1 c' hc' e2 he2 e1 he1
     have hdisjO:∀ e∈c.a++c.b,e∉O:=fun e he hm=>by
      have:=(hcsSO c (by simp) e he).1 e hm;rw [hc_refl e he] at this;simp at this
     have hnohit_mem:∀ {L:List X},g3 f L=false->∀ e∈L,j8 f e=false:=by
      intro L hnh e he
      cases h':j8 f e
      · rfl
      · exfalso;have:=j7.2 ⟨e,he,h'⟩;rw [this] at hnh;simp at hnh
     have hdisjS_of_nohit:∀ {L:List X},(∀ e∈L,e∈c.a++c.b)->g3 f L=false->∀ e∈L,e∉S:=by
      intro L hsub hnh e he hm
      by_cases hef:e=f
      · subst hef;have:=hnohit_mem hnh e he;rw [hc_refl e (hsub e he)] at this;simp at this
      · have:=(hcsSO c (by simp) e (hsub e he)).2 e hm hef;rw [hc_refl e (hsub e he)] at this;simp at this
     have hconn_old:∀ {S' O':List X},(∀ e∈S,e∈S')->(∀ e∈O,e∈O') ->
      (∃ e'∈O',j8 f e'=true) ->
      (∀ e∈S,∃ e'∈O',j8 e e'=true)/\(∀ e'∈O,∃ e∈S',j8 e e'=true):=by
      intro S' O' hSS hOO hfe'
      by_cases hO_empty:O=[]
      · subst hO_empty;rw [hO0 rfl]
        exact ⟨fun e he=>by simp at he;subst he;exact hfe',by simp⟩
      · obtain ⟨q1,q2⟩:=hO1 hO_empty
        exact ⟨fun e he=>by obtain ⟨e',he',hh⟩:=q1 e he;exact ⟨e',hOO e' he',hh⟩,
         fun e' he'=>by obtain ⟨e,he,hh⟩:=q2 e' he';exact ⟨e,hSS e he,hh⟩⟩
     cases hha:g3 f c.a with
     | true =>
      have hκe:=hA hha
      have hhb:g3 f c.b=false:=by
       cases h':g3 f c.b
       · rfl
       · exfalso;have:=hB h';omega
      have h1k:1 - κ=col f.w.tt:=by omega
      obtain ⟨x0,hx0,hfx0⟩:=j7.1 hha
      have hc_ne:c.b≠[]->(∀ e∈c.a,∃ e'∈c.b,j8 e e'=true)/\(∀ e'∈c.b,∃ e∈c.a,j8 e e'=true):=hcb1
      have hO_ne:∀ e∈b4 c.b S,∃ e'∈b4 c.a O,j8 e e'=true:=by
       intro e he
       rcases a7.1 he with h1' | h2'
       · have hne:c.b≠[]:=fun e'=>by rw [e'] at h1';simp at h1'
         obtain ⟨e',he',hh⟩:=(hc_ne hne).2 e h1'
         exact ⟨e',a7.2 (inl he'),by rw [l4];exact hh⟩
       · exact (hconn_old (S':=b4 c.b S) (O':=b4 c.a O) (fun e' h=>a7.2 (inr h)) (fun e' h=>a7.2 (inr h)) ⟨x0,a7.2 (inl hx0),hfx0⟩).1 e h2'
      have hS_ne:∀ e'∈b4 c.a O,∃ e∈b4 c.b S,j8 e e'=true:=by
       intro e' he'
       rcases a7.1 he' with h1' | h2'
       · by_cases hne:c.b=[]
         · obtain ⟨u,hu⟩:=hcb0 hne
           rw [hu,List.mem_singleton] at h1' hx0
           subst h1' hx0
           exact ⟨f,a7.2 (inr hfS),hfx0⟩
         · obtain ⟨e,he,hh⟩:=(hc_ne hne).1 e' h1'
           exact ⟨e,a7.2 (inl he),by rw [l4];exact hh⟩
       · exact (hconn_old (S':=b4 c.b S) (O':=b4 c.a O) (fun e' h=>a7.2 (inr h)) (fun e' h=>a7.2 (inr h)) ⟨x0,a7.2 (inl hx0),hfx0⟩).2 e' h2'
      obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 (b4 c.b S) (b4 c.a O) Q hcs' hcsd0.2 hQ hQd
       (fun c1 hc1 c2 hc2=>hcsQ c1 (by simp [hc1]) c2 hc2)
       (fun e he=>(a7.1 he).elim (fun h=>by rw [← h1k];exact up hb e h) (hS e))
       (fun e he=>(a7.1 he).elim (fun h=>by rw [← hκe];exact up ha e h) (hO e))
       (w6 hndb hSnd (hdisjS_of_nohit (fun e h=>mem_append_right _ h) hhb))
       (w6 hnda hOnd (fun e h=>hdisjO e (mem_append_left _ h)))
       (a7.2 (inr hfS))
       (fun h=>by exfalso;have:x0∈b4 c.a O:=a7.2 (inl hx0);rw [h] at this;simp at this)
       (fun _=>⟨hO_ne,hS_ne⟩)
       (fun c' hc' e1 he1=>⟨fun e2 he2=>(a7.1 he2).elim
        (fun h=>hcs_so c' hc' e1 he1 e2 (mem_append_left _ h))
        ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
        fun e2 he2 hne=>(a7.1 he2).elim
         (fun h=>hcs_so c' hc' e1 he1 e2 (mem_append_right _ h))
         (fun h=>(hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
       (fun c' hc' e1 he1 e2 he2=>by
        rw [mem_append] at he2
        rcases he2 with h | h <;> rcases a7.1 h with h1' | h2'
        · rw [l4];exact hcsQ c (by simp) c' hc' e2 (mem_append_right _ h1') e1 he1
        · exact hQSO c' hc' e1 he1 e2 (mem_append_left _ h2')
        · rw [l4];exact hcsQ c (by simp) c' hc' e2 (mem_append_left _ h1') e1 he1
        · exact hQSO c' hc' e1 he1 e2 (mem_append_right _ h2'))
       (fun e he hex=>by
        rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
        · exact inl (a7.2 (inr h))
        · exact inr (inl (a7.2 (inr h)))
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · rcases hce with h1' | h2'
            · exact inr (inl (a7.2 (inl h1')))
            · exact inl (a7.2 (inl h2'))
          · exact inr (inr (inl ⟨c',hc',hce⟩))
        · exact inr (inr (inr ⟨c',hc',hce⟩)))
      refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
      change selectBool _
       (selectBool (D8 k f cs0 (b4 c.b S) (b4 c.a O) Q) false (g3 f c.b))
       (g3 f c.a)=k cs'
      rw [hha,hhb];exact hk k
     | false =>
      cases hhb:g3 f c.b with
      | true =>
       have hκe:=hB hhb
       have h1k:1 - κ=1 - col f.w.tt:=by omega
       obtain ⟨x0,hx0,hfx0⟩:=j7.1 hhb
       have hne:c.b≠[]:=fun e'=>by rw [e'] at hx0;simp at hx0
       have hO_ne:∀ e∈b4 c.a S,∃ e'∈b4 c.b O,j8 e e'=true:=by
        intro e he
        rcases a7.1 he with h1' | h2'
        · obtain ⟨e',he',hh⟩:=(hcb1 hne).1 e h1'
          exact ⟨e',a7.2 (inl he'),hh⟩
        · exact (hconn_old (S':=b4 c.a S) (O':=b4 c.b O) (fun e' h=>a7.2 (inr h)) (fun e' h=>a7.2 (inr h)) ⟨x0,a7.2 (inl hx0),hfx0⟩).1 e h2'
       have hS_ne:∀ e'∈b4 c.b O,∃ e∈b4 c.a S,j8 e e'=true:=by
        intro e' he'
        rcases a7.1 he' with h1' | h2'
        · obtain ⟨e,he,hh⟩:=(hcb1 hne).2 e' h1'
          exact ⟨e,a7.2 (inl he),hh⟩
        · exact (hconn_old (S':=b4 c.a S) (O':=b4 c.b O) (fun e' h=>a7.2 (inr h)) (fun e' h=>a7.2 (inr h)) ⟨x0,a7.2 (inl hx0),hfx0⟩).2 e' h2'
       obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 (b4 c.a S) (b4 c.b O) Q hcs' hcsd0.2 hQ hQd
        (fun c1 hc1 c2 hc2=>hcsQ c1 (by simp [hc1]) c2 hc2)
        (fun e he=>(a7.1 he).elim (fun h=>by rw [← hκe];exact up ha e h) (hS e))
        (fun e he=>(a7.1 he).elim (fun h=>by rw [← h1k];exact up hb e h) (hO e))
        (w6 hnda hSnd (hdisjS_of_nohit (fun e h=>mem_append_left _ h) hha))
        (w6 hndb hOnd (fun e h=>hdisjO e (mem_append_right _ h)))
        (a7.2 (inr hfS))
        (fun h=>by exfalso;have:x0∈b4 c.b O:=a7.2 (inl hx0);rw [h] at this;simp at this)
        (fun _=>⟨hO_ne,hS_ne⟩)
        (fun c' hc' e1 he1=>⟨fun e2 he2=>(a7.1 he2).elim
         (fun h=>hcs_so c' hc' e1 he1 e2 (mem_append_right _ h))
         ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
         fun e2 he2 hne=>(a7.1 he2).elim
          (fun h=>hcs_so c' hc' e1 he1 e2 (mem_append_left _ h))
          (fun h=>(hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
        (fun c' hc' e1 he1 e2 he2=>by
         rw [mem_append] at he2
         rcases he2 with h | h <;> rcases a7.1 h with h1' | h2'
         · rw [l4];exact hcsQ c (by simp) c' hc' e2 (mem_append_left _ h1') e1 he1
         · exact hQSO c' hc' e1 he1 e2 (mem_append_left _ h2')
         · rw [l4];exact hcsQ c (by simp) c' hc' e2 (mem_append_right _ h1') e1 he1
         · exact hQSO c' hc' e1 he1 e2 (mem_append_right _ h2'))
        (fun e he hex=>by
         rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
         · exact inl (a7.2 (inr h))
         · exact inr (inl (a7.2 (inr h)))
         · rcases List.mem_cons.1 hc' with rfl | hc'
           · rcases hce with h1' | h2'
             · exact inl (a7.2 (inl h1'))
             · exact inr (inl (a7.2 (inl h2')))
           · exact inr (inr (inl ⟨c',hc',hce⟩))
         · exact inr (inr (inr ⟨c',hc',hce⟩)))
       refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
       change selectBool
        (selectBool _ (D8 k f cs0 (b4 c.a S) (b4 c.b O) Q) (g3 f c.b))
        _ (g3 f c.a)=k cs'
       rw [hha,hhb];exact hk k
      | false =>
       have hc_up:v6 (f::r) col c:=⟨⟨κ,hκ,up ha,up hb⟩,⟨hcb0,hcb1⟩,hnda,hndb⟩
       have hQ':∀ c'∈c::Q,v6 (f::r) col c':=fun c' hc' =>
        (List.mem_cons.1 hc').elim (fun e=>e▸hc_up) (hQ c')
       have hQd':g7 (c::Q):=List.pairwise_cons.2 ⟨fun c2 hc2=>hcsQ c (by simp) c2 hc2,hQd⟩
       have hcsQ':∀ c1∈cs0,∀ c2∈c::Q,∀ e1∈c1.a++c1.b,∀ e2∈c2.a++c2.b,j8 e1 e2=false:=fun c1 hc1 c2 hc2 e1 he1 e2 he2=>by
        rcases List.mem_cons.1 hc2 with rfl | hc2
        · exact hcs_so c1 hc1 e1 he1 e2 he2
        · exact hcsQ c1 (by simp [hc1]) c2 hc2 e1 he1 e2 he2
       have hQSO':∀ c'∈c::Q,∀ e1∈c'.a++c'.b,∀ e2∈S++O,j8 e1 e2=false:=fun c' hc' e1 he1 e2 he2=>by
        rcases List.mem_cons.1 hc' with rfl | hc'
        · rw [mem_append] at he2
          rcases he2 with hS' | hO'
          · by_cases hef:e2=f
            · subst hef;rw [l4]
              rw [mem_append] at he1
              exact he1.elim (hnohit_mem hha e1) (hnohit_mem hhb e1)
            · exact (hcsSO c' (by simp) e1 he1).2 e2 hS' hef
          · exact (hcsSO c' (by simp) e1 he1).1 e2 hO'
        · exact hQSO c' hc' e1 he1 e2 he2
       obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 S O (c::Q) hcs' hcsd0.2 hQ' hQd' hcsQ' hS hO hSnd hOnd hfS hO0 hO1
        (fun c' hc'=>hcsSO c' (by simp [hc'])) hQSO'
        (fun e he hex=>by
         rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
         · exact inl h
         · exact inr (inl h)
         · rcases List.mem_cons.1 hc' with rfl | hc'
           · exact inr (inr (inr ⟨c',by simp,hce⟩))
           · exact inr (inr (inl ⟨c',hc',hce⟩))
         · exact inr (inr (inr ⟨c',by simp [hc'],hce⟩)))
       refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
       change selectBool
        (selectBool (D8 k f cs0 S O (c::Q)) _ (g3 f c.b))
        _ (g3 f c.a)=k cs'
       rw [hha,hhb];exact hk k
   obtain ⟨cs1,hk1,hcm1,hd1,hcov1⟩:=hstep cs [f] [] [] h2 h2d (by simp) (by simp [g7]) (by simp)
    (fun e he=>by simp at he;subst he;exact ⟨by simp,hfx,rfl⟩)
    (by simp) (by simp) (by simp) (by simp) (fun _=>rfl) (by simp)
    (fun c hc e1 he1=>⟨by simp,fun e2 he2 hne=>by simp at he2;exact absurd he2 hne⟩)
    (by simp)
    (fun e he hex=>by
     rcases List.mem_cons.1 he with rfl | he
     · exact inl (by simp)
     · exact inr (inr (inl (hcov e he hex))))
   obtain ⟨cs2,hk2,hcm2,hd2,hcov2⟩:=ih (f::r) cs1 (fun x hx=>h1 x (by simp [hx])) hinj' hrefl' hcm1 hd1 hcov1
    (fun x hx w' hw' hxx hwx hh=>by
     rcases List.mem_cons.1 hw' with rfl | hw'
     · exact h4.1 x hx hfx hxx hh
     · exact h3 x (by simp [hx]) w' hw' hxx hwx hh) h4.2
   refine ⟨cs2,fun k=>?_,fun c hc=>liftCm (hcm2 c hc),hd2,fun e he hex=>hcov2 e ((mv e).2 he) hex⟩
   change selectBool (D8 _ f cs [f] [] []) _ (Nat.beq f.x 0)=_
   rw [h0,hk1];exact hk2 k
lemma v5 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P true hi f env c Pi) {mode:Bool} {v:List W} {xs prom rem:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hremSub:∀ u∈rem,u∈xs/\u.w.tt∉P) (hremAll:∀ y∈S,y∉P->∃ e∈rem,e.w.tt=y) (hndR:(rem.map (fun e=>e.w.tt)).Nodup):u0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom rem rem []=true:=by
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸mem_map_of_mem he,rfl⟩
 have hpwR:rem.Pairwise (fun a b=>a.w.tt≠b.w.tt):=List.pairwise_map.1 hndR
 have hinj:∀ e1∈rem,∀ e2∈rem,e1.w.tt=e2.w.tt->e1=e2:=k9 hndR
 have hrefl:∀ e∈rem,e.x≠0->j8 e e=true:=fun e he=>M4 (hxok e (hremSub e he).1)
 set col':ℕ->ℕ:=fun z=>if c z=0 then 0 else 1
 have hcol_ne:∀ {a b:X},a∈rem->b∈rem->a.w.tt≠b.w.tt->j8 b a=true->col' b.w.tt≠col' a.w.tt:=by
  intro a b ha hb hab hh
  have hne:=hKP.1.ht_ne (hmemS b (hremSub b hb).1) (hmemS a (hremSub a ha).1) hab.symm
   (n6 (hxok b (hremSub b hb).1) (hxok a (hremSub a ha).1) hh)
  rcases hKP.2.2 a.w.tt (hmemS a (hremSub a ha).1) (hremSub a ha).2 with ha0 | ⟨_,hahi⟩ <;>
  rcases hKP.2.2 b.w.tt (hmemS b (hremSub b hb).1) (hremSub b hb).2 with hb0 | ⟨_,hbhi⟩
  · exact absurd (hb0.trans ha0.symm) hne
  · have h1:=hKP.2.1 rfl;dsimp only [col'];rw [ha0,hbhi,ite_eq_right (by omega),ite_eq_left rfl];omega
  · have h1:=hKP.2.1 rfl;dsimp only [col'];rw [hahi,hb0,ite_eq_left rfl,ite_eq_right (by omega)];omega
  · exact absurd (hbhi.trans hahi.symm) hne
 obtain ⟨cs,hcs_eq,hcs_ok,hcs_disj,hcs_cov⟩:=A1 (col:=col') rem [] []
  (fun w _=>by dsimp only [col'];split_ifs <;> omega)
  (fun e1 h1 e2 h2=>hinj e1 (by simpa using h1) e2 (by simpa using h2))
  (fun e he=>hrefl e (by simpa using he))
  (by simp) (by simp [g7]) (by simp) (by simp)
  (hpwR.imp_of_mem fun {a b} ha hb hab _ _ hh=>hcol_ne ha hb hab hh)
 rw [List.append_nil] at hcs_ok hcs_cov
 unfold u0;rw [hcs_eq]
 have hcs_cov':∀ e∈rem,e.x≠0->∃ cm∈cs,e∈cm.a\/e∈cm.b:=hcs_cov
 obtain ⟨q1,q2,q3,q4,_,q6,_⟩:=A8 cs (e5 rem) []
  (fun e he=>(l7.1 he).1) hcs_ok hcs_disj (by simp) (by simp [g7]) (by simp)
 set pr:=A9 cs (e5 rem) []
 have hall:∀ e∈rem,e∈pr.1\/e∈([]:List X)\/e∈([]:List X)\/∃ cm∈pr.2,e∈cm.a\/e∈cm.b:=by
  intro e he
  by_cases hx0:e.x=0
  · exact inl (q2 e (l7.2 ⟨he,hx0⟩))
  · obtain ⟨cm,hcm,hecm⟩:=hcs_cov' e he hx0
    by_cases hcb:cm.b=[]
    · rcases hecm with ha | hb
      · exact inl (q3 cm hcm hcb e ha)
      · rw [hcb] at hb;simp at hb
    · exact inr (inr (inr ⟨cm,q4 cm hcm hcb,hecm⟩))
 change @List.rec _ (fun _=>Bool) true (fun _ _ _=>c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom pr.1 pr.2 0 0 [] []) pr.2=true
 cases hpr2:pr.2 with
 | nil=>rfl
 | cons _ _ =>
  dsimp only
  rw [← hpr2]
  exact m2 hKP hrep hmap hxok haux hpromSub hpromCov hremSub q1 pr.2 0 0 [] []
   (fun cm hcm=>(q6 cm hcm).1) (by simp) (by simp) hall hremAll
   (fun _ h=>by simp at h) (fun _ h=>by simp at h)
lemma u6 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P false hi f env c Pi) {mode:Bool} {v:List W} {xs prom def0:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hd0Sub:∀ u∈def0,u∈xs/\u.w.tt∉P) (hd0All:∀ y∈S,y∉P->∃ u∈def0,u.w.tt=y):y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom def0=true:=by
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸mem_map_of_mem he,rfl⟩
 cases mode with
 | true=>rfl
 | false =>
  unfold y8;simp only [bR,Bool.cond_false]
  have hauxX:∀ e∈xs,e.w.aux=c6 false fm e.w.tt:=fun e he=>haux e.w (hmap▸mem_map_of_mem he)
  have hd0:∀ u∈def0,u∈xs/\c u.w.tt=0:=fun u hu=>by
   have h1:=hd0Sub u hu
   rcases hKP.2.2 u.w.tt (hmemS u h1.1) h1.2 with h0 | ⟨habs,_⟩
   · exact ⟨h1.1,h0⟩
   · exact Bool.noConfusion habs
  exact q9 hKP hmemS hxok hauxX hpromSub hpromCov hd0
   (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)
   (fun y hyS hnotP _=>by simpa using hd0All y hyS hnotP)
   (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)
lemma t9 {tm fm:ℕ} {S:Finset ℕ} {a hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S {a} false hi f env c Pi) {mode:Bool} {v:List W} {xs:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt):c9 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) a xs=true:=by
 obtain ⟨h1,h2,h3,h4,_⟩:=w9 a xs
 have hmemX:∀ y∈S,∃ u∈xs,u.w.tt=y:=fun y hy=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hy
  obtain ⟨u,huxs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
  exact ⟨u,huxs,rfl⟩
 cases mode with
 | true=>rfl
 | false =>
  unfold c9;simp only [bR,Bool.cond_false]
  exact u6 (mode:=false) hKP hrep hmap hxok haux
   (fun u hu=>(h1 u hu).1)
   (fun y hyS hyP=>by
    obtain ⟨u,huxs,rfl⟩:=hmemX y hyS
    exact ⟨u,h3 u huxs (by simpa using hyP),rfl⟩)
   (fun u hu=>⟨(h2 u hu).1,by simpa using (h2 u hu).2⟩)
   (fun y hyS hyP=>by
    obtain ⟨u,huxs,rfl⟩:=hmemX y hyS
    exact ⟨u,h4 u huxs (by simpa using hyP),rfl⟩)
lemma C1 {tm fm:ℕ} {S:Finset ℕ} {a b hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S ({a,b}:Finset ℕ) false hi f env c Pi) {mode:Bool} {v:List W} {xs:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt):k4 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) a b xs=true:=by
 obtain ⟨h1,h2,h3,h4,_⟩:=w8 a b xs
 have hmemX:∀ y∈S,∃ u∈xs,u.w.tt=y:=fun y hy=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hy
  obtain ⟨u,huxs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
  exact ⟨u,huxs,rfl⟩
 cases mode with
 | true=>rfl
 | false =>
  unfold k4;simp only [bR,Bool.cond_false]
  exact u6 (mode:=false) hKP hrep hmap hxok haux
   (fun u hu=>(h1 u hu).1)
   (fun y hyS hyP=>by
    obtain ⟨u,huxs,rfl⟩:=hmemX y hyS
    exact ⟨u,h3 u huxs (by simpa using hyP),rfl⟩)
   (fun u hu=>⟨(h2 u hu).1,by simp [(h2 u hu).2.1,(h2 u hu).2.2]⟩)
   (fun y hyS hyP=>by
    obtain ⟨u,huxs,rfl⟩:=hmemX y hyS
    have hnea:u.w.tt≠a:=fun e=>hyP (by simp [e])
    have hneb:u.w.tt≠b:=fun e=>hyP (by simp [e])
    exact ⟨u,h4 u huxs hnea hneb,rfl⟩)
lemma t8 {tm fm:ℕ} {S:Finset ℕ} {a hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S {a} true hi f env c Pi) {mode:Bool} {v:List W} {xs:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt):c8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) a xs=true:=by
 obtain ⟨h1,h2,h3,h4,h5⟩:=w9 a xs
 have hndX:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,map_map];rfl
  rw [this];exact hrep.1
 have hmemX:∀ y∈S,∃ u∈xs,u.w.tt=y:=fun y hy=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hy
  obtain ⟨u,huxs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
  exact ⟨u,huxs,rfl⟩
 unfold c8
 exact v5 hKP hrep hmap hxok haux
  (fun u hu=>(h1 u hu).1)
  (fun y hyS hyP=>by obtain ⟨u,huxs,rfl⟩:=hmemX y hyS;exact ⟨u,h3 u huxs (by simpa using hyP),rfl⟩)
  (fun u hu=>⟨(h2 u hu).1,by simpa using (h2 u hu).2⟩)
  (fun y hyS hyP=>by obtain ⟨u,huxs,rfl⟩:=hmemX y hyS;exact ⟨u,h4 u huxs (by simpa using hyP),rfl⟩)
  (hndX.sublist h5)
lemma C0 {tm fm:ℕ} {S:Finset ℕ} {a b hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S ({a,b}:Finset ℕ) true hi f env c Pi) {mode:Bool} {v:List W} {xs:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt):j9 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) a b xs=true:=by
 obtain ⟨h1,h2,h3,h4,h5⟩:=w8 a b xs
 have hndX:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,map_map];rfl
  rw [this];exact hrep.1
 have hmemX:∀ y∈S,∃ u∈xs,u.w.tt=y:=fun y hy=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hy
  obtain ⟨u,huxs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
  exact ⟨u,huxs,rfl⟩
 unfold j9
 exact v5 hKP hrep hmap hxok haux
  (fun u hu=>(h1 u hu).1)
  (fun y hyS hyP=>by obtain ⟨u,huxs,rfl⟩:=hmemX y hyS;exact ⟨u,h3 u huxs (by simpa using hyP),rfl⟩)
  (fun u hu=>⟨(h2 u hu).1,by simp [(h2 u hu).2.1,(h2 u hu).2.2]⟩)
  (fun y hyS hyP=>by
   obtain ⟨u,huxs,rfl⟩:=hmemX y hyS
   have hnea:u.w.tt≠a:=fun e=>hyP (by simp [e])
   have hneb:u.w.tt≠b:=fun e=>hyP (by simp [e])
   exact ⟨u,h4 u huxs hnea hneb,rfl⟩)
  (hndX.sublist h5)
lemma B2 {tm fm a c:ℕ} {S:Finset ℕ}:∀ (xs m:List X),(xs.map (fun e=>e.w.tt)).Nodup->(∀ e∈xs,∀ u∈m,e.w.tt≠u.w.tt)->(∀ e∈xs,e.w.tt∈S/\w7 tm fm S e)->(∀ e∈m,e.w.tt∈S/\w7 tm fm S e/\e.w.tt≠a/\e.w.tt≠c)->e4 a c xs m=false->A2 tm fm S a c:=by
 intro xs
 induction xs with
 | nil=>intro m _ _ _ _ h;simp [e4] at h
 | cons f rest ih =>
  intro m hnd hdisj hxs hm h
  rw [List.map_cons,List.nodup_cons] at hnd
  have hrest_xs:∀ e∈rest,e.w.tt∈S/\w7 tm fm S e:=fun e he=>hxs e (by simp [he])
  have hrest_disj:∀ e∈rest,∀ u∈m,e.w.tt≠u.w.tt:=fun e he=>hdisj e (by simp [he])
  change @Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) (e4 a c rest (f::m)) false (g3 f m))
     (e4 a c rest m) (Nat.beq f.x 0))
    (e4 a c rest m) (Nat.beq f.w.tt c))
   (e4 a c rest m) (Nat.beq f.w.tt a)=false at h
  cases ha:Nat.beq f.w.tt a with
  | true=>rw [ha] at h;exact ih m hnd.2 hrest_disj hrest_xs hm h
  | false =>
   have hfa:f.w.tt≠a:=fun eq=>by rw [eq,Nat.beq_refl] at ha;simp at ha
   rw [ha] at h
   cases hc:Nat.beq f.w.tt c with
   | true=>rw [hc] at h;exact ih m hnd.2 hrest_disj hrest_xs hm h
   | false =>
    have hfc:f.w.tt≠c:=fun eq=>by rw [eq,Nat.beq_refl] at hc;simp at hc
    rw [hc] at h
    cases hx0:Nat.beq f.x 0 with
    | true=>rw [hx0] at h;exact ih m hnd.2 hrest_disj hrest_xs hm h
    | false =>
     rw [hx0] at h
     cases hh:g3 f m with
     | true =>
      obtain ⟨e,hem,hfe⟩:=j7.1 hh
      obtain ⟨hfS,hfok⟩:=hxs f (by simp)
      obtain ⟨heS,heok,hea,hec⟩:=hm e hem
      exact ⟨f.w.tt,e.w.tt,hfS,heS,hdisj f (by simp) e hem,hfa,hea,hfc,hec,n6 hfok heok hfe⟩
     | false =>
      rw [hh] at h
      refine ih (f::m) hnd.2 ?_ hrest_xs ?_ h
      · intro e he u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · intro eq;exact hnd.1 (List.mem_map.2 ⟨e,he,eq⟩)
        · exact hrest_disj e he u hu
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · obtain ⟨hfS,hfok⟩:=hxs e (by simp);exact ⟨hfS,hfok,hfa,hfc⟩
        · exact hm e he

def I0 (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 4=0/\i / 4 < n
lemma za4 {n:ℕ} {x:ℕ} (h:I0 n x):x=pk n (fun j=>(x.testBit (4 * j)).toNat):=by
 apply eq_of_testBit_eq;intro i
 rw [e6 (fun j _=>by cases x.testBit (4 * j) <;> simp)]
 split_ifs with hi
 · by_cases hm:i % 4=0
   · have he:4 * (i / 4)=i:=by omega
     rw [hm,he];cases x.testBit i <;> simp
   · cases hx:x.testBit i
     · cases x.testBit (4 * (i / 4))
       · simp [zero_testBit]
       · have h1:(1:ℕ).testBit (i % 4)=false:=by
          cases hb:(1:ℕ).testBit (i % 4)
          · rfl
          · exact absurd ((Nat.testBit_one_eq_true_iff_self_eq_zero).1 hb) hm
         simpa using h1.symm
     · exact absurd (h i hx).1 hm
 · cases hx:x.testBit i
   · rfl
   · exact absurd (h i hx).2 hi
lemma G5 {n x y:ℕ} (hx:I0 n x):I0 n (x&&&y) :=
 fun i hi=>hx i (by rw [testBit_and,and_eq_true] at hi;exact hi.1)
lemma J7 {n x y:ℕ} (hx:I0 n x) (hy:I0 n y):I0 n (x|||y) :=
 fun i hi=>by rw [testBit_or,or_eq_true] at hi;exact hi.elim (hx i) (hy i)
lemma P5 (n:ℕ):pk n (fun _=>0)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [pk,ih]
lemma W2 {L:List ℕ} (h:∀ d∈L,d ≤ 1) (i:ℕ):(pL L).testBit i=true ↔ (i % 4=0/\i / 4 < L.length/\L.getD (i / 4) 0=1):=by
 have hlt:∀ j < L.length,L.getD j 0 ≤ 1:=fun j hj=>by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];exact h _ (getElem_mem hj)
 rw [W1,e6 (fun j hj=>by have:=hlt j hj;omega)]
 split_ifs with hi
 · have:=hlt (i / 4) hi
   generalize L.getD (i / 4) 0=d at *
   interval_cases d
   · simp
   · simp [Nat.testBit_one_eq_true_iff_self_eq_zero,hi]
 · simp [hi]
lemma P6 {L:List ℕ} (h:∀ d∈L,d ≤ 1):I0 L.length (pL L):=fun i hi=>by
 have:=(W2 h i).1 hi;exact ⟨this.1,this.2.1⟩
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (4 * j)).toNat
lemma G6 (w:W) (j:ℕ):fl w j ≤ 1:=by unfold fl;cases w.c.testBit (4 * j) <;> simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma l5 (w:W) (v:List W) (j:ℕ):cnt (w::v) j=fl w j + cnt v j:=by simp [cnt]
lemma B9 {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:I0 P.length w.a
 pb:I0 P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j < P.length,w.a.testBit (4 * j)=true->w.tt&&&P.getD j 0=0
 cb:∀ j < P.length,w.b.testBit (4 * j)=true->w.tt&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):I0 P.length w.c:=by rw [h.ec];exact J7 h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (4 * j)=true):Cst (P.getD j 0) w.tt:=by
 rw [h.ec,testBit_or,or_eq_true] at hf
 exact hf.elim (fun h1=>inl (h.ca j hj h1)) (fun h1=>inr (h.cb j hj h1))
def Cl (P:List ℕ) (tm k:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop :=
 ∀ j < P.length,∀ q,q + b j < k->¬ Sol Z0 (P.getD j 0) (tm&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure p4 (mode:Bool) (dom mz:ℕ) (P:List ℕ) (tm k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 sub:∀ w∈v,w.tt&&&mz=w.tt
 aux:∀ w∈v,w.aux=c6 mode dom w.tt
 wok:∀ w∈v,WOk P w
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 7)/\Cl P tm k b S/\z=pk P.length (fun j=>8 + b j - cnt v j)
structure Ctx (mode:Bool) (dom mz tm fm g:ℕ) (P:List ℕ):Prop where
 hmode:mode=false
 hmz:mz < 2 ^ a8
 htm:tm=T&&&mz
 hfm:fm=mz^^^tm
 hdom:dom=bif mode then tm else fm
 hT0:tm≠0
 hT1:tm≠mz
 hP:∀ j < P.length,P.getD j 0&&&mz=P.getD j 0/\tm&&&P.getD j 0≠0/\tm&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>8)
lemma K0 {mode:Bool} {dom mz tm fm g k k':ℕ} {P:List ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (X:Ctx mode dom mz tm fm g P) (hr:Rep v S) (hw:∀ w∈v,WOk P w) (hc:Cl P tm k b S) (hm:Min R mz tm k' S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj
 obtain ⟨_,p2,p3⟩:=X.hP j hj
 have hcnt_card:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (4 * j))).length:=by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [l5,ih,filter_cons,fl]
    cases w.c.testBit (4 * j) <;> simp;omega
  rw [e,← length_map W.tt,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [mem_toFinset,mem_map,mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const p2 p3
 have hqb:¬ q + b j < k:=fun h=>hc j hj q h hs
 omega
lemma X4 {mode:Bool} {dom mz tm fm g k k' z:ℕ} {P:List ℕ} {v:List W} {S:Finset ℕ} (X:Ctx mode dom mz tm fm g P) (hr:p4 mode dom mz P tm k z v S) (hm:Min R mz tm k' S) (hk:k' ≤ k):Nat.beq (land z g) g=true:=by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=K0 X hr.rep hr.wok hc hm hk
 change (z&&&g == g)=true
 rw [beq_iff_eq,hz,X.hg,x9 (fun j hj=>by have:=hb j hj;omega)]
 intro j hj;have:=hle j hj;omega
lemma M8 {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (X:Ctx mode dom mz tm fm g P) {f:ℕ->List W->Bool} {z k k':ℕ} {r:List W} {S:Finset ℕ} {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r) (hr:p4 mode dom mz P tm k z r S) (hm:Min R mz tm k' S) (hk:k' ≤ k) (h:M9 f g mk z=false):f z r=false:=by
 simp only [M9,d9,X4 X hr hm hk,hmk] at h
 exact h
def h9 (mode:Bool) (dom:ℕ) (d:Bool) (a c:W):W :=
 let tt:=op d a.tt c.tt
 let x:=bif d then a.a&&&c.a else a.a|||c.a
 let y:=bif d then a.b|||c.b else a.b&&&c.b
 ⟨tt,c6 mode dom tt,x,y,x|||y,0⟩
lemma za9 {mode:Bool} {dom:ℕ} {P:List ℕ} (d:Bool) {a c:W} (ha:WOk P a) (hc:WOk P c):WOk P (h9 mode dom d a c):=by
 cases d with
 | false =>
  refine ⟨J7 ha.pa hc.pa,G5 ha.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
  · change op false a.tt c.tt&&&P.getD j 0=0
    rw [r7]
    simp only [h9,Bool.cond_false,testBit_or,or_eq_true] at h
    rcases h with h | h
    · rw [ha.ca j hj h];simp [op]
    · rw [hc.ca j hj h];simp [op]
  · change op false a.tt c.tt&&&P.getD j 0=P.getD j 0
    rw [r7]
    simp only [h9,Bool.cond_false,testBit_and,and_eq_true] at h
    rw [ha.cb j hj h.1,hc.cb j hj h.2];simp [op]
 | true =>
  refine ⟨G5 ha.pa,J7 ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
  · change op true a.tt c.tt&&&P.getD j 0=0
    rw [r7]
    simp only [h9,Bool.cond_true,testBit_and,and_eq_true] at h
    rw [ha.ca j hj h.1,hc.ca j hj h.2];simp [op]
  · change op true a.tt c.tt&&&P.getD j 0=P.getD j 0
    rw [r7]
    simp only [h9,Bool.cond_true,testBit_or,or_eq_true] at h
    rcases h with h | h
    · rw [ha.cb j hj h];apply eq_of_testBit_eq;intro i;simp [op]
    · rw [hc.cb j hj h];apply eq_of_testBit_eq;intro i;simp [op]
lemma V7 (x y:ℕ) (v:List W):∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.tt x || Nat.beq w.tt y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (selectBool (selectBool (rm x y v (fun r=>h (w::r)))
   (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x):Bool)=_
  rw [bR,bR,ih,ih,filter_cons]
  cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp
lemma W9 (o:W) (v:List W) (hv:∀ w∈v,w.tt≠o.tt):∃ r:List W,r.Perm (o::v)/\∀ h,ins o v h=h r:=by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,fun _=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp [hw'])
  have e:∀ h,ins o (w::v) h=bif ble w.tt o.tt then (bif Nat.beq o.tt w.tt then false else h (o::w::v)) else ins o v (fun r=>h (w::r)):=by
   intro h
   change (selectBool (ins o v (fun r=>h (w::r)))
    (selectBool (h (o::w::v)) false (Nat.beq o.tt w.tt)) (ble w.tt o.tt):Bool)=_
   rw [bR,bR]
  cases hb:ble w.tt o.tt with
  | true =>
   refine ⟨o::w::v,List.Perm.refl _,fun h=>?_⟩
   have:Nat.beq o.tt w.tt=false:=eq_false_iff.2 fun h=>hv w (by simp) (eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w::r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
   rw [e,hb,hr];rfl
lemma p9 {v:List W} (hv:(v.map W.tt).Nodup) {a:W} (ha:a∈v):(a::v.filter (fun w=>!Nat.beq w.tt a.tt)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [map_cons,nodup_cons,mem_map,not_exists,not_and] at hv
  have hne:∀ x y:ℕ,x≠y->Nat.beq x y=false:=fun x y h=>eq_false_iff.2 fun h'=>h (eq_of_beq_eq_true h')
  simp only [mem_cons] at ha
  rcases ha with rfl | ha
  · have:v.filter (fun w=>!Nat.beq w.tt a.tt)=v:=by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [filter_cons,this];simp
  · have httne:w.tt≠a.tt:=fun e=>hv.1 a ha e.symm
    rw [filter_cons,hne w.tt a.tt httne]
    simp only [Bool.not_false,↓reduceIte]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma P0 {v:List W} {x y:ℕ}:v.filter (fun w=>!(Nat.beq w.tt x || Nat.beq w.tt y))=(v.filter (fun w=>!Nat.beq w.tt x)).filter (fun w=>!Nat.beq w.tt y):=by
 rw [List.filter_filter];congr 1;funext w;cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> rfl
lemma G7 {v:List W} {x:ℕ}:v.filter (fun w=>!(Nat.beq w.tt x || Nat.beq w.tt x))=v.filter (fun w=>!Nat.beq w.tt x):=by
 congr 1;funext w;cases Nat.beq w.tt x <;> rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a::c::r).Perm (o::v)->Shape o a c v false false r
 | tf {r}:(c::r).Perm (o::v)->Shape o a c v true false r
 | ft {r}:(a::r).Perm (o::v)->Shape o a c v false true r
 | tt {r}:r.Perm (o::v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) (j:ℕ):cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j)=fl o j + cnt v j:=by
 cases h with
 | ff h=>have:=B9 h j;simp only [l5] at this;simp;omega
 | tf h=>have:=B9 h j;simp only [l5] at this;simp;omega
 | ft h=>have:=B9 h j;simp only [l5] at this;simp;omega
 | tt h=>have:=B9 h j;simp only [l5] at this;simp;omega
lemma Shape.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {w:W} (hw:w∈r):w=o\/w∈v:=by
 have:w∈o::v:=by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shape.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r):r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1)=v.length + 1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shape.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S) (ha:a∈v) (hc:c∈v) (_hac:a.tt≠c.tt) (ho:o.tt∉S) (hS:∀ x,x∈S' ↔ x=o.tt\/(x∈S/\(x=a.tt->ka=true)/\(x=c.tt->kc=true))):Rep r S':=by
 have hov:((o::v).map W.tt).Nodup:=by
  simp only [map_cons,nodup_cons]
  refine ⟨fun hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS:∀ x,x∈v.map W.tt ↔ x∈S:=fun x=>by rw [← hr.2];simp
 have hm:∀ x,x∈(o::v).map W.tt ↔ x=o.tt\/x∈S:=fun x=>by simp only [map_cons,mem_cons,hvS]
 have haS:=(hvS a.tt).1 (mem_map_of_mem ha)
 have hcS:=(hvS c.tt).1 (mem_map_of_mem hc)
 have hao:a.tt≠o.tt:=fun e=>ho (e▸haS)
 have hco:c.tt≠o.tt:=fun e=>ho (e▸hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [map_cons,nodup_cons,mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
  constructor
  · intro h1
    have n1:x≠a.tt:=fun e=>hn.1.2 (e▸h1)
    have n2:x≠c.tt:=fun e=>hn.2.1 (e▸h1)
    rcases hx.1 (inr (inr h1)) with e | e
    · exact inl e
    · exact inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
  · rintro (e | ⟨e,f1,f2⟩)
    · rcases hx.2 (inl e) with e' | e' | e'
      · exact absurd (e'.symm.trans e) hao
      · exact absurd (e'.symm.trans e) hco
      · exact e'
    · rcases hx.2 (inr e) with e' | e' | e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [map_cons,nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
  constructor
  · intro h1
    have n2:x≠c.tt:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (inr h1) with e | e
    · exact inl e
    · exact inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
  · rintro (e | ⟨e,_,f2⟩)
    · exact (hx.2 (inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
    · exact (hx.2 (inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [map_cons,nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
  constructor
  · intro h1
    have n2:x≠a.tt:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (inr h1) with e | e
    · exact inl e
    · exact inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
  · rintro (e | ⟨e,f1,_⟩)
    · exact (hx.2 (inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
    · exact (hx.2 (inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  refine ⟨hn,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx
  rw [mem_toFinset,hS,hx];simp
lemma J1 {o a c:W} {v r:List W} (ho:∀ w∈v,w.tt≠o.tt) (hp:r.Perm (o::v)) (hv:(v.map W.tt).Nodup) (ha:a∈v) (hc:c∈v) (hac:a.tt≠c.tt):Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt)))/\Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt)))/\Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt)))/\Shape o a c v true true r:=by
 have hnd:(r.map W.tt).Nodup:=by
  refine (hp.map W.tt).nodup_iff.2 ?_
  simp only [map_cons,nodup_cons,mem_map,not_exists,not_and]
  exact ⟨fun w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 have p1:=p9 hnd har
 have p2:=p9 hnd hcr
 have hcr':c∈r.filter (fun w=>!Nat.beq w.tt a.tt):=by
  rw [mem_filter];refine ⟨hcr,?_⟩
  have:Nat.beq c.tt a.tt=false:=eq_false_iff.2 fun h=>hac (eq_of_beq_eq_true h).symm
  rw [this];rfl
 have hnd':((r.filter (fun w=>!Nat.beq w.tt a.tt)).map W.tt).Nodup:=hnd.sublist (List.filter_sublist.map _)
 have p12:=p9 hnd' hcr'
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 · rw [P0];exact ((p12.cons a).trans p1).trans hp
 · rw [G7];exact p2.trans hp
 · rw [G7];exact p1.trans hp
lemma Q2 {P:List ℕ} {w:W} (h:WOk P w):w.c=pk P.length (fl w):=za4 h.pc
lemma zb4 {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (fun j=>fl a j * fl c j):=by
 rw [za4 (G5 ha.pc)]
 refine p7 fun j _=>?_
 unfold fl;rw [testBit_and]
 cases a.c.testBit (4 * j) <;> cases c.c.testBit (4 * j) <;> rfl
lemma Q3 {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hne:a.tt≠c.tt) (j:ℕ):fl a j + fl c j ≤ cnt v j:=by
 classical
 have hne':c≠a:=fun e=>hne (by rw [e])
 have hc':c∈v.erase a:=(List.mem_erase_of_ne hne').2 hc
 have e:=((List.perm_cons_erase ha).trans ((List.perm_cons_erase hc').cons a)).map (fun w=>fl w j) |>.sum_eq
 change cnt v j=fl a j + (fl c j + _) at e;omega
lemma D9 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R false ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (land ax.x c.tt) ax.x=true:=by
 change (ax.x&&&c.tt == ax.x)=true
 rw [beq_iff_eq]
 apply eq_of_testBit_eq;intro t
 rw [testBit_and]
 cases hx:ax.x.testBit t
 · simp
 · simp only [Bool.true_and]
   obtain ⟨f,htf,huq⟩:=(hax.1 t).1 hx
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h1:=hsep.1
     change (ax.w.tt&&&c.tt).testBit t=true at h1
     rw [testBit_and,and_eq_true] at h1;exact h1.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
lemma G8 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R true ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (land ax.y c.tt) 0=true:=by
 change (ax.y&&&c.tt == 0)=true
 rw [beq_iff_eq]
 apply eq_of_testBit_eq;intro f
 rw [testBit_and,zero_testBit]
 cases hy:ax.y.testBit f
 · simp
 · simp only [Bool.true_and]
   obtain ⟨t,htf,huq⟩:=(hax.2 f).1 hy
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h2:=hsep.2
     change (ax.w.tt|||c.tt).testBit f=false at h2
     rw [testBit_or,or_eq_false_iff] at h2;exact h2.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
def x5 (e n:ℕ) (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) :
 W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool :=
 bif ble n e then (bif ble (Nat.succ n) e then f2 h else f1 h) else f0 h
lemma t4 {e n:ℕ} {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:x5 e n h a c oa oc tt x y=false) (h0:¬ (n ≤ e)->oa=true/\oc=true) (h1:¬ (n + 1 ≤ e)->oa=true\/oc=true):h a c oa oc tt x y=false:=by
 unfold x5 at hp
 cases b1:ble n e with
 | false =>
  rw [b1,Bool.cond_false] at hp
  have hle:¬ (n ≤ e):=fun h'=>by rw [ble_eq_true_of_le h'] at b1;simp at b1
  obtain ⟨rfl,rfl⟩:=h0 hle
  unfold f0 at hp;exact hp
 | true =>
  rw [b1,Bool.cond_true] at hp
  cases b2:ble (Nat.succ n) e with
  | true=>rw [b2,Bool.cond_true] at hp;exact hp
  | false =>
   rw [b2,Bool.cond_false] at hp
   have hle:¬ (n + 1 ≤ e):=fun h'=>by rw [ble_eq_true_of_le h'] at b2;simp at b2
   unfold f1 at hp;simp only [bR] at hp
   rcases h1 hle with rfl | rfl
   · simpa using hp
   · cases oa <;> simpa using hp
lemma N8 {ls a b s:ℕ} (h:ls=0\/a=ls\/b=ls\/ls < s):V9 ls a b s=true:=by
 unfold V9;simp only [bR]
 rcases h with rfl | rfl | rfl | hlt
 · simp
 · cases Nat.beq a 0 <;> simp
 · cases Nat.beq b 0 <;> cases Nat.beq a b <;> simp
 · have hble:ble s ls=false:=by
    cases hb:ble s ls with
    | true=>have:=le_of_ble_eq_true hb;omega
    | false=>rfl
   cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> cases Nat.beq b ls <;> simp [hble]
lemma p8 {mode:Bool} {dom tm fm:ℕ} {bits:List ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v:List W} {xs:List X} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs a c oa oc tt x y=false) (hpor:ls0=0\/a.tt=ls0\/c.tt=ls0\/ls0 < tt):Y0 mode dom tm fm bits (f tt) g e n v1 v2 z v xs a c oa oc tt x y=false:=by
 unfold W7 at hp;unfold Y0
 rw [d9,bR,N8 hpor,Bool.cond_true] at hp
 rw [d9];exact hp
lemma F8 {mode:Bool} {dom tm fm:ℕ} {bits:List ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v:List W} {xs:List X} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:x5 e n (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs) a c oa oc tt x y=false) (hpor:ls0=0\/a.tt=ls0\/c.tt=ls0\/ls0 < tt):x5 e n (Y0 mode dom tm fm bits (f tt) g e n v1 v2 z v xs) a c oa oc tt x y=false:=by
 unfold x5 at hp ⊢
 revert hp
 cases ble n e <;> cases ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false,Bool.cond_true] at hp ⊢
 · unfold f0 at hp ⊢;simp only [bR] at hp ⊢;revert hp
   cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false,Bool.cond_true] at hp ⊢
   exact p8 hp hpor
 · unfold f0 at hp ⊢;simp only [bR] at hp ⊢;revert hp
   cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false,Bool.cond_true] at hp ⊢
   exact p8 hp hpor
 · unfold f1 at hp ⊢;simp only [bR] at hp ⊢;revert hp
   cases oa with
   | true=>simp only [Bool.cond_true];intro hp;exact p8 hp hpor
   | false =>
    simp only [Bool.cond_false]
    cases oc with
    | false=>simp only [Bool.cond_false];intro hp;exact hp
    | true=>simp only [Bool.cond_true];intro hp;exact p8 hp hpor
 · exact p8 hp hpor
lemma D3 {tm fm tt:ℕ}:∀ {v:List W},(∀ w∈v,w.aux=c6 false fm w.tt)->(∀ w∈v,¬ Dom tm fm w.tt tt)->r6 (land tt tm) (xor fm (land tt fm)) v=false:=by
 intro v
 induction v with
 | nil=>intro _ _;rfl
 | cons w rest ih =>
  intro haux hnd
  change selectBool (r6 (land tt tm) (xor fm (land tt fm)) rest)
   (selectBool (r6 (land tt tm) (xor fm (land tt fm)) rest) true
    (Nat.beq (land (xor fm (land tt fm)) w.aux) (xor fm (land tt fm))))
   (Nat.beq (land (land tt tm) w.tt) (land tt tm))=false
  cases h1:Nat.beq (land (land tt tm) w.tt) (land tt tm) with
  | false=>exact ih (fun u hu=>haux u (by simp [hu])) (fun u hu=>hnd u (by simp [hu]))
  | true =>
   cases h2:Nat.beq (land (xor fm (land tt fm)) w.aux) (xor fm (land tt fm)) with
   | false=>exact ih (fun u hu=>haux u (by simp [hu])) (fun u hu=>hnd u (by simp [hu]))
   | true =>
    exfalso
    have e1:(tt&&&tm)&&&w.tt=tt&&&tm:=eq_of_beq_eq_true h1
    have e2:(fm^^^(tt&&&fm))&&&w.aux=fm^^^(tt&&&fm):=eq_of_beq_eq_true h2
    have hwa:w.aux=fm^^^(w.tt&&&fm):=haux w (by simp)
    refine hnd w (by simp) ⟨fun t ht htt=>?_,fun f hf htf=>?_⟩
    · have hb:=congrArg (fun n=>n.testBit t) e1
      simp only [testBit_and,ht,htt,Bool.and_true] at hb
      exact hb
    · have hb:=congrArg (fun n=>n.testBit f) e2
      rw [hwa] at hb
      simp only [testBit_and,testBit_xor,hf,htf,Bool.false_and,Bool.xor_false,Bool.true_and,Bool.and_true] at hb
      cases hwf:w.tt.testBit f <;> simp [hwf] at hb ⊢
lemma za8 {dom:ℕ} {d:Bool} {a c:W} {v:List W} (h:List W->Bool):put (h9 false dom d a c).tt (xor dom (land (h9 false dom d a c).tt dom)) (h9 false dom d a c).a (h9 false dom d a c).b (h9 false dom d a c).c v h=ins (h9 false dom d a c) v h:=by
 simp only [put,d9]
 cases d <;> rfl
lemma z7 {mode:Bool} {dom mz tm fm:ℕ} {bits:List ℕ} {f:ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v r0:List W} {xs:List X} {a c:W} {oa oc:Bool} {d':Bool} (hmode:mode=false) (hdom:dom=bif mode then tm else fm) (htm:tm=T&&&mz) (h:Y0 mode dom tm fm bits f g e n v1 v2 z v xs a c oa oc (h9 mode dom d' a c).tt (h9 mode dom d' a c).a (h9 mode dom d' a c).b=false) (hnea:(h9 mode dom d' a c).tt≠a.tt) (hnec:(h9 mode dom d' a c).tt≠c.tt) (hg:Nat.beq (land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true) (hd0:¬ Dom tm fm 0 (h9 mode dom d' a c).tt) (hdm:¬ Dom tm fm mz (h9 mode dom d' a c).tt) (haux:∀ w∈v,w.aux=c6 mode dom w.tt) (hdv:∀ w∈v,¬ Dom tm fm w.tt (h9 mode dom d' a c).tt) (hins:∀ h,ins (h9 mode dom d' a c) v h=h r0):W8 (G9 f g) mode dom bits e n v1 v2 (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) a.c c.c a.tt c.tt oa oc xs (fun h=>h r0)=false:=by
 subst hmode;simp only [Bool.cond_false] at hdom;subst dom
 have ec:lor (h9 false fm d' a c).a (h9 false fm d' a c).b=(h9 false fm d' a c).c:=by cases d' <;> rfl
 have hba:Nat.beq (h9 false fm d' a c).tt a.tt=false:=eq_false_iff.2 fun q=>hnea (eq_of_beq_eq_true q)
 have hbc:Nat.beq (h9 false fm d' a c).tt c.tt=false:=eq_false_iff.2 fun q=>hnec (eq_of_beq_eq_true q)
 have hb0:Nat.beq (land (h9 false fm d' a c).tt tm) 0=false:=by
  refine eq_false_iff.2 fun h'=>hd0 ⟨fun t ht htt=>?_,fun _ _ _=>zero_testBit _⟩
  have e:=congrArg (fun n=>n.testBit t) (eq_of_beq_eq_true h')
  change ((h9 false fm d' a c).tt&&&tm).testBit t=(0:ℕ).testBit t at e
  rw [testBit_and,zero_testBit,ht,htt] at e;simp at e
 have hbm:Nat.beq (xor fm (land (h9 false fm d' a c).tt fm)) 0=false:=by
  refine eq_false_iff.2 fun h'=>hdm ⟨fun t ht _=>?_,fun f hf htf=>?_⟩
  · rw [htm,testBit_and,and_eq_true] at ht;exact ht.2
  · have e:=congrArg (fun n=>n.testBit f) (eq_of_beq_eq_true h')
    change (fm^^^((h9 false fm d' a c).tt&&&fm)).testBit f=(0:ℕ).testBit f at e
    rw [testBit_xor,testBit_and,zero_testBit,hf,htf] at e;simp at e
 have hdv':=D3 haux hdv
 have hput:put (h9 false fm d' a c).tt (xor fm (land (h9 false fm d' a c).tt fm))
  (h9 false fm d' a c).a (h9 false fm d' a c).b (h9 false fm d' a c).c v=fun h=>h r0 :=
  funext fun hh=>(za8 hh).trans (hins hh)
 unfold Y0 at h;simp only [d9,bR,hba,hbc,ec,Bool.cond_false] at h
 have hg':Nat.beq (land (Nat.sub (add z (land a.c c.c)) (h9 false fm d' a c).c) g) g=true:=hg
 rw [hg',Bool.cond_true,hb0,Bool.cond_false,hbm,Bool.cond_false,hdv',Bool.cond_false,hput] at h
 exact h
lemma m6 (f:ℕ->List W->Bool) (g:ℕ) (mk:(List W->Bool)->Bool) (z:ℕ):G9 f g true mk z=M9 f g mk z:=by
 unfold G9 M9;simp only [bR]
lemma v8 {ch:Bool->((List W->Bool)->Bool)->ℕ->Bool} {mode:Bool} {dom:ℕ} {bits:List ℕ} {e n v1 v2 z x y a c:ℕ} {oa oc:Bool} {xs:List X} {mk:(List W->Bool)->Bool} (h:W8 ch mode dom bits e n v1 v2 z x y a c oa oc xs mk=false):(oa=true->oc=true->ch true (fun h=>mk (fun r=>rm a c r h)) z=false)/\(oc=true->n ≤ e->(n=e->b8 v1 v2 a=true/\c9 mode dom bits a xs=true)->(n + 1=e->c8 mode dom bits a xs=true)->ch true (fun h=>mk (fun r=>rm c c r h)) (z - x)=false)/\(oa=true->n ≤ e->(n=e->b8 v1 v2 c=true/\c9 mode dom bits c xs=true)->(n + 1=e->c8 mode dom bits c xs=true)->ch true (fun h=>mk (fun r=>rm a a r h)) (z - y)=false)/\(n + 1 ≤ e->(n + 1=e->e4 a c xs []=true/\k4 mode dom bits a c xs=true)->(n + 2=e->j9 mode dom bits a c xs=true)->ch true mk (z - x - y)=false):=by
 simp only [W8,bR] at h
 have b1:n ≤ e->ble n e=true:=fun h=>ble_eq_true_of_le h
 have b2:n + 1 ≤ e->ble (Nat.succ n) e=true:=fun h=>ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases ch true (fun h=>mk (fun r=>rm a c r h)) z <;> simp
 · intro h1 h2 hvc hj1;subst h1;rw [b1 h2] at h
   have hcond:(bif Nat.beq n e then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs)
    else bif Nat.beq (Nat.succ n) e then c8 mode dom bits a xs else true)=true:=by
    cases heq:Nat.beq n e with
    | true =>
     obtain ⟨q1,q2⟩:=hvc (eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (Nat.succ n) e with
     | false=>rfl
     | true=>exact hj1 (eq_of_beq_eq_true heq2)
   rw [hcond] at h
   revert h;simp only [Bool.cond_true]
   change _->ch true (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)=false
   cases ch true (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x) <;>
    cases (if oa=true then ch true (fun h=>mk (fun r=>rm a c r h)) z else false) <;> simp
 · intro h1 h2 hvc hj1;subst h1;rw [b1 h2] at h
   have hcond:(bif Nat.beq n e then Bool.and (b8 v1 v2 c) (c9 mode dom bits c xs)
    else bif Nat.beq (Nat.succ n) e then c8 mode dom bits c xs else true)=true:=by
    cases heq:Nat.beq n e with
    | true =>
     obtain ⟨q1,q2⟩:=hvc (eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (Nat.succ n) e with
     | false=>rfl
     | true=>exact hj1 (eq_of_beq_eq_true heq2)
   rw [hcond] at h
   revert h;simp only [Bool.cond_true]
   change _->ch true (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)=false
   cases ch true (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y) <;>
    cases (if oc=true then ch true (fun h=>mk (fun r=>rm a c r h)) z else false) <;>
    cases (if oc=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits a xs else true) (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x) else false) <;> simp
 · intro h2 hne2 hj1;rw [b2 h2] at h
   have hcond:(bif Nat.beq (Nat.succ n) e then Bool.and (e4 a c xs []) (k4 mode dom bits a c xs)
    else bif Nat.beq (add n 2) e then j9 mode dom bits a c xs else true)=true:=by
    cases heq:Nat.beq (Nat.succ n) e with
    | true =>
     obtain ⟨q1,q2⟩:=hne2 (eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (add n 2) e with
     | false=>rfl
     | true=>exact hj1 (eq_of_beq_eq_true heq2)
   rw [hcond] at h
   revert h;simp only [Bool.cond_true]
   change _->ch true mk (Nat.sub (Nat.sub z x) y)=false
   cases ch true mk (Nat.sub (Nat.sub z x) y) <;>
    cases (if oa=true then if oc=true then ch true (fun h=>mk (fun r=>rm a c r h)) z else false else false) <;>
    cases (if ble n e=true then if (if oc=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits a xs else true) (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x) else false)=true then true else if oa=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 c) (c9 mode dom bits c xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits c xs else true) (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y) else false else false) <;> simp
lemma F6 {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:T2 h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ):h ax.w cx.w (bif d' then Nat.beq (land ax.y cx.w.tt) 0 else Nat.beq (land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (land cx.y ax.w.tt) 0 else Nat.beq (land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [T2,bR] at hp
 rw [cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [not_eq_true] at h1
 cases d'
 · exact h1
 · exact hp
lemma D7 {lb:ℕ} {h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:I2 lb h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ) (hlb:lb ≤ gkey ax.w.r cx.w.r d'):h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w (bif d' then Nat.beq (land ax.y cx.w.tt) 0 else Nat.beq (land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (land cx.y ax.w.tt) 0 else Nat.beq (land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [I2,bR,d9,M6] at hp
 rw [cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [not_eq_true] at h1
 have hb:=ble_eq_true_of_le hlb
 cases d'
 · rw [hb,Bool.cond_true] at h1;exact h1
 · rw [hb,Bool.cond_true] at hp;exact hp
lemma B1 {lb H:ℕ} {h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:C9 lb H h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ) (hlb:lb ≤ gkey ax.w.r cx.w.r d') (hhb:hb H (gkey ax.w.r cx.w.r d')=true):h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w (bif d' then Nat.beq (land ax.y cx.w.tt) 0 else Nat.beq (land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (land cx.y ax.w.tt) 0 else Nat.beq (land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [C9,bR,d9,M6] at hp
 rw [cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [not_eq_true] at h1
 have hble:=ble_eq_true_of_le hlb
 cases d'
 · rw [hble,Bool.cond_true,hhb,Bool.cond_true] at h1;exact h1
 · rw [hble,Bool.cond_true,hhb,Bool.cond_true] at hp;exact hp
lemma p6 {p:X->Bool} {xs:List X} (h:K8 p xs=false):∀ c∈xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (selectBool (K8 p r) true (p a):Bool)=false at h
  rw [bR] at h;intro c hc;simp only [mem_cons] at hc
  rcases hc with rfl | hc
  · revert h;cases p c <;> simp
  · refine ih ?_ c hc;revert h;cases K8 p r <;> simp
lemma L8 {h:X->X->Bool} {xs:List X} (hp:F5 h xs=false):xs.Pairwise (fun a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (selectBool (F5 h r) true (K8 (h a) r):Bool)=false at hp
  rw [bR] at hp;rw [pairwise_cons]
  constructor
  · apply p6;revert hp;cases K8 (h a) r <;> simp
  · apply ih;revert hp;cases F5 h r <;> simp
lemma C7 {h:X->X->Bool} {xs:List X} (hp:F5 h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c):h a c=false\/h c a=false:=by
 have hpw:=L8 hp
 have:Std.Symm (fun a c:X=>h a c=false\/h c a=false):=⟨fun _ _ h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false\/h c a=false) fun h=>inl h).forall ha hc hne
lemma I6 {x y:ℕ} (h:x≠y):Nat.beq x y=false :=
 eq_false_iff.2 fun h'=>h (eq_of_beq_eq_true h')
lemma J9 {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r=0):a∈fr xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈@Bool.rec (fun _=>List X) (fr xs) (x::fr xs) (Nat.beq x.w.r 0)
  simp only [mem_cons] at ha
  rcases ha with rfl | ha
  · rw [h];simp
  · cases Nat.beq x.w.r 0
    · exact ih ha
    · exact mem_cons_of_mem _ (ih ha)
lemma D2 {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈@Bool.rec (fun _=>List X) (x::fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [mem_cons] at ha
  rcases ha with rfl | ha
  · rw [I6 h];simp
  · cases Nat.beq x.w.r 0
    · exact mem_cons_of_mem _ (ih ha)
    · exact ih ha
lemma J5 {h:X->X->Bool} {xs:List X} (hp:C8 h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (hr:a.w.r=0\/c.w.r=0):h a c=false\/h c a=false:=by
 simp only [C8,bR] at hp
 cases h1:F5 h (fr xs) with
 | true=>rw [h1] at hp;simp at hp
 | false =>
  rw [h1,Bool.cond_false] at hp
  by_cases hra:a.w.r=0
  · by_cases hrc:c.w.r=0
    · exact C7 h1 (J9 ha hra) (J9 hc hrc) hne
    · exact inl (p6 (p6 hp a (J9 ha hra)) c (D2 hc hrc))
  · have hrc:=hr.resolve_left hra
    exact inr (p6 (p6 hp c (J9 hc hrc)) a (D2 ha hra))
lemma W4 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls0:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):t3 mode dom tm fm bits ls0 f g e n v1 v2 z v xs=C8 (T2 (x5 e n (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs))) xs:=by
 unfold t3 x5;cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma W5 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):M1 mode dom tm fm bits lb f g e n v1 v2 z v xs=y0 (I2 lb (fun nl=>x5 e n (Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs))) xs:=by
 unfold M1 x5;cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma T3 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb H:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):o6 mode dom tm fm bits lb H f g e n v1 v2 z v xs=y0 (C9 lb H (fun nl=>x5 e n (Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs))) xs:=by
 unfold o6 x5;cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma childBudget {m tg k k':ℕ} {S S1:Finset ℕ} {d:Bool} {a b:ℕ}
    (hm:Min R m tg (k'+1) S) (hk:k'+1 ≤ k) (hb:Bi R d a b S S1)
    (hl:Live R m tg k' S1) : S1.card ≤ k := by
  have := (hb.min hl hm.2).size
  omega
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀ w∈v,w.r=0\/w.r=R w.tt
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
lemma or_false' {a b:Bool} (h:(selectBool b true a:Bool)=false):a=false/\b=false:=by
 cases a <;> simp_all
lemma n7 {ra rb:ℕ} {d:Bool} (ha1:1 ≤ ra) (ham:ra ≤ MAXR) (hb1:1 ≤ rb) (hbm:rb ≤ MAXR) (hne:ra≠rb):gkey ra rb d∈allKeys:=by
 have aux:∀ {a b:ℕ} {d':Bool},1 ≤ a->a < b->b ≤ MAXR->gkey a b d'∈allKeys:=by
  intro a b d' ha hab hb
  unfold allKeys
  rw [mem_flatMap]
  refine ⟨a - 1,List.mem_range.2 (by omega),?_⟩
  rw [mem_flatMap]
  refine ⟨b - 1,List.mem_range.2 (by omega),?_⟩
  have hlt:a - 1 < b - 1:=by omega
  rw [ite_eq_left hlt,show a - 1 + 1=a by omega,show b - 1 + 1=b by omega]
  cases d' <;> simp
 rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
 · exact aux ha1 hlt hbm
 · rw [n8];exact aux hb1 hgt ham
set_option maxRecDepth 32000 in
lemma za5:∀ k∈allKeys,hb FF k=true:=by decide +kernel
lemma B5 {R:ℕ->ℕ} {m tg k0:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hbi:Bi Z0 d a b S S1) (hmW:∀ q < k0 + 1,¬ Sol Z0 m tg q (C m ({x | R x≠0} ∪ (S:Set ℕ)))):∀ q < k0,¬ Sol Z0 m tg q (C m ({x | R x≠0} ∪ (S1:Set ℕ))):=by
 intro q hq hs'
 refine hmW (q + 1) (by omega) (.bi (d:=d) (a:=a) (b:=b) (inl (inr hbi.sub.1)) (inl (inr hbi.sub.2.1)) (E5 _ _ _) (hs'.mono le_rfl ?_))
 rintro x ((hx | hx) | hx)
 · exact inr (inl (inl hx))
 · have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
   rcases hx' with rfl | hx';exacts [inl rfl,inr (inl (inr hx'))]
 · exact inr (inr hx)
section SoundSearch
variable {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (Xctx:Ctx mode dom mz tm fm g P)
include Xctx
lemma N0 {k k' z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hb:Bi R d' a.tt c.tt S S') (hl:Live R mz tm k' S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.tt∈S')) (hkc:kc=decide (c.tt∈S')) (hsh:Shape (h9 mode dom d' a c) a c v ka kc r):p4 mode dom mz P tm k (z + (a.c&&&c.c) - (h9 mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S'/\Nat.beq (land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
 obtain ⟨b,hb31,hcl,hz⟩:=hs.bud
 have hle:=K0 Xctx hs.rep hs.wok hcl hm (by omega)
 have hab:a.tt≠c.tt:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(h9 mode dom d' a c).tt∉S:=fun h=>hfr (k8 _ _ (by simpa [h9] using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:WOk P (h9 mode dom d' a c):=za9 d' wa wc
 have hrep:Rep r S':=by
  refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [e2,mem_insert]
  constructor
  · rintro (h | h)
    · exact inl h
    · refine inr ⟨by rw [e1];simp [h],?_,?_⟩
      · rintro rfl;rw [hka,e2];simp [h]
      · rintro rfl;rw [hkc,e2];simp [h]
  · rintro (h | ⟨h,f1,f2⟩)
    · exact inl h
    · rw [e1] at h;simp only [mem_insert] at h
      rcases h with h | h | h
      · have:=f1 h;rw [hka,decide_eq_true_eq,e2,mem_insert] at this;rw [h];exact this
      · have:=f2 h;rw [hkc,decide_eq_true_eq,e2,mem_insert] at this;rw [h];exact this
      · exact inr h
 have hsub:∀ w∈r,w.tt&&&mz=w.tt:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  · change op d' a.tt c.tt&&&mz=op d' a.tt c.tt
    rw [r7,hs.sub a ha,hs.sub c hc]
  · exact hs.sub w h
 have haux:∀ w∈r,w.aux=c6 mode dom w.tt:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  · rfl
  · exact hs.aux w h
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e▸wo) (hs.wok w)
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P tm k b' S':=by
  intro j hj q hq hsol
  have hl1:=hle j hj;have h2:=Q3 ha hc hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (4 * j)=true\/c.c.testBit (4 * j)=true
  · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1 ≤ max (fl a j) (fl c j):=by rcases hkill with h | h <;> simp [fl,h]
    have:=G6 a j;have:=G6 c j;omega
  · push Not at hkill
    refine hcl j hj (q + 1) ?_ (hb.im hsol)
    have e1:fl a j=0:=by simp [fl,hkill.1]
    have e2:fl c j=0:=by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=K0 Xctx hrep hwok hcl' hmin hk
 have num:∀ j < P.length,1 ≤ 8 + b j - cnt v j + fl a j * fl c j/\fl (h9 mode dom d' a c) j ≤ 1 /\
  8 ≤ 8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j /\
  8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j < 16 /\
  8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=8 + b' j - cnt r j:=by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=Q3 ha hc hab j;have q4:=hb31 j hj
  have q5:=hsh.cnt j;have q6:=G6 a j;have q7:=G6 c j;have q8:=G6 (h9 mode dom d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (h9 mode dom d' a c) j=fo at *
  interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
 have e1:z + (a.c&&&c.c) - (h9 mode dom d' a c).c=pk P.length (fun j=>8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j):=by
  rw [hz,zb4 wa,Q2 wo,W0,J2]
  intro j hj;have:=num j hj;omega
 refine ⟨⟨hrep,hsub,haux,hwok,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb31 j hj;simp only [b'];omega
 · rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
    cases ka
    · exact (P5 P.length).symm
    · exact Q2 wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
    cases kc
    · exact (P5 P.length).symm
    · exact Q2 wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka <;> simp [G6]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc <;> simp [G6]
   rw [ea,ec,J2,J2]
   · exact p7 fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · change ((z + (a.c&&&c.c) - (h9 mode dom d' a c).c)&&&g == g)=true
   rw [beq_iff_eq,e1,Xctx.hg,x9 (fun j hj=>(num j hj).2.2.2.1)]
   intro j hj;exact (num j hj).2.2.1
lemma f5 {f:ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {ax cx:X} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1) (hk2:n < e->e=k + 1) (hb:Bi R d' ax.w.tt cx.w.tt S S') (hl:Live R mz tm k' S') (ha:ax.w∈v) (hc:cx.w∈v) (hax:w7 tm fm S ax) (hcx:w7 tm fm S cx) (hp:x5 e n (Y0 mode dom tm fm (bif mode then a6 fm else a6 tm) f g e n v1 v2 z v xs) ax.w cx.w (bif d' then Nat.beq (land ax.y cx.w.tt) 0 else Nat.beq (land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (land cx.y ax.w.tt) 0 else Nat.beq (land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false):∃ z' r,f z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,w=h9 mode dom d' ax.w cx.w\/w∈v:=by
 subst hn
 set a:=ax.w;set c:=cx.w
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hop_tt:(h9 mode dom d' a c).tt=op d' a.tt c.tt:=rfl
 have hosS:∀ w∈v,w.tt≠(h9 mode dom d' a c).tt:=fun w hw e'=>hfr (by
  rw [← hop_tt,← e'];exact k8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have hSsub:∀ x∈S,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,hwv,rfl⟩:=hs.rep.mem.1 hx;exact hs.sub w hwv
 have hd0:¬ Dom tm fm 0 (h9 mode dom d' a c).tt:=fun hd =>
  hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (by simp [C]) hd
 have hdm:¬ Dom tm fm mz (h9 mode dom d' a c).tt:=fun hd =>
  hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (by simp [C]) hd
 have hdv:∀ w∈v,¬ Dom tm fm w.tt (h9 mode dom d' a c).tt:=fun w hw hd =>
  hb.no_dom Xctx.htm Xctx.hfm hSsub hl hm.2 (k8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩)) hd
 obtain ⟨r0,hr0,hins⟩:=W9 (h9 mode dom d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=J1 hosS hr0 hs.rep.1 ha hc hb.1
 set oa:=bif d' then Nat.beq (land ax.y c.tt) 0 else Nat.beq (land ax.x c.tt) ax.x
 set oc:=bif d' then Nat.beq (land cx.y a.tt) 0 else Nat.beq (land cx.x a.tt) cx.x
 have fa:a.tt∉S'->oa=true:=fun h=>by
  cases d'
  · exact D9 Xctx.htm Xctx.hfm hax hb hl h
  · exact G8 Xctx.htm Xctx.hfm hax hb hl h
 have fc:c.tt∉S'->oc=true:=fun h=>by
  cases d'
  · exact D9 Xctx.htm Xctx.hfm hcx hb.symm hl h
  · exact G8 Xctx.htm Xctx.hfm hcx hb.symm hl h
 have hnea:(h9 mode dom d' a c).tt≠a.tt:=(hosS a ha).symm
 have hnec:(h9 mode dom d' a c).tt≠c.tt:=(hosS c hc).symm
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.tt∈S')->kc=decide (c.tt∈S')->Shape (h9 mode dom d' a c) a c v ka kc r ->
  r.length=S'.card/\p4 mode dom mz P tm k (z + (a.c&&&c.c) - (h9 mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
  ∀ w∈r,w=h9 mode dom d' a c\/w∈v:=by
  intro ka kc r h1 h2 h3
  have:=(N0 Xctx hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
  by_cases q1:a.tt∈S' <;> by_cases q2:c.tt∈S'
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r) ->
  p4 mode dom mz P tm k z' r S'->(∀ w∈r,w=h9 mode dom d' a c\/w∈v) ->
  M9 f g mk z'=false->∃ z' r,f z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,w=h9 mode dom d' a c\/w∈v :=
  fun {z' r mk} h1 h2 h3 h4=>⟨z',r,M8 Xctx h1 h2 hmin hk h4,h2,h3⟩
 have hndX:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,map_map];rfl
  rw [this];exact hs.rep.1
 have hxsS:∀ u∈xs,u.w.tt∈S/\w7 tm fm S u:=fun u hu =>
  ⟨hs.rep.mem.2 ⟨u.w,hmap▸mem_map_of_mem hu,rfl⟩,hxok u hu⟩
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 Xctx.htm (Xctx.hfm▸hf)
 have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw=>Xctx.hdom▸hs.aux w hw
 by_cases q1:a.tt∈S' <;> by_cases q2:c.tt∈S'
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4
   have hlen:=s4.len;simp at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>by omega)) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hne2:v.length + 1=e->e4 a.tt c.tt xs []=true /\
    k4 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:S.card=k':=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hne:e4 a.tt c.tt xs [] with
      | true=>rfl
      | false =>
       exfalso
       exact T6 Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 (B2 xs [] hndX (by simp) hxsS (by simp) hne)
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=H5 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
      rw [Xctx.hdom];exact C1 hKP hs.rep hmap hxok haux'
   have hj12:v.length + 2=e->j9 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card + 1:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=H4 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
    rw [Xctx.hdom];exact C0 hKP hs.rep hmap hxok haux'
   exact fin (fun _=>rfl) c3 c4 (by rw [← m6];exact (v8 hmid).2.2.2 (by omega) hne2 hj12)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2
   have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>inr (fc q2))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvca:v.length=e->b8 v1 v2 a.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro heq
    have hlenk:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · rfl
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z5 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
      rw [Xctx.hdom];exact t9 hKP hs.rep hmap hxok haux'
   have hj1a:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z4 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
    rw [Xctx.hdom];exact t8 hKP hs.rep hmap hxok haux'
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).2.1 (fc q2) (by omega) hvca hj1a)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3
   have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvcc:v.length=e->b8 v1 v2 c.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro heq
    have hlenk:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · rfl
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z5 (fun _ h=>h) hfm_f hm hb.symm hl hcardS q2 q1
      rw [Xctx.hdom];exact t9 hKP hs.rep hmap hxok haux'
   have hj1c:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z4 (fun _ h=>h) hfm_f hm hb.symm hl hcardS q2 q1
    rw [Xctx.hdom];exact t8 hKP hs.rep hmap hxok haux'
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).2.2.1 (fa q1) (by omega) hvcc hj1c)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1
   have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).1 (fa q1) (fc q2))
lemma M0 {R:ℕ->ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1) (hk2:n < e->e=k + 1) (hbi:Bi R d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:Cod R v) (hpor:ls0=0\/x=ls0\/y=ls0\/ls0 < op d' x y) (hp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) ls0 f g e n v1 v2 z v xs=false):∃ z' r,f (op d' x y) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [W4] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have hbi0:Bi Z0 d' ax.w.tt cx.w.tt S S':=hbi.rel fun _ _ _ _=>E5 _ _ _
 have hr0:ax.w.r=0\/cx.w.r=0:=by
  obtain ⟨_,_,_,_,hal⟩:=hbi
  rcases hal with h1 | h1
  · rcases hcod ax.w ha with h2 | h2;exact inl h2;exact inl (h2.trans h1)
  · rcases hcod cx.w hc with h2 | h2;exact inr h2;exact inr (h2.trans h1)
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 rcases J5 hp haxm hcxm hne hr0 with h | h
 · have h1:=F8 (F6 h d' mode dom) hpor
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hpor':ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0 < op d' cx.w.tt ax.w.tt:=by
    rw [o0];rcases hpor with h1 | h1 | h1 | h1;exacts [inl h1,inr (inr (inl h1)),inr (inl h1),inr (inr (inr h1))]
   have h1:=F8 (F6 h d' mode dom) hpor'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
   change f (op d' cx.w.tt ax.w.tt) z' r=false at hf
   rw [o0] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma W6 {R:ℕ->ℕ} {lb:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hp:M1 mode dom tm fm (bif mode then a6 fm else a6 tm) lb f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [W5] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have har:ax.w.r≠0:=by rw [hcod ax.w ha];exact hxR
 have hcr:cx.w.r≠0:=by rw [hcod cx.w hc];exact hyR
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 have hlb':lb ≤ gkey ax.w.r cx.w.r d':=by rw [hcod ax.w ha,hcod cx.w hc];exact hlb
 rcases C7 hp (D2 haxm har) (D2 hcxm hcr) hne with h | h
 · obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (D7 h d' mode dom hlb')
   rw [hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hlb2:lb ≤ gkey cx.w.r ax.w.r d':=by rw [n8];exact hlb'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (D7 h d' mode dom hlb2)
   rw [n8,hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma D0 {R:ℕ->ℕ} {lb H:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hhb:hb H (gkey (R x) (R y) d')=true) (hp:o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [T3] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have har:ax.w.r≠0:=by rw [hcod ax.w ha];exact hxR
 have hcr:cx.w.r≠0:=by rw [hcod cx.w hc];exact hyR
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 have hlb':lb ≤ gkey ax.w.r cx.w.r d':=by rw [hcod ax.w ha,hcod cx.w hc];exact hlb
 have hhb':hb H (gkey ax.w.r cx.w.r d')=true:=by rw [hcod ax.w ha,hcod cx.w hc];exact hhb
 rcases C7 hp (D2 haxm har) (D2 hcxm hcr) hne with h | h
 · obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (B1 h d' mode dom hlb' hhb')
   rw [hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hlb2:lb ≤ gkey cx.w.r ax.w.r d':=by rw [n8];exact hlb'
   have hhb2:hb H (gkey cx.w.r ax.w.r d')=true:=by rw [n8];exact hhb'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (B1 h d' mode dom hlb2 hhb2)
   rw [n8,hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma frontier_failure {k k' z:ℕ} {v:List W} {S:Finset ℕ}
    {next:ℕ->ℕ->ℕ->ℕ->ℕ->List X->Bool}
    (hs:p4 mode dom mz P tm k z v S) (hm:Min Z0 mz tm k' S) (hk:k' ≤ k)
    (h:withFrontier mode dom (bif mode then a6 fm else a6 tm) k v next=false):
    ∃ xs y v1 v2,2 ≤ v.length /\ xs.map X.w=v /\ (∀ a∈xs,w7 tm fm S a) /\
    (y=0) /\
    
    next (k-1) (k-y) v.length v1 v2 xs=false := by
 unfold withFrontier at h
 rw [d9,B4,bR] at h
 cases h0:ble v.length 1 with
 | true => rw [h0] at h;simp at h
 | false =>
  rw [h0,Bool.cond_false] at h
  have hlen:2 ≤ v.length:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
   hm.1.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
  have haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw=>Xctx.hdom▸hs.aux w hw
  rw [Xctx.hdom] at h
  obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux hcov _
  rw [hxs] at h
  refine ⟨xs,0,1,1,hlen,hmap,hxok,rfl,?_⟩
  by_cases eq : v.length=k+1
  · have hsz:=hm.size
    have hcard:=hs.rep.card
    have hndX:(xs.map (fun a=>a.w.tt)).Nodup:=by
     have:xs.map (fun a=>a.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
     rw [this];exact hs.rep.1
    have hpwX:xs.Pairwise (fun a b=>a.w.tt≠b.w.tt):=List.pairwise_map.1 hndX
    have hmemS:∀ a∈xs,a.w.tt∈S:=fun a ha=>hs.rep.mem.2 ⟨a.w,hmap▸List.mem_map_of_mem ha,rfl⟩
    have hrect:xs.Pairwise (fun a b=>j8 b a=false):=by
     obtain ⟨x,f,q1,q2,q3⟩:=Q4 (fun _ h=>h) (fun f hf=>b7 Xctx.htm (Xctx.hfm▸hf)) hm.1 hm.2
     refine hpwX.imp_of_mem fun {a b} ha hb hab=>?_
     cases hh:j8 b a with
     | false=>rfl
     | true =>
      have hcol:=q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh)
      have ca:=q2 a.w.tt (hmemS a ha);have cb:=q2 b.w.tt (hmemS b hb);omega
    have hj0t:y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] xs=true:=by
     obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) (fun f hf=>b7 Xctx.htm (Xctx.hfm▸hf)) hm.1 hm.2
     have hj0:j=0:=by omega
     subst hj0
     have hKP0:k7 tm fm S ∅ false 0 f env col Pi :=
      ⟨hKS,fun h=>Bool.noConfusion h,fun x hx _=>Or.inl (Nat.eq_zero_of_le_zero (hKS.lab x hx))⟩
     exact u6 hKP0 hs.rep hmap hxok haux (by simp) (by simp) (fun u hu=>⟨hu,by simp⟩)
      (fun y hy _=>by obtain ⟨w,hw,rfl⟩:=hs.rep.mem.1 hy;obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hmap.symm▸hw);exact ⟨u,hu,rfl⟩)
    simp [v0,eq,conflictSeen_false hrect (seen:=[]) (by simp),d9] at h ⊢; exact h (by simpa using hj0t)
  · simpa [v0,eq,d9] using h
theorem O8:∀ (fuel:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:List W) (S:Finset ℕ),E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) fuel k ls0 z v=false->p4 mode dom mz P tm k z v S->Cod R v->∀ k' ≤ k,Canon mz tm R ls0 k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz S))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro R k ls0 z v S h;simp [E1] at h
 | succ fuel ih =>
  intro R k ls0 z v S h hs hcod k' hk hc hmin
  by_cases hb : guard.blocked tm fm k v = true
  · exact guard.sound Xctx.hfm hb ((hc.live.sol).mono hk (fun _ hx=>hs.rep.mem.mp hx))
  have hn:=Bool.eq_false_iff.mpr hb
  simp only [E1,hn,Bool.false_eq_true,ite_false] at h
  obtain ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩:=frontier_failure Xctx hs ⟨hc.live,hmin⟩ hk h
  cases hc with
  | stop hcard1 _ =>
   have:=hs.rep.card;omega
  | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
   obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
   have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
   subst y
   have hSe:=childBudget ⟨hbi0.live hc1.live,hmin⟩ hk hbi0 hc1.live
   obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin⟩ (by omega) rfl hmap hxok hSe id (fun _=>rfl) hbi hc1.live hcod hpor hy
   have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>inl e.2) (hcod w)
   exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2
lemma n5 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:List W} {xs:List X} {S:Finset ℕ} (hs:p4 mode dom mz P tm k z v S) (hcod:∀ w∈v,w.r=R w.tt) (hlen:2 ≤ v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) {k':ℕ} (hk:k' ≤ k) (hkK:k' ≤ K) (hlR:Live R mz tm k' S) (hmW:∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ)))) (hy:y=0) (hnp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):False:=by
 have hmin2:∀ q < k',¬ Sol Z0 mz tm q (C mz S):=fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))
 have hcanon:=J6 k' R 0 S ⟨hlR,hmin2⟩ (zb0 R mz tm k' S)
 cases hcanon with
 | stop hcard1 _ =>
  have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
  obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
  have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
  subst y
  have hSe:=childBudget ⟨hbi0.live hc1.live,hmin2⟩ hk hbi0 hc1.live
  obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin2⟩ (by omega) rfl hmap hxok hSe id (fun _=>rfl) hbi hc1.live (fun w hw=>inr (hcod w hw)) hpor hnp
  have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>inl e.2) (fun h=>inr (hcod w h))
  exact O8 Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2
theorem y4 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {K:ℕ}:∀ (fuel k lb z:ℕ) (v:List W) (S:Finset ℕ),A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) fuel k lb z v=false->p4 mode dom mz P tm k z v S->(∀ w∈v,w.r=R w.tt)->∀ k' ≤ k,k' ≤ K->LiveL R lb mz tm k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k lb z v S h;simp [A0] at h
 | succ fuel ih =>
  intro k lb z v S h hs hcod k' hk hkK hl hmW
  have hmin:Min Z0 mz tm k' S:=⟨hl.toZ0,fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
  by_cases hb : guard.blocked tm fm k v = true
  · exact guard.sound Xctx.hfm hb ((hl.toZ0.sol).mono hk (fun _ hx=>hs.rep.mem.mp hx))
  have hn:=Bool.eq_false_iff.mpr hb
  simp only [A0,hn,Bool.false_eq_true,ite_false] at h
  obtain ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩:=frontier_failure Xctx hs hmin hk h
  obtain ⟨hyO,hyP⟩:=or_false' hy
  rcases T7 hRle hRinj hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hlb,hbi,hl1⟩
  · exact n5 Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hyP
  · obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
    subst y
    have hSe:=childBudget hmin hk hbi hl1.toZ0
    obtain ⟨z',r,hf,hst,hmem⟩:=W6 Xctx hs hmin (by omega) rfl hmap hxok hSe id (fun _=>rfl) hbi hl1.toZ0 hcod ha hb' hlb hyO
    have hfr:R (op d a b)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx=>?_)
     have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
     rcases hx' with rfl | hx';exacts [inl (inl hne),inl (inr hx')]
    have hcod':∀ w∈r,w.r=R w.tt:=fun w hw=>by
     rcases hmem w hw with ⟨e1,e2⟩ | h'
     · rw [e1,e2,hfr]
     · exact hcod w h'
    exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (B5 hbi hmW)
lemma A6 {K H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H3 (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph3 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 obtain ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩:=frontier_failure Xctx hs hmin hk htc
 obtain ⟨h1,h2⟩:=or_false' hy
 
 refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,h1,fun hph=>?_⟩
 rw [bR,hph,Bool.cond_true] at h2;exact h2
lemma A7 {K H2 ph2 H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K7 mode dom tm fm g K H2 ph2 H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H2 (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool) (K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) (k - 1)) (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1))) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph2 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 obtain ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩:=frontier_failure Xctx hs hmin hk htc
 obtain ⟨h1,h2⟩:=or_false' hy
 
 refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,h1,fun hph=>?_⟩
 rw [bR,hph,Bool.cond_true] at h2;exact h2
end SoundSearch
lemma u5 (L:List ℕ) (m s k:ℕ):f9 L m s k=0\/(k ≤ f9 L m s k/\f9 L m s k < k + L.length):=by
 induction L generalizing k with
 | nil=>simp [f9]
 | cons w ws ih =>
  unfold f9
  cases Nat.beq (land w m) s
  · simp only [Bool.cond_false,List.length_cons]
    rcases ih (k + 1) with h | ⟨h1,h2⟩
    · exact inl h
    · exact inr ⟨by omega,by omega⟩
  · simp only [Bool.cond_true,List.length_cons];exact inr ⟨le_rfl,by omega⟩
lemma L6 (L:List ℕ) (m:ℕ):∀ {s s' k:ℕ},1 ≤ k->f9 L m s k≠0->f9 L m s k=f9 L m s' k->s=s':=by
 induction L with
 | nil=>intro s s' k _ h1;simp [f9] at h1
 | cons w ws ih =>
  intro s s' k hk h1 he
  unfold f9 at h1 he
  cases c1:Nat.beq (land w m) s <;> cases c2:Nat.beq (land w m) s' <;> simp only [c1,c2,Bool.cond_true,Bool.cond_false] at h1 he
  · exact ih (by omega) h1 he
  · rcases u5 ws m s (k + 1) with h0 | ⟨hb,_⟩
    · exact absurd h0 h1
    · omega
  · rcases u5 ws m s' (k + 1) with h0 | ⟨hb,_⟩
    · rw [he] at h1;exact absurd h0 h1
    · omega
  · exact (eq_of_beq_eq_true c1).symm.trans (eq_of_beq_eq_true c2)
lemma L4 (L:List ℕ) (m s:ℕ):∀ {k:ℕ},1 ≤ k->(∃ w∈L,w&&&m=s)->f9 L m s k≠0:=by
 induction L with
 | nil=>rintro k _ ⟨w,hw,_⟩;simp at hw
 | cons w ws ih =>
  intro k hk ⟨w',hw',he⟩
  unfold f9
  cases c1:Nat.beq (land w m) s
  · simp only [Bool.cond_false]
    refine ih (by omega) ⟨w',?_,he⟩
    simp only [mem_cons] at hw'
    rcases hw' with rfl | hw'
    · rw [nl,he,beq_refl] at c1;simp at c1
    · exact hw'
  · simp only [Bool.cond_true];omega
lemma L5 (L:List ℕ) (m s:ℕ):∀ {k:ℕ},f9 L m s k≠0->∃ w∈L,w&&&m=s:=by
 induction L with
 | nil=>intro k h;simp [f9] at h
 | cons w ws ih =>
  intro k h
  unfold f9 at h
  cases c1:Nat.beq (land w m) s <;> simp only [c1,Bool.cond_true,Bool.cond_false] at h
  · obtain ⟨w',hw',he⟩:=ih h;exact ⟨w',by simp [hw'],he⟩
  · exact ⟨w,by simp,eq_of_beq_eq_true c1⟩
lemma T1:rankP.length ≤ MAXR:=bank.len
lemma C6:∀ x,x∈rankP ↔ x∈rawP:=fun _ => Iff.rfl
lemma E7 (m s:ℕ):g9 m s ≤ MAXR:=by
 rcases u5 rankP m s 1 with h | ⟨_,h⟩
 · change g9 m s=0 at h;omega
 · have hlen:rankP.length ≤ MAXR:=T1
   change g9 m s < 1 + rankP.length at h;omega
lemma V8 (m x y:ℕ) (hx:g9 m x≠0) (he:g9 m x=g9 m y):x=y :=
 L6 rankP m (by omega) hx he
lemma x8 (m s:ℕ):g9 m s≠0 ↔ ∃ w∈rawP,w&&&m=s:=by
 constructor
 · intro h;obtain ⟨w,hw,e⟩:=L5 rankP m s h;exact ⟨w,(C6 w).1 hw,e⟩
 · rintro ⟨w,hw,e⟩;exact L4 rankP m s (by omega) ⟨w,(C6 w).2 hw,e⟩
lemma zb1 (mode:Bool) (dom:ℕ) (P:List ℕ) (mz s:ℕ):WOk P (mkW mode dom P mz s):=by
 have h01:∀ f:ℕ->Bool,∀ d∈P.map (fun n=>I5 (f n)),d ≤ 1:=by
  intro f d hd;simp only [mem_map] at hd;obtain ⟨n,_,rfl⟩:=hd;cases f n <;> simp [I5]
 have bt:∀ f:ℕ->Bool,∀ j < P.length,(pL (P.map fun n=>I5 (f n))).testBit (4 * j)=true->f (P.getD j 0)=true:=by
  intro f j hj h
  have h:=((W2 (h01 f) _).1 h).2.2
  rw [show 4 * j / 4=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢;cases hf:f P[j] <;> simp [I5,hf] at h ⊢
 refine ⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 · have:=P6 (h01 fun n=>Nat.beq (land s n) 0);rwa [length_map] at this
 · have:=P6 (h01 fun n=>Nat.beq (land s n) n);rwa [length_map] at this
 · exact eq_of_beq_eq_true (bt (fun n=>Nat.beq (land s n) 0) j hj h)
 · exact eq_of_beq_eq_true (bt (fun n=>Nat.beq (land s n) n) j hj h)
lemma U4 (o w:W) (t:List W):E6 o (w::t)=bif ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w::t else o::w::t) else w::E6 o t:=by
 change @Bool.rec (fun _=>List W) (w::E6 o t) (@Bool.rec (fun _=>List W) (o::w::t) (w::t) (Nat.beq o.tt w.tt)) (ble w.tt o.tt)=_
 cases ble w.tt o.tt <;> cases Nat.beq o.tt w.tt <;> rfl
def Srt (v:List W):Prop:=v.Pairwise (fun a b=>b.tt < a.tt)
lemma U3 {o:W} {v:List W} (hv:Srt v):Srt (E6 o v)/\(∀ w∈E6 o v,w=o\/w∈v)/\(∃ w∈E6 o v,w.tt=o.tt)/\∀ w∈v,w∈E6 o v:=by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [E6],⟨o,by simp [E6],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [U4]
  cases h1:ble x.tt o.tt with
  | true =>
   have hle:=le_of_ble_eq_true h1
   cases h2:Nat.beq o.tt x.tt with
   | true=>exact ⟨hv,fun w hw=>inr hw,⟨x,by simp,(eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
   | false =>
    have hne:o.tt≠x.tt:=fun e=>by rw [e,beq_refl] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
    simp only [mem_cons] at hw;rcases hw with rfl | hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have hlt:o.tt < x.tt:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
   · rcases i2 w hw with rfl | h
     · exact hlt
     · exact hp.1 w h
   · simp only [Bool.cond_false,mem_cons] at hw ⊢
     rcases hw with rfl | hw
     · simp
     · rcases i2 w hw with h | h <;> simp [h]
   · obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   · simp only [Bool.cond_false,mem_cons] at hw ⊢
     rcases hw with rfl | hw
     · simp
     · exact inr (i4 w hw)
lemma X7 (mode:Bool) (dom:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (Q5 mode dom P m L)/\(∀ w∈Q5 mode dom P m L,∃ x∈L,w=mkW mode dom P m (x&&&m))/\∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈Q5 mode dom P m L,w.tt=x&&&m:=by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [Q5],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:Q5 mode dom P m (y::L) =
   bif Nat.beq (land y m) 0 then Q5 mode dom P m L
   else bif Nat.beq (land y m) m then Q5 mode dom P m L
   else E6 (mkW mode dom P m (land y m)) (Q5 mode dom P m L):=by
   change @Bool.rec (fun _=>List W)
    (@Bool.rec (fun _=>List W) (E6 (mkW mode dom P m (land y m)) (Q5 mode dom P m L)) (Q5 mode dom P m L) (Nat.beq (land y m) m))
    (Q5 mode dom P m L) (Nat.beq (land y m) 0)=_
   cases Nat.beq (land y m) 0 <;> cases Nat.beq (land y m) m <;> rfl
  have old:∀ w∈Q5 mode dom P m L,∃ x∈y::L,w=mkW mode dom P m (x&&&m):=fun w hw=>by
   obtain ⟨x,hx,e'⟩:=i2 w hw;exact ⟨x,by simp [hx],e'⟩
  rw [e]
  cases h1:Nat.beq (land y m) 0 with
  | true =>
   refine ⟨i1,old,fun x hx h2 h3=>?_⟩
   simp only [mem_cons] at hx;rcases hx with rfl | hx
   · exact absurd (eq_of_beq_eq_true h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases h1':Nat.beq (land y m) m with
   | true =>
    refine ⟨i1,old,fun x hx h2 h3=>?_⟩
    simp only [mem_cons] at hx;rcases hx with rfl | hx
    · exact absurd (eq_of_beq_eq_true h1') h3
    · exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=U3 (o:=mkW mode dom P m (land y m)) i1
    refine ⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl | h
      · exact ⟨y,by simp,rfl⟩
      · exact old w h
    · simp only [mem_cons] at hx;rcases hx with rfl | hx
      · exact j3
      · obtain ⟨w,hw,e'⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e'⟩
lemma K3 {L:List ℕ} {mz tm:ℕ} (h:u7 L mz tm=false):∀ w∈L,w&&&mz≠tm:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  change (selectBool (u7 t mz tm) true (Nat.beq (land a mz) tm))=false at h
  rw [bR] at h
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · intro he;rw [nl,he,beq_refl] at h;simp at h
  · refine ih ?_ w hw
    revert h;cases Nat.beq (land a mz) tm <;> simp
lemma N1 {L:List ℕ} {mz tm:ℕ} (h:u7 L mz tm=true):∃ w∈L,w&&&mz=tm:=by
 induction L with
 | nil=>simp [u7] at h
 | cons a t ih =>
  change (selectBool (u7 t mz tm) true (Nat.beq (land a mz) tm))=true at h
  rw [bR] at h
  cases ha:Nat.beq (land a mz) tm
  · rw [ha,Bool.cond_false] at h;obtain ⟨w,hw,he⟩:=ih h;exact ⟨w,by simp [hw],he⟩
  · exact ⟨a,by simp,eq_of_beq_eq_true ha⟩
def WZ (m:ℕ):Set ℕ:=(fun w=>w&&&m) '' {w | w∈rawP}
def Imp (m L:ℕ):Prop :=
 T&&&m≠0/\T&&&m≠m/\∀ q < L,¬ Sol Z0 m (T&&&m) q (C m (WZ m))
def a9 (σ:ℕ->ℕ) (x:ℕ):ℕ :=
 (List.range a8).foldl (fun acc i=>if x.testBit i then acc|||(1<<<σ i) else acc) 0
lemma n0 (σ:ℕ->ℕ) (x:ℕ):∀ (L:List ℕ) (acc k:ℕ),(L.foldl (fun acc i=>if x.testBit i then acc|||(1<<<σ i) else acc) acc).testBit k=true ↔ acc.testBit k=true\/∃ i∈L,x.testBit i=true/\σ i=k:=by
 intro L
 induction L with
 | nil=>intro acc k;simp
 | cons a rest ih =>
  intro acc k
  simp only [List.foldl_cons,ih]
  by_cases ha:x.testBit a=true
  · rw [ite_eq_left ha,testBit_or,or_eq_true,b9]
    constructor
    · rintro ((h | h) | ⟨i,hi,hxi,hsi⟩)
      · exact inl h
      · exact inr ⟨a,by simp,ha,(of_decide_eq_true h).symm⟩
      · exact inr ⟨i,by simp [hi],hxi,hsi⟩
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact inl (inl h)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact inl (inr (by simp [hsi]))
        · exact inr ⟨i,hi,hxi,hsi⟩
  · rw [ite_eq_right ha]
    constructor
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact inl h
      · exact inr ⟨i,by simp [hi],hxi,hsi⟩
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact inl h
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd hxi ha
        · exact inr ⟨i,hi,hxi,hsi⟩
lemma e3 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x k:ℕ):(a9 σ x).testBit k=if k < a8 then x.testBit (σ k) else false:=by
 by_cases hk:k < a8
 · rw [ite_eq_left hk]
   cases hx:x.testBit (σ k) with
   | true =>
    exact (n0 σ x (List.range a8) 0 k).2
     (inr ⟨σ k,List.mem_range.2 (hσ_lt k hk),hx,hσ_inv k hk⟩)
   | false =>
    cases hp:(a9 σ x).testBit k with
    | false=>rfl
    | true =>
     rcases (n0 σ x (List.range a8) 0 k).1 hp with h0 | ⟨i,hi,hxi,hsi⟩
     · simp at h0
     · have hi':i < a8:=List.mem_range.1 hi
       have heq:i=σ k:=by rw [← hsi,hσ_inv i hi']
       rw [heq] at hxi;rw [hx] at hxi;simp at hxi
 · rw [ite_eq_right hk]
   cases hp:(a9 σ x).testBit k with
   | false=>rfl
   | true =>
    rcases (n0 σ x (List.range a8) 0 k).1 hp with h0 | ⟨i,hi,_,hsi⟩
    · simp at h0
    · have:=hσ_lt i (List.mem_range.1 hi);omega
lemma o4 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) {x:ℕ} (hx:x < 2 ^ a8):a9 σ (a9 σ x)=x:=by
 apply eq_of_testBit_eq;intro k
 rw [e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · rw [ite_eq_left hk,e3 hσ_lt hσ_inv,ite_eq_left (hσ_lt k hk),hσ_inv k hk]
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
lemma L7 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) {x y:ℕ} (hx:x < 2 ^ a8) (hy:y < 2 ^ a8) (heq:a9 σ x=a9 σ y):x=y:=by
 have:=congrArg (a9 σ) heq
 rwa [o4 hσ_lt hσ_inv hx,o4 hσ_lt hσ_inv hy] at this
lemma r8 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x y:ℕ):a9 σ (x&&&y)=a9 σ x&&&a9 σ y:=by
 apply eq_of_testBit_eq;intro k
 rw [testBit_and,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · simp [hk,testBit_and]
 · simp [hk]
lemma O0 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x y:ℕ):a9 σ (x|||y)=a9 σ x|||a9 σ y:=by
 apply eq_of_testBit_eq;intro k
 rw [testBit_or,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · simp [hk,testBit_or]
 · simp [hk]
lemma F4 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (d:Bool) (x y:ℕ):a9 σ (op d x y)=op d (a9 σ x) (a9 σ y):=by
 cases d
 · exact r8 hσ_lt hσ_inv x y
 · exact O0 hσ_lt hσ_inv x y
lemma x7 {π:ℕ->ℕ} {ra rb:ℕ} {d:Bool} (ha:ra ≤ 12) (hb:rb ≤ 12):symKey π (gkey ra rb d)=gkey (π ra) (π rb) d:=by
 have aux:∀ {x y:ℕ},x ≤ y->y ≤ 12->symKey π (x * 32 + y * 2 + (bif d then 1 else 0))=gkey (π x) (π y) d:=by
  intro x y _ hy
  unfold symKey
  cases d <;> simp only [Bool.cond_false,Bool.cond_true]
  · have h1:(x * 32 + y * 2 + 0) / 32=x:=by omega
    have h2:((x * 32 + y * 2 + 0) % 32) / 2=y:=by omega
    have h3:(x * 32 + y * 2 + 0) % 2=0:=by omega
    rw [h1,h2,h3];rfl
  · have h1:(x * 32 + y * 2 + 1) / 32=x:=by omega
    have h2:((x * 32 + y * 2 + 1) % 32) / 2=y:=by omega
    have h3:(x * 32 + y * 2 + 1) % 2=1:=by omega
    rw [h1,h2,h3];rfl
 unfold gkey
 cases hle:ble ra rb with
 | true=>simp only [Bool.cond_true];exact aux (le_of_ble_eq_true hle) hb
 | false =>
  have hgt:rb < ra:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at hle;simp at hle
  simp only [Bool.cond_false]
  exact (aux (by omega) ha).trans (n8 (π rb) (π ra) d)
lemma LiveG.perm {σ π:ℕ->ℕ} {mz tm:ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (hmz:mz < 2 ^ a8) (heqT:a9 σ tm=tm) (hRle:∀ x,g9 mz x ≤ 12) (hπ0:π 0=0) (hπ_inv:∀ i ≤ 12,π (π i)=i) (hσR:∀ x,x&&&mz=x->g9 mz (a9 σ x)=π (g9 mz x)):∀ {k:ℕ} {S G:Finset ℕ},(∀ x∈S,x&&&mz=x)->LiveG (g9 mz) mz tm k S G->LiveG (g9 mz) mz tm k (S.image (a9 σ)) (G.image (symKey π)):=by
 classical
 have hsub_lt:∀ {x:ℕ},x&&&mz=x->x < 2 ^ a8:=fun {x} hx =>
  lt_of_le_of_lt (by rw [← hx];exact and_le_right) hmz
 have hπ_ne0:∀ {i:ℕ},i ≤ 12->(π i≠0 ↔ i≠0):=fun {i} hi =>
  ⟨fun h e=>h (e▸hπ0),fun h e=>h (by rw [← hπ_inv i hi,e,hπ0])⟩
 intro k S G hS hl
 induction hl with
 | stop =>
  simp only [Finset.image_singleton,Finset.image_empty,heqT]
  exact .stop
 | @bi k d a b U G' hab hl ih =>
  have haS:a&&&mz=a:=hS a (by simp)
  have hbS:b&&&mz=b:=hS b (by simp)
  have hUS:∀ x∈insert (op d a b) U,x&&&mz=x:=fun x hx=>by
   rcases Finset.mem_insert.1 hx with rfl | hx
   · rw [r7,haS,hbS]
   · exact hS x (by simp [hx])
  have ih':=ih hUS
  have hab':a9 σ a≠a9 σ b:=fun e=>hab (L7 hσ_lt hσ_inv (hsub_lt haS) (hsub_lt hbS) e)
  have hstep:=LiveG.bi (d:=d) (a:=a9 σ a) (b:=a9 σ b) (U:=U.image (a9 σ)) hab'
   (by rwa [← F4 hσ_lt hσ_inv,← image_insert])
  rw [image_insert,image_insert]
  have hRa:g9 mz (a9 σ a)=π (g9 mz a):=hσR a haS
  have hRb:g9 mz (a9 σ b)=π (g9 mz b):=hσR b hbS
  have hiff:(g9 mz (a9 σ a)≠0/\g9 mz (a9 σ b)≠0) ↔ (g9 mz a≠0/\g9 mz b≠0):=by
   rw [hRa,hRb,hπ_ne0 (hRle a),hπ_ne0 (hRle b)]
  by_cases hW:g9 mz a≠0/\g9 mz b≠0
  · have hW':g9 mz (a9 σ a)≠0/\g9 mz (a9 σ b)≠0:=hiff.2 hW
    rw [ite_eq_left hW'] at hstep
    rw [ite_eq_left hW,image_insert,x7 (hRle a) (hRle b),← hRa,← hRb]
    exact hstep
  · have hW':¬ (g9 mz (a9 σ a)≠0/\g9 mz (a9 σ b)≠0):=fun h=>hW (hiff.1 h)
    rw [ite_eq_right hW'] at hstep
    rw [ite_eq_right hW]
    exact hstep
lemma E4 {g K:ℕ} {P:List ℕ} (hg:g=pk P.length (fun _=>8)):∀ (xs:List X) (n:ℕ) (b:ℕ->ℕ) (acc:List W) (h:ℕ->List W->Bool),(∀ e∈xs,WOk P e.w)->(∀ j < P.length,b j ≤ 7)->g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h=false->∀ r:List W,r.Sublist (xs.map X.w)->(∀ e∈xs,e.x≠0->e.w∈r)->(xs.map (fun e=>e.w.tt)).Nodup->2 ≤ n + r.length->n + r.length ≤ K + 1->(∀ j < P.length,cnt acc j + cnt r j ≤ b j)->h (pk P.length (fun j=>8 + b j - (cnt acc j + cnt r j))) r=false:=by
 intro xs
 induction xs with
 | nil =>
  intro n b acc h _ _ hh r hr _ _ h2 _ _
  rcases List.sublist_nil.1 hr with rfl
  change (selectBool false (h (pk P.length (fun j=>8 + b j - cnt acc j)) []) (ble 2 n))=false at hh
  rw [bR,ble_eq_true_of_le (by simpa using h2),Bool.cond_true] at hh
  simpa [cnt] using hh
 | cons e xs ih =>
  intro n b acc h hwok hb hh r hr hess hnd h2 hK hcnt
  rw [map_cons,nodup_cons] at hnd
  have hww:=hwok e (by simp)
  have hvw:∀ u∈xs,WOk P u.w:=fun u hu=>hwok u (by simp [hu])
  change (selectBool
   (selectBool false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
   (st (Nat.sub (pk P.length (fun j=>8 + b j - cnt acc j)) e.w.c) fun z' =>
    selectBool
     (selectBool false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
     (selectBool
      (selectBool false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
      true
      (g6 g K xs (Nat.succ n) z' (fun z0 r=>h z0 (e.w::r))))
     (Nat.beq (land z' g) g))
   (ble (Nat.succ n) (Nat.succ K)))=false at hh
  rw [bR] at hh
  cases hr with
  | cons _ hr' =>
   have hnotmem:e.w∉r:=fun hm=>by
    have h1:e.w∈xs.map X.w:=hr'.subset hm
    obtain ⟨u,hu,heu⟩:=List.mem_map.1 h1
    exact hnd.1 (List.mem_map.2 ⟨u,hu,congrArg W.tt heu⟩)
   have hex0:e.x=0:=by by_contra hne;exact hnotmem (hess e (by simp) hne)
   have hbeq0:Nat.beq e.x 0=true:=by rw [hex0];rfl
   have hskip:g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h=false:=by
    cases hble:ble (Nat.succ n) (Nat.succ K)
    · rw [hble,Bool.cond_false,bR,hbeq0,Bool.cond_true] at hh;exact hh
    · rw [hble,Bool.cond_true,d9,bR] at hh
      cases hgd:Nat.beq (land _ g) g
      · rw [hgd,Bool.cond_false,bR,hbeq0,Bool.cond_true] at hh;exact hh
      · rw [hgd,Bool.cond_true,bR] at hh
        revert hh;cases g6 g K xs (Nat.succ n) _ _ <;> simp [hbeq0]
   exact ih n b acc h hvw hb hskip r hr' (fun u hu hux=>hess u (by simp [hu]) hux) hnd.2 h2 hK hcnt
  | cons_cons _ hr' =>
   rename_i r'
   have hn1:ble (Nat.succ n) (Nat.succ K)=true:=ble_eq_true_of_le (by simp at hK;omega)
   rw [hn1,Bool.cond_true,d9,bR] at hh
   have hsub_z:Nat.sub (pk P.length (fun j=>8 + b j - cnt acc j)) e.w.c =
    pk P.length (fun j=>8 + b j - cnt (e.w::acc) j):=by
    change pk P.length (fun j=>8 + b j - cnt acc j) - e.w.c=_
    rw [Q2 hww,J2]
    · refine p7 fun j hj=>?_
      have hc:=hcnt j hj;simp only [l5] at hc ⊢;omega
    · intro j hj;have hc:=hcnt j hj;simp only [l5] at hc;omega
   have hgd:Nat.beq (land (pk P.length (fun j=>8 + b j - cnt (e.w::acc) j)) g) g=true:=by
    change (pk P.length (fun j=>8 + b j - cnt (e.w::acc) j)&&&g == g)=true
    rw [beq_iff_eq,hg,x9 (fun j hj=>by have:=hb j hj;omega)]
    intro j hj;have hc:=hcnt j hj;simp only [l5] at hc ⊢;omega
   rw [hsub_z,hgd,Bool.cond_true,bR] at hh
   have hrec:g6 g K xs (Nat.succ n) (pk P.length (fun j=>8 + b j - cnt (e.w::acc) j)) (fun z0 r=>h z0 (e.w::r))=false:=by
    revert hh;cases g6 g K xs (Nat.succ n) _ _ <;> simp
   have hess':∀ u∈xs,u.x≠0->u.w∈r':=fun u hu hux=>by
    rcases List.mem_cons.1 (hess u (by simp [hu]) hux) with heq | hm
    · exfalso;exact hnd.1 (List.mem_map.2 ⟨u,hu,congrArg W.tt heq⟩)
    · exact hm
   have hres:=ih (Nat.succ n) b (e.w::acc) (fun z0 r=>h z0 (e.w::r)) hvw hb hrec r' hr' hess' hnd.2
    (by simp at h2;omega) (by simp at hK;omega)
    (fun j hj=>by have hc:=hcnt j hj;simp only [l5] at hc ⊢;omega)
   have heqz:pk P.length (fun j=>8 + b j - (cnt (e.w::acc) j + cnt r' j)) =
    pk P.length (fun j=>8 + b j - (cnt acc j + cnt (e.w::r') j)) :=
    p7 fun j _=>by simp only [l5];omega
   rw [heqz] at hres;exact hres
lemma I8 {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (Xctx:Ctx mode dom mz tm fm g P) {R:ℕ->ℕ} (hRle:∀ x,R x ≤ MAXR) (hR15:MAXR ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {K z:ℕ} {v:List W} {S G:Finset ℕ} {M:List Shard} (hM_ne:M≠[]) (hM_ph2:∀ k1∈allKeys,(∃ hG:G.Nonempty,k1=G.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true) (hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2->(∃ hG:G.Nonempty,k1=G.min' hG/\∃ hG2:(G.erase k1).Nonempty,k2=(G.erase k1).min' hG2)->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true) (hM_k3:∀ k1∈allKeys,∀ k2∈allKeys,∀ k3∈allKeys,k1 < k2->k2 < k3->(∃ hG:G.Nonempty,k1=G.min' hG/\∃ hG2:(G.erase k1).Nonempty,k2=(G.erase k1).min' hG2)->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\((Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true)\/hb p.h3 k3=true)) (h:∀ p∈M,Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) z v=false) (hs:p4 mode dom mz P tm K z v S) (hcod:∀ w∈v,w.r=R w.tt) (hallR:∀ x∈S,R x≠0) {k':ℕ} (hk:k' ≤ K) (hlG:LiveG R mz tm k' S G) (hmW:∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ)))):False:=by
 have hRle15:∀ x,R x ≤ 15:=fun x=>le_trans (hRle x) hR15
 have hl:Live Z0 mz tm k' S:=hlG.toZ0
 have hmin:Min Z0 mz tm k' S:=⟨hl,fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
 have un:∀ p∈M,∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a) /\
  (y=0) /\
  
  o6 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 p.h1 (K7 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) (K - 1)) g (K - y) v.length v1 v2 z v xs=false:=by
  intro p hp
  have hp':=h p hp
  obtain ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩:=frontier_failure Xctx hs hmin hk hp'
  exact ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hy⟩
 by_cases hGe:G=∅
 · cases hlG.toR hGe with
   | stop =>
    have ⟨p0,hp0⟩:∃ p,p∈M:=by cases M with | nil=>exact absurd rfl hM_ne | cons p _=>exact ⟨p,by simp⟩
    obtain ⟨_,_,_,_,hlen,_,_,_,_⟩:=un p0 hp0
    have h1:({tm}:Finset ℕ).card=1:=by simp
    have:=hs.rep.card;omega
   | @bi k0 d a b U _ hal _ =>
    rcases hal with ha0 | hb0
    · exact hallR a (by simp) ha0
    · exact hallR b (by simp) hb0
 · have hG:G.Nonempty:=Finset.nonempty_iff_ne_empty.2 hGe
   obtain ⟨k0,d1,a1,b1,S1,rfl,ha1,hb1,hg1,hbi1,hlG1⟩:=y6 hRle15 hRinj hlG hmW hG
   obtain ⟨K,rfl⟩:∃ j,K=j + 1:=⟨K - 1,by omega⟩
   have hne1:R a1≠R b1:=fun e=>hbi1.1 (hRinj a1 b1 ha1 e)
   have hk1_mem:gkey (R a1) (R b1) d1∈allKeys :=
    n7 (by omega) (hRle a1) (by omega) (hRle b1) hne1
   have hfr1:R (op d1 a1 b1)=0:=by
    by_contra hne
    refine hmW k0 (by omega) (hlG1.toZ0.sol.mono le_rfl fun x hx=>?_)
    have hx':=hbi1.sub.2.2 hx;simp only [mem_insert] at hx'
    rcases hx' with rfl | hx';exacts [inl (inl hne),inl (inr hx')]
   have hmW1:=B5 hbi1 hmW
   have hmin1:Min Z0 mz tm k0 S1:=⟨hlG1.toZ0,fun q hq hs'=>hmW1 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
   have step1:∀ p∈M,hb p.h1 (gkey (R a1) (R b1) d1)=true ->
    ∃ z1 r1,K7 mode dom tm fm g (K + 1) p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1=false /\
     p4 mode dom mz P tm K z1 r1 S1/\∀ w∈r1,w.r=R w.tt:=by
    intro p hp hhb1
    obtain ⟨xs,y,v1,v2,_,hmap,hxok,hyk,hnode⟩:=un p hp
    subst y
    have hSe:=childBudget hmin hk hbi1 hlG1.toZ0
    obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=D0 Xctx hs hmin (by omega) rfl hmap hxok hSe id (fun _=>rfl) hbi1 hlG1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
    refine ⟨z1,r1,hf1,hst1,fun w hw=>?_⟩
    rcases hmem1 w hw with ⟨e1,e2⟩ | h'
    · rw [e1,e2,hfr1]
    · exact hcod w h'
   by_cases hG1e:G.erase (G.min' hG)=∅
   · obtain ⟨p,hpM,hhb1,hph2⟩:=hM_ph2 _ hk1_mem ⟨hG,hg1⟩
     obtain ⟨z1,r1,htc2,hst1,hcod1⟩:=step1 p hpM hhb1
     obtain ⟨xs1,y1,v1',v2',hlen1,hmap1,hxok1,hyk1,_,hnp1⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
     exact n5 Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) (hlG1.toR hG1e) hmW1 hyk1 (hnp1 hph2)
   · have hG1:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 hG1e
     obtain ⟨k1,d2,a2,b2,S2,rfl,ha2,hb2,hg2,hbi2,hlG2⟩:=y6 hRle15 hRinj hlG1 hmW1 hG1
     have hg1_lt_g2:gkey (R a1) (R b1) d1 < gkey (R a2) (R b2) d2:=by
      have hmem:=min'_mem _ hG1
      rw [mem_erase] at hmem
      have hle:=min'_le G _ hmem.2
      omega
     have hne2:R a2≠R b2:=fun e=>hbi2.1 (hRinj a2 b2 ha2 e)
     have hk2_mem:gkey (R a2) (R b2) d2∈allKeys :=
      n7 (by omega) (hRle a2) (by omega) (hRle b2) hne2
     obtain ⟨K',rfl⟩:∃ j,K=j + 1:=⟨K - 1,by omega⟩
     have hfr2:R (op d2 a2 b2)=0:=by
      by_contra hne
      refine hmW1 k1 (by omega) (hlG2.toZ0.sol.mono le_rfl fun x hx=>?_)
      have hx':=hbi2.sub.2.2 hx;simp only [mem_insert] at hx'
      rcases hx' with rfl | hx';exacts [inl (inl hne),inl (inr hx')]
     have hmW2:=B5 hbi2 hmW1
     have hmin2:Min Z0 mz tm k1 S2:=⟨hlG2.toZ0,fun q hq hs'=>hmW2 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
     have hlb2:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1),gkey (R a2) (R b2) d2 + 1 ≤ g:=by
      intro g hg;rw [mem_erase] at hg;have hle:=min'_le _ g hg.2;omega
     have hstep2_wit:∃ hG:G.Nonempty,gkey (R a1) (R b1) d1=G.min' hG /\
      ∃ hG2:(G.erase (gkey (R a1) (R b1) d1)).Nonempty,gkey (R a2) (R b2) d2=(G.erase (gkey (R a1) (R b1) d1)).min' hG2 :=
      ⟨hG,hg1,hg1▸hG1,by rw [hg2];congr 1;exact congrArg G.erase hg1.symm⟩
     have step2:∀ p∈M,hb p.h1 (gkey (R a1) (R b1) d1)=true->hb p.h2 (gkey (R a2) (R b2) d2)=true ->
      ∃ z2 r2,
       (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
        (K6 mode dom tm fm g (K' + 2) p.h3 p.ph3 (bif mode then a6 fm else a6 tm) K')
        (A0 mode dom tm fm g (K' + 2) (bif mode then a6 fm else a6 tm) (K' + 2) K')
        (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
        (gkey (R a2) (R b2) d2 + 1) z2 r2=false /\
       p4 mode dom mz P tm K' z2 r2 S2/\∀ w∈r2,w.r=R w.tt:=by
      intro p hpM hhb1 hhb2
      obtain ⟨z1,r1,htc2,hst1,hcod1⟩:=step1 p hpM hhb1
      obtain ⟨xs1,y1,v1',v2',_,hmap1,hxok1,hyk1,hnode2,_⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
      subst y1
      have hSe2:=childBudget (k:=K'+1) hmin1 (by omega) hbi2 hlG2.toZ0
      obtain ⟨z2,r2,hf2,hst2,hmem2⟩:=D0 Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 id (fun _=>rfl) hbi2 hlG2.toZ0 hcod1 ha2 hb2 (by omega) hhb2 hnode2
      refine ⟨z2,r2,hf2,hst2,fun w hw=>?_⟩
      rcases hmem2 w hw with ⟨e1,e2⟩ | h'
      · rw [e1,e2,hfr2]
      · exact hcod1 w h'
     set G2:=(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1)
     by_cases hG2e:G2=∅
     · obtain ⟨p,hpM,hhb1,hhb2,hph3⟩:=hM_k2_ph3 _ hk1_mem _ hk2_mem hg1_lt_g2 hstep2_wit
       obtain ⟨z2,r2,hf2,hst2,hcod2⟩:=step2 p hpM hhb1 hhb2
       cases hfast:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
        rw [hfast] at hf2
        exact y4 Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 k1 (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
        rw [hfast] at hf2
        obtain ⟨xs2,y2,v1'',v2'',hlen2,hmap2,hxok2,hyk2,_,hnp2⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        exact n5 Xctx hst2 hcod2 hlen2 hmap2 hxok2 (by omega) (by omega) (hlG2.toR hG2e) hmW2 hyk2 (hnp2 hph3)
     · have hG2:G2.Nonempty:=Finset.nonempty_iff_ne_empty.2 hG2e
       obtain ⟨k2,d3,a3,b3,S3,rfl,ha3,hb3,hg3,hbi3,hlG3⟩:=y6 hRle15 hRinj hlG2 hmW2 hG2
       have hg2_lt_g3:gkey (R a2) (R b2) d2 < gkey (R a3) (R b3) d3:=by
        have hmem:=min'_mem _ hG2
        rw [mem_erase] at hmem
        have hle:=min'_le _ _ hmem.2
        omega
       have hne3:R a3≠R b3:=fun e=>hbi3.1 (hRinj a3 b3 ha3 e)
       have hk3_mem:gkey (R a3) (R b3) d3∈allKeys :=
        n7 (by omega) (hRle a3) (by omega) (hRle b3) hne3
       obtain ⟨p,hpM,hhb1,hhb2,hp3⟩:=hM_k3 _ hk1_mem _ hk2_mem _ hk3_mem hg1_lt_g2 hg2_lt_g3 hstep2_wit
       obtain ⟨z2,r2,hf2,hst2,hcod2⟩:=step2 p hpM hhb1 hhb2
       cases hfast:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
        rw [hfast] at hf2
        exact y4 Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 (k2 + 1) (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
        rw [hfast] at hf2
        have hhb3:hb p.h3 (gkey (R a3) (R b3) d3)=true:=by
         rcases hp3 with ⟨e1,e2⟩ | h3
         · rw [e1,e2] at hfast;simp at hfast
         · exact h3
        obtain ⟨xs2,y2,v1'',v2'',_,hmap2,hxok2,hyk2,hnode3,_⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        obtain ⟨K'',rfl⟩:∃ j,K'=j + 1:=⟨K' - 1,by omega⟩
        subst y2
        have hSe3:=childBudget (k:=K''+1) hmin2 (by omega) hbi3 hlG3.toZ0
        obtain ⟨z3,r3,hf3,hst3,hmem3⟩:=D0 Xctx hst2 hmin2 (by omega) rfl hmap2 hxok2 hSe3 id (fun _=>rfl) hbi3 hlG3.toZ0 hcod2 ha3 hb3 (by omega) hhb3 hnode3
        have hfr3:R (op d3 a3 b3)=0:=by
         by_contra hne
         refine hmW2 k2 (by omega) (hlG3.toZ0.sol.mono le_rfl fun x hx=>?_)
         have hx':=hbi3.sub.2.2 hx;simp only [mem_insert] at hx'
         rcases hx' with rfl | hx';exacts [inl (inl hne),inl (inr hx')]
        have hcod3:∀ w∈r3,w.r=R w.tt:=fun w hw=>by
         rcases hmem3 w hw with ⟨e1,e2⟩ | h'
         · rw [e1,e2,hfr3]
         · exact hcod2 w h'
        have hlb3:∀ g∈G2.erase (G2.min' hG2),gkey (R a3) (R b3) d3 + 1 ≤ g:=by
         intro g hg;rw [mem_erase] at hg;have hle:=min'_le _ g hg.2;omega
        exact y4 Xctx hRle15 hRinj (K'' + 3) K'' (gkey (R a3) (R b3) d3 + 1) z3 r3 S3 hf3 hst3 hcod3 k2 (by omega) (by omega) (hlG3.toLiveL hlb3) (B5 hbi3 hmW2)
lemma i9 (x k:ℕ):hb x k=x.testBit k:=by
 unfold hb
 change ((x>>>k)&&&1 == 1)=x.testBit k
 rw [Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
 cases h:(x / 2 ^ k) % 2 with
 | zero=>rfl
 | succ m =>
  have hlt:(x / 2 ^ k) % 2 < 2:=mod_lt _ (by omega)
  have hm:m=0:=by omega
  subst hm;rfl
lemma B6 {k1 k2:ℕ}:∀ {M:List Shard},hb (n4 k1 M) k2=true->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true:=by
 intro M
 induction M with
 | nil=>intro h;rw [n4,i9,zero_testBit] at h;simp at h
 | cons p ps ih =>
  intro h
  change hb (selectNat (n4 k1 ps)
   (selectNat (n4 k1 ps) (lor p.h2 (n4 k1 ps)) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
   (hb p.h1 k1)) k2=true at h
  cases h1:hb p.h1 k1 with
  | false=>rw [h1] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
  | true =>
   rw [h1] at h
   cases h3:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
   | false=>rw [h3] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
   | true =>
    rw [h3] at h;simp only [and_eq_true] at h3
    rw [i9] at h;change (p.h2|||n4 k1 ps).testBit k2=true at h
    rw [testBit_or,or_eq_true,← i9,← i9] at h
    rcases h with hp2 | hps
    · exact ⟨p,by simp,h1,hp2,h3.1,h3.2⟩
    · obtain ⟨q,hq,hr⟩:=ih hps;exact ⟨q,by simp [hq],hr⟩
lemma X0 {k1 k2 k3:ℕ}:∀ {M:List Shard},hb (F9 k1 k2 M) k3=true->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\hb p.h3 k3=true:=by
 intro M
 induction M with
 | nil=>intro h;rw [F9,i9,zero_testBit] at h;simp at h
 | cons p ps ih =>
  intro h
  change hb (selectNat (F9 k1 k2 ps)
   (selectNat (F9 k1 k2 ps) (lor p.h3 (F9 k1 k2 ps)) (hb p.h2 k2))
   (hb p.h1 k1)) k3=true at h
  cases h1:hb p.h1 k1 with
  | false=>rw [h1] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
  | true =>
   rw [h1] at h
   cases h2:hb p.h2 k2 with
   | false=>rw [h2] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
   | true =>
    rw [h2] at h
    rw [i9] at h;change (p.h3|||F9 k1 k2 ps).testBit k3=true at h
    rw [testBit_or,or_eq_true,← i9,← i9] at h
    rcases h with hp3 | hps
    · exact ⟨p,by simp,h1,h2,hp3⟩
    · obtain ⟨q,hq,hr⟩:=ih hps;exact ⟨q,by simp [hq],hr⟩
noncomputable def y5 (G:Finset ℕ):ℕ :=
 if h1:G.Nonempty then
  let g1:=G.min' h1
  let g2:=if h2:(G.erase g1).Nonempty then (G.erase g1).min' h2 else 1023
  g1 * 1024 + g2
 else 1023 * 1024 + 1023
theorem imp_of_chk_sym {σ π:ℕ->ℕ} {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hσ_lt:∀ i:Fin a8,σ i.val < a8) (hσ_inv:∀ i:Fin a8,σ (σ i.val)=i.val) (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (heqm:a9 σ mz=mz) (heqT:a9 σ (T&&&mz)=T&&&mz) (hrawP_sym:∀ w∈rawP,a9 σ w∈rawP) (hπ0:π 0=0) (hπ_inv:∀ i:Fin (MAXR + 1),π (π i.val)=i.val) (hπ_le:∀ i:Fin (MAXR + 1),π i.val ≤ MAXR) (hσR_raw:∀ w∈rankP,g9 mz (a9 σ (w&&&mz))=π (g9 mz (w&&&mz))) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp e.1 e.2) (hM_ne:M≠[]) (hM:mFullSym π M=true) (hchk:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp mz (K + 1):=by
 classical
 have hlt:∀ i < a8,σ i < a8:=fun i h=>hσ_lt ⟨i,h⟩
 have hinv:∀ i < a8,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩
 have hπ_inv':∀ i ≤ 12,π (π i)=i:=fun i hi=>hπ_inv ⟨i,by unfold MAXR;omega⟩
 have hπ_le':∀ i ≤ 12,π i ≤ 12:=fun i hi=>hπ_le ⟨i,by unfold MAXR;omega⟩
 have ⟨p0,hp0⟩:∃ p,p∈M:=by cases M with | nil=>exact absurd rfl hM_ne | cons p _=>exact ⟨p,by simp⟩
 set tm:=T&&&mz
 set fm:=mz^^^tm
 have hchk0:=hchk p0 hp0
 unfold chk at hchk0;simp only [bR] at hchk0
 have hT0:tm≠0:=by intro e;change T&&&mz=0 at e;rw [nl,e,beq_refl] at hchk0;simp at hchk0
 have hT1:tm≠mz:=by
  intro e;change T&&&mz=mz at e
  have hb0:Nat.beq (T&&&mz) 0=false:=I6 hT0
  rw [nl,hb0,Bool.cond_false,e,beq_refl] at hchk0;simp at hchk0
 have hraw:∀ w∈rawP,w&&&mz≠tm:=by
  have hb0:Nat.beq (T&&&mz) 0=false:=I6 hT0
  have hb1:Nat.beq (T&&&mz) mz=false:=I6 hT1
  rw [nl,hb0,hb1,Bool.cond_false,Bool.cond_false] at hchk0
  refine K3 ?_;revert hchk0;cases u7 rawP mz (T&&&mz) <;> simp
 have hσR:∀ x,x&&&mz=x->g9 mz (a9 σ x)=π (g9 mz x):=by
  intro x hx
  by_cases h0:g9 mz x=0
  · rw [h0,hπ0]
    by_contra hne
    obtain ⟨w,hw,he⟩:=(x8 mz (a9 σ x)).1 hne
    have hxlt:x < 2 ^ a8:=lt_of_le_of_lt (by rw [← hx];exact and_le_right) hmz
    have hx':a9 σ w&&&mz=x:=by
     rw [← heqm,← r8 hlt hinv,he,o4 hlt hinv hxlt]
    exact ((x8 mz x).2 ⟨a9 σ w,hrawP_sym w hw,hx'⟩) h0
  · obtain ⟨w,hw,rfl⟩:=(x8 mz x).1 h0
    exact hσR_raw w ((C6 w).2 hw)
 have hsymKey_inv:∀ k∈allKeys,symKey π (symKey π k)=k:=by
  intro k hk
  unfold allKeys at hk
  rw [mem_flatMap] at hk;obtain ⟨i,hi,hk⟩:=hk
  rw [mem_flatMap] at hk;obtain ⟨j,hj,hk⟩:=hk
  rw [List.mem_range] at hi hj
  by_cases hij:i < j
  · rw [ite_eq_left hij] at hk
    simp only [mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;>
     rw [x7 (by unfold MAXR at hi;omega) (by unfold MAXR at hj;omega),
      x7 (hπ_le' (i + 1) (by unfold MAXR at hi;omega)) (hπ_le' (j + 1) (by unfold MAXR at hj;omega)),
      hπ_inv' (i + 1) (by unfold MAXR at hi;omega),hπ_inv' (j + 1) (by unfold MAXR at hj;omega)]
  · rw [ite_eq_right hij] at hk;simp at hk
 refine ⟨hT0,hT1,fun q hq hsol=>?_⟩
 obtain ⟨k',hk',S_init,hSsub_init,hl_init⟩:=hsol.live
 have hk'K:k' ≤ K:=by omega
 have hex0:∃ r,Sol Z0 mz tm r (C mz (WZ mz)):=⟨k',hl_init.sol.mono le_rfl hSsub_init⟩
 obtain ⟨k0,hk0_le,hk0_sol,hk0_min⟩:∃ k0 ≤ K,Sol Z0 mz tm k0 (C mz (WZ mz))/\∀ r < k0,¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
  ⟨Nat.find hex0,le_trans (Nat.find_min' hex0 (hl_init.sol.mono le_rfl hSsub_init)) hk'K,Nat.find_spec hex0,fun r hr=>Nat.find_min hex0 hr⟩
 have hExSG:∃ sc,∃ (S0 G0:Finset ℕ),(S0:Set ℕ) ⊆ WZ mz/\LiveG (g9 mz) mz tm k0 S0 G0/\y5 G0=sc:=by
  obtain ⟨k1,hk1,S1,hS1sub,hl1⟩:=hk0_sol.live
  have hk1_eq:k0=k1:=by by_contra hne;exact hk0_min k1 (by omega) (hl1.sol.mono le_rfl hS1sub)
  subst hk1_eq
  have hS1_min:∀ r < k0,¬ Sol Z0 mz tm r (C mz S1):=fun r hr hs' =>
   hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx);exact hS1sub hx;exact inr hx))
  have hS1_sub_mz:∀ x∈S1,x&&&mz=x:=fun x hx=>by
   rcases hS1sub hx with ⟨w,_,rfl⟩ | (rfl | rfl)
   · rw [Nat.and_assoc,Nat.and_self]
   · simp
   · rw [Nat.and_self]
  have hT_mz:tm&&&mz=tm:=by change (T&&&mz)&&&mz=T&&&mz;rw [Nat.and_assoc,Nat.and_self]
  have hprop:=Min.proper hT_mz hT0 hT1 hS1_sub_mz ⟨hl1,hS1_min⟩
  have hS1_WZ:(S1:Set ℕ) ⊆ WZ mz:=fun x hx=>by
   rcases hS1sub hx with hw | (rfl | rfl)
   · exact hw
   · exact absurd hx hprop.1
   · exact absurd hx hprop.2
  obtain ⟨G1,hG1⟩:=hl1.toG (R:=g9 mz)
  exact ⟨y5 G1,S1,G1,hS1_WZ,hG1,rfl⟩
 obtain ⟨S0,G0,hS0_WZ,hlG0,hsc_eq⟩:=Nat.find_spec hExSG
 have hsc_min:∀ (S1 G1:Finset ℕ),(S1:Set ℕ) ⊆ WZ mz->LiveG (g9 mz) mz tm k0 S1 G1->y5 G0 ≤ y5 G1:=fun S1 G1 h1 h2=>by
  rw [hsc_eq];exact Nat.find_min' hExSG ⟨S1,G1,h1,h2,rfl⟩
 have hS0_sub_mz:∀ x∈S0,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,_,rfl⟩:=hS0_WZ hx;rw [Nat.and_assoc,Nat.and_self]
 have hS0_img_WZ:((S0.image (a9 σ):Finset ℕ):Set ℕ) ⊆ WZ mz:=by
  intro y hy;rw [mem_coe,Finset.mem_image] at hy
  obtain ⟨x,hxS,rfl⟩:=hy
  obtain ⟨w,hw,rfl⟩:=hS0_WZ hxS
  rw [r8 hlt hinv,heqm];exact ⟨a9 σ w,hrawP_sym w hw,rfl⟩
 have hlG0_sym:LiveG (g9 mz) mz tm k0 (S0.image (a9 σ)) (G0.image (symKey π)) :=
  hlG0.perm hlt hinv hmz heqT (E7 mz) hπ0 hπ_inv' hσR hS0_sub_mz
 have hsc_sym:y5 G0 ≤ y5 (G0.image (symKey π)):=hsc_min _ _ hS0_img_WZ hlG0_sym
 have hG0_lt:∀ g∈G0,g < 512:=hlG0.mem_lt (fun x=>le_trans (E7 mz x) (by decide))
 have hG0s_lt:∀ g∈G0.image (symKey π),g < 512:=hlG0_sym.mem_lt (fun x=>le_trans (E7 mz x) (by decide))
 have hmin1_sym:∀ (hG:G0.Nonempty),G0.min' hG ≤ symKey π (G0.min' hG):=by
  intro hG
  set g1:=G0.min' hG
  have hGs:(G0.image (symKey π)).Nonempty:=hG.image _
  set gs1:=(G0.image (symKey π)).min' hGs
  have hle_gs1:gs1 ≤ symKey π g1:=min'_le _ _ (mem_image_of_mem _ (min'_mem _ hG))
  have hg1_lt:g1 < 512:=hG0_lt g1 (min'_mem _ hG)
  have hgs1_lt:gs1 < 512:=hG0s_lt gs1 (min'_mem _ hGs)
  unfold y5 at hsc_sym
  rw [dite_eq_left hG,dite_eq_left hGs] at hsc_sym
  dsimp only at hsc_sym
  change g1 * 1024 + (if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
   gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  have h2_le:(if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0_lt _ (mem_of_mem_erase (min'_mem _ h2));omega
   · omega
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (mem_of_mem_erase (min'_mem _ h2));omega
   · omega
  have:g1 ≤ gs1:=by omega
  omega
 have hmin2_sym:∀ (hG:G0.Nonempty) (hG2:(G0.erase (G0.min' hG)).Nonempty),
  symKey π (G0.min' hG)=G0.min' hG->(G0.erase (G0.min' hG)).min' hG2∈allKeys ->
  (G0.erase (G0.min' hG)).min' hG2 ≤ symKey π ((G0.erase (G0.min' hG)).min' hG2):=by
  intro hG hG2 hfp hg2_all
  set g1:=G0.min' hG
  set g2:=(G0.erase g1).min' hG2
  have hGs:(G0.image (symKey π)).Nonempty:=hG.image _
  set gs1:=(G0.image (symKey π)).min' hGs
  have hgs1_le:gs1 ≤ g1:=by rw [← hfp];exact min'_le _ _ (mem_image_of_mem _ (min'_mem _ hG))
  have h2_lt:g2 < 512:=hG0_lt _ (mem_of_mem_erase (min'_mem _ hG2))
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (mem_of_mem_erase (min'_mem _ h2));omega
   · omega
  unfold y5 at hsc_sym
  rw [dite_eq_left hG,dite_eq_left hGs] at hsc_sym
  dsimp only at hsc_sym
  change g1 * 1024 + (if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
   gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  rw [dite_eq_left hG2] at hsc_sym
  change g1 * 1024 + g2 ≤ gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  have hgs1_eq:gs1=g1:=by omega
  have hg2_mem:g2∈G0/\g2≠g1:=by
   have hm:=min'_mem _ hG2;rw [mem_erase] at hm;exact ⟨hm.2,hm.1⟩
  have hsg2_ne:symKey π g2≠gs1:=by
   rw [hgs1_eq];intro eq
   have:=congrArg (symKey π) eq
   rw [hsymKey_inv g2 hg2_all,hfp] at this
   exact hg2_mem.2 this
  have hsg2_mem:symKey π g2∈(G0.image (symKey π)).erase gs1 :=
   Finset.mem_erase.2 ⟨hsg2_ne,mem_image_of_mem _ hg2_mem.1⟩
  have hGs2:((G0.image (symKey π)).erase gs1).Nonempty:=⟨symKey π g2,hsg2_mem⟩
  rw [dite_eq_left hGs2] at hsc_sym
  have hle_gs2:=min'_le _ _ hsg2_mem
  omega
 simp only [mFullSym,d9,and_eq_true,or_eq_true,List.all_eq_true,List.any_eq_true] at hM
 have hM_ph2:∀ k1∈allKeys,(∃ hG:G0.Nonempty,k1=G0.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true:=by
  rintro k1 hk1 ⟨hG,rfl⟩
  have hle:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,_⟩,h2⟩,_⟩,_⟩) | ⟨⟨p,hpM,h1,h2⟩,_⟩
  · have:=le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,h2⟩
  · exact ⟨p,hpM,h1,h2⟩
 have hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true:=by
  rintro k1 hk1 k2 hk2 hlt12 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,_⟩,h4⟩) | ⟨_,h2⟩
  · have:=le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [eq_of_beq_eq_true h2];exact za5 _ hk2,h4⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨⟨p,hpM,⟨h1,h2'⟩,h4⟩,_⟩
    · have:=le_of_ble_eq_true hble;omega
    · have hfp:=eq_of_beq_eq_true hfpb
      have hlt2:=le_of_ble_eq_true hblt2
      have hle2:=hmin2_sym hG hG2 hfp hk2
      omega
    · obtain ⟨p,hpM,h1,h2',_,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',h4⟩
    · exact ⟨p,hpM,h1,h2',h4⟩
 have hM_k3:∀ k1∈allKeys,∀ k2∈allKeys,∀ k3∈allKeys,k1 < k2->k2 < k3 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\((Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true)\/hb p.h3 k3=true):=by
  rintro k1 hk1 k2 hk2 k3 hk3 hlt12 hlt23 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩) | ⟨_,h2⟩
  · have:=le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [eq_of_beq_eq_true h2];exact za5 _ hk2,inl ⟨h3,h4⟩⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨_,h3⟩
    · have:=le_of_ble_eq_true hble;omega
    · have hfp:=eq_of_beq_eq_true hfpb
      have hlt2:=le_of_ble_eq_true hblt2
      have hle2:=hmin2_sym hG hG2 hfp hk2
      omega
    · obtain ⟨p,hpM,h1,h2',h3,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',inl ⟨h3,h4⟩⟩
    · rcases h3 _ hk3 with hble3 | hu3
      · have:=le_of_ble_eq_true hble3;omega
      · obtain ⟨p,hpM,h1,h2',h3'⟩:=X0 hu3
        exact ⟨p,hpM,h1,h2',inr h3'⟩
 have hl0:Live Z0 mz tm k0 S0:=hlG0.toZ0
 have hS0_min:∀ r < k0,¬ Sol Z0 mz tm r (C mz S0):=fun r hr hs' =>
  hk0_min r hr (hs'.mono le_rfl (z6 hS0_WZ))
 have hT_mz:tm&&&mz=tm:=by change (T&&&mz)&&&mz=T&&&mz;rw [Nat.and_assoc,Nat.and_self]
 have hprop:=Min.proper hT_mz hT0 hT1 hS0_sub_mz ⟨hl0,hS0_min⟩
 have hS0_card2:2 ≤ S0.card:=by
  by_contra hc
  have hpos:0 < S0.card:=by cases hl0 <;> simp
  have hcard1:S0.card=1:=by omega
  obtain ⟨x,hx_eq⟩:=Finset.card_eq_one.1 hcard1
  have hsol0:Sol Z0 mz tm 0 (C mz (WZ mz)):=by
   cases hl0 with
   | stop=>exact .done (k8 _ _ (hS0_WZ (by simp)))
   | @bi k2 d a b U hab _ _ =>
    have ha:a∈({x}:Finset ℕ):=by rw [← hx_eq];simp
    have hb:b∈({x}:Finset ℕ):=by rw [← hx_eq];simp
    simp at ha hb;exact absurd (ha.trans hb.symm) hab
  have hk0_zero:k0=0:=by by_contra hne;exact hk0_min 0 (by omega) hsol0
  subst hk0_zero
  cases hl0 with
  | stop=>obtain ⟨w,hw,he⟩:=hS0_WZ (by simp:tm∈({tm}:Finset ℕ));exact hraw w hw he
 set mode:=false
 set dom:=bif mode then tm else fm
 set P:=Q.map Prod.fst
 set g:=pL (Q.map fun _=>8)
 set v:=Q5 mode dom P mz rawP
 have hXctx:Ctx mode dom mz tm fm g P:=by
  refine ⟨rfl,hmz,rfl,rfl,rfl,hT0,hT1,?_,?_⟩
  · intro j hj;rw [length_map] at hj
    have hget:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
    rw [hget];have hmem:Q[j]∈Q:=getElem_mem hj
    have hsub:=(hQsub _ hmem).1;have himp:=hQimp _ hmem
    have hTeq:tm&&&(Q[j]).1=T&&&(Q[j]).1:=by change (T&&&mz)&&&(Q[j]).1=_;rw [Nat.and_assoc,Nat.and_comm mz,hsub]
    rw [hTeq];exact ⟨hsub,himp.1,himp.2.1⟩
  · change pL (Q.map fun _=>8)=_
    rw [W1,length_map,length_map]
    refine p7 fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 obtain ⟨hv_srt,hv_mem,hv_cov⟩:=X7 mode dom P mz rawP
 have hv_nd:(v.map W.tt).Nodup:=by
  change (v.map W.tt).Pairwise (·≠·);rw [List.pairwise_map];exact hv_srt.imp fun h=>ne_of_gt h
 let r:=v.filter (fun w=>decide (w.tt∈S0))
 have hr_sub:r.Sublist v:=List.filter_sublist
 have hr_rep:Rep r S0:=by
  refine ⟨hv_nd.sublist (hr_sub.map _),Finset.ext fun x=>?_⟩
  simp only [r,mem_toFinset,mem_map,mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS
  · intro hx;obtain ⟨w0,hw0,rfl⟩:=hS0_WZ hx
    have h0:w0&&&mz≠0:=fun e=>hprop.1 (e▸hx)
    have h1:w0&&&mz≠mz:=fun e=>hprop.2 (e▸hx)
    obtain ⟨w,hwv,htt⟩:=hv_cov w0 hw0 h0 h1
    exact ⟨w,⟨hwv,htt.symm▸hx⟩,htt⟩
 let b:ℕ->ℕ:=fun j=>K - (Q.getD j (0,0)).2
 have hb31:∀ j < P.length,b j ≤ 7:=fun j hj=>by
  rw [length_map] at hj
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  simp only [b,hgetQ];exact (hQsub _ (getElem_mem hj)).2
 have hcl:Cl P tm K b S0:=by
  intro j hj q hq hsol'
  rw [length_map] at hj
  have hgetP:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  rw [hgetP] at hsol';simp only [b,hgetQ] at hq
  have hmem:Q[j]∈Q:=getElem_mem hj
  have hsub:=(hQsub _ hmem).1;have himp:=hQimp _ hmem
  have hTeq:tm&&&(Q[j]).1=T&&&(Q[j]).1:=by change (T&&&mz)&&&(Q[j]).1=_;rw [Nat.and_assoc,Nat.and_comm mz,hsub]
  have hIm_sub:Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1:=by
   rintro y ⟨x,hx,rfl⟩;obtain ⟨w,hw,rfl⟩:=hS0_WZ hx
   exact ⟨w,hw,by dsimp only;rw [Nat.and_assoc,Nat.and_comm mz,hsub]⟩
  rw [hTeq] at hsol';exact himp.2.2 q (by omega) (hsol'.mono le_rfl (z6 hIm_sub))
 have hv_wok:∀ w∈v,WOk P w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=hv_mem w hw;exact zb1 mode dom P mz (x&&&mz)
 have hr_cnt:∀ j < P.length,cnt r j ≤ b j :=
  K0 hXctx hr_rep (fun w hw=>hv_wok w (hr_sub.subset hw)) hcl ⟨hl0,hS0_min⟩ hk0_le
 have hr_len:r.length=S0.card:=hr_rep.card.symm
 have hr_st:p4 mode dom mz P tm K (pk P.length (fun j=>8 + b j - cnt r j)) r S0:=by
  refine ⟨hr_rep,fun w hw=>?_,fun w hw=>?_,fun w hw=>hv_wok w (hr_sub.subset hw),b,hb31,hcl,rfl⟩
  · obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);change (x&&&mz)&&&mz=x&&&mz;rw [Nat.and_assoc,Nat.and_self]
  · obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);rfl
 have hr_cod:∀ w∈r,w.r=g9 mz w.tt:=fun w hw=>by obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);rfl
 have hallR:∀ x∈S0,g9 mz x≠0:=fun x hx=>(x8 mz x).2 (hS0_WZ hx)
 have hmW:∀ r' < k0,¬ Sol Z0 mz tm r' (C mz ({x | g9 mz x≠0} ∪ (S0:Set ℕ))):=by
  intro r' hr' hs';refine hk0_min r' hr' (hs'.mono le_rfl (z6 ?_))
  rintro x (hx | hx);exact (x8 mz x).1 hx;exact hS0_WZ hx
 have hB_eq:pL (Q.map fun e=>8 + (K - e.2))=pk P.length (fun j=>8 + b j - cnt [] j):=by
  rw [W1,length_map,length_map];refine p7 fun j hj=>?_
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
  simp only [b,cnt,map_nil,List.sum_nil,Nat.sub_zero]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
 have hS0_sub_V:S0 ⊆ (v.map W.tt).toFinset:=fun x hx=>by
  obtain ⟨w,hwr,rfl⟩:=hr_rep.mem.1 hx
  exact List.mem_toFinset.2 (mem_map_of_mem (hr_sub.subset hwr))
 have hv_covTF:∀ t f,TF tm fm t f->∃ w∈(v.map W.tt).toFinset,l9 w t f:=fun t f htf=>by
  obtain ⟨u,huS,hsep⟩:=hl0.cov htf.1 (b7 hXctx.htm (hXctx.hfm▸htf.2))
  exact ⟨u,hS0_sub_V huS,hsep⟩
 have hv_aux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw=>by
  obtain ⟨x,_,rfl⟩:=hv_mem w hw;rfl
 have hv_repV:Rep v (v.map W.tt).toFinset:=⟨hv_nd,rfl⟩
 have htop:∀ p∈M,Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) (pk P.length (fun j=>8 + b j - cnt r j)) r=false:=by
  intro p hp;have hc:=hchk p hp;unfold chk at hc
  have hb0:Nat.beq tm 0=false:=I6 hT0
  have hb1:Nat.beq tm mz=false:=I6 hT1
  have hhit:u7 rawP mz tm=false:=by
   cases h':u7 rawP mz tm
   · rfl
   · exfalso;obtain ⟨w,hw,he⟩:=N1 h';exact hraw w hw he
  change selectBool
   (selectBool
    (selectBool
     (za0 v fun v=>za2 (bif mode then a6 fm else a6 tm) fun bits =>
      st dom fun dom=>st tm fun tm=>st fm fun fm=>st g fun g=>st (pL (Q.map fun e=>8 + (K - e.2))) fun B =>
       i7 mode dom bits v fun xs =>
        g6 g K xs 0 B (fun z acc=>Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 bits z acc))
     true (u7 rawP mz tm))
    true (Nat.beq tm mz))
   true (Nat.beq tm 0)=false at hc
  rw [bR,bR,bR,hb0,hb1,hhit,Bool.cond_false,Bool.cond_false,Bool.cond_false,
   Z9,za1,d9,d9,d9,d9,d9,hB_eq] at hc
  obtain ⟨xsV,hxsV,hmapV,hxokV⟩:=j0 hXctx.hmz hXctx.htm hXctx.hfm mode hXctx.hmode hv_repV hv_aux hv_covTF _
  rw [hxsV] at hc
  have hxsV_nd:(xsV.map (fun e=>e.w.tt)).Nodup:=by
   have:xsV.map (fun e=>e.w.tt)=v.map W.tt:=by rw [← hmapV,map_map];rfl
   rw [this];exact hv_nd
  have hessV:∀ e∈xsV,e.x≠0->e.w∈r:=fun e he hex=>by
   have hex_bit:∃ t,e.x.testBit t=true:=by
    by_contra hall;push Not at hall
    exact hex (eq_of_testBit_eq fun t=>by rw [zero_testBit];cases h:e.x.testBit t;rfl;exact absurd h (hall t))
   obtain ⟨t,ht⟩:=hex_bit
   obtain ⟨i,htf,huq⟩:=((hxokV e he).1 t).1 ht
   obtain ⟨u,huS,hsep⟩:=hl0.cov htf.1 (b7 hXctx.htm (hXctx.hfm▸htf.2))
   have hue:u=e.w.tt:=by by_contra hne;exact huq.2 u (hS0_sub_V huS) hne hsep
   obtain ⟨w,hwr,hwt⟩:=hr_rep.mem.1 (hue▸huS)
   have hev:e.w∈v:=hmapV▸mem_map_of_mem he
   have hwv:w∈v:=hr_sub.subset hwr
   have hwe:w=e.w:=k9 hv_nd w hwv e.w hev hwt
   exact hwe▸hwr
  have hsz:=Min.size ⟨hl0,hS0_min⟩
  have hres:=E4 hXctx.hg xsV 0 b [] _ (fun e he=>hv_wok e.w (hmapV▸mem_map_of_mem he)) hb31 hc r
   (hmapV.symm▸hr_sub) hessV hxsV_nd (by omega) (by omega) (fun j hj=>by simpa [cnt] using hr_cnt j hj)
  simpa [cnt] using hres
 exact I8 hXctx (E7 mz) (by decide) (V8 mz) hM_ne hM_ph2 hM_k2_ph3 hM_k3 htop hr_st hr_cod hallR hk0_le hlG0 hmW
lemma Z4:∀ w∈rawP,w < 2 ^ a8:=bank.small
lemma v7 {x:ℕ} (hx:x < 2 ^ a8):a9 id x=x:=by
 apply eq_of_testBit_eq;intro k
 rw [e3 (σ:=id) (fun _ h=>h) (fun _ _=>rfl)]
 by_cases hk:k < a8
 · rw [ite_eq_left hk];rfl
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
theorem imp_of_chk {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp e.1 e.2) (hM:mFull M=true) (hchk:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp mz (K + 1):=by
 have hMne:M≠[]:=by rintro rfl;exact absurd hM (by decide)
 exact imp_of_chk_sym (σ:=id) (π:=id) (fun i=>i.isLt) (fun _=>rfl) hmz hK31
  (v7 hmz) (v7 (lt_of_le_of_lt and_le_right hmz))
  (fun w hw=>by rw [v7 (Z4 w hw)];exact hw)
  rfl (fun _=>rfl) (fun i=>Nat.le_of_lt_succ i.isLt)
  (fun w _=>by rw [v7 (lt_of_le_of_lt and_le_right hmz)];rfl)
  hQsub hQimp hMne hM hchk
end Soundness

def n3:List Shard:=[⟨FF,FF,1,FF,1⟩]
theorem m1:mFull n3=true:=by decide +kernel
theorem imp0 {Q:List (ℕ×ℕ)} {mz K:ℕ} (h1:mz < 2 ^ a8) (h2:K ≤ 31)
 (h3:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (h4:∀ e∈Q,Imp e.1 e.2)
 (h5:chk Q mz K FF FF 1 FF 1=false):Imp mz (K + 1):=
 imp_of_chk h1 h2 h3 h4 m1 (by intro e he;simp only [n3,mem_cons,List.not_mem_nil,or_false] at he;subst he;exact h5)
theorem impE {mz K:ℕ} (h1:mz < 2 ^ a8) (h2:K ≤ 31) (h5:chk [] mz K FF FF 1 FF 1=false):Imp mz (K + 1):=
 imp0 (Q:=[]) h1 h2 (by intro e he;cases he) (by intro e he;cases he) h5
end BankParam

instance (priority := low) : Bank := regularBank
section Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def X5 (k:ℕ) (z:ℕ):Bool:=z.testBit k
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
lemma K9 (w:List ℕ) (i k:ℕ):(w.map (X5 k)).getD i false=X5 k (w.getD i 0):=by
 by_cases h:i < w.length
 · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
 · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt h),X5]
def Q1 (g:Gate):Prop:=(g.op=.and\/g.op=.or)/\g.inputs.length ≤ 2
def A4 (w:List ℕ) (g:Gate):ℕ:=match g.op with
 | .and=>(g.inputs.map fun i=>w.getD i 0).foldr (·&&&·) FULL
 | .or =>(g.inputs.map fun i=>w.getD i 0).foldr (·|||·) 0
 | _   =>0
lemma J8 (k:ℕ) (hk:k < a8):FULL.testBit k=true:=by
 have h:∀ j:Fin a8,FULL.testBit j.val=true:=by decide
 exact h ⟨k,hk⟩
lemma B7 (k:ℕ) (hk:a8 ≤ k):FULL.testBit k=false:=by
 have hlt:FULL < 2 ^ a8:=by decide
 exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))
lemma P4 (w:List ℕ) (g:Gate) (hg:Q1 g) (hw:∀ u∈w,u&&&FULL=u):A4 w g&&&FULL=A4 w g:=by
 have hget:∀ i,w.getD i 0&&&FULL=w.getD i 0:=fun i=>by
  by_cases h:i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])
  · rw [getD_eq_default _ _ (Nat.le_of_not_gt h)];simp
 obtain ⟨op,args⟩:=g;obtain ⟨hop,cap⟩:=hg
 change op=.and\/op=.or at hop;change args.length ≤ 2 at cap
 rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;> simp only [A4,map_nil,map_cons,List.foldr_nil,foldr_cons,Nat.or_zero,Nat.zero_and,Nat.and_self]
 · rw [hget i,hget i]
 · exact hget i
 · apply eq_of_testBit_eq;intro k
   have hi:=congrArg (fun n=>n.testBit k) (hget i)
   have hj:=congrArg (fun n=>n.testBit k) (hget j)
   simp only [testBit_and] at hi hj ⊢;cases FULL.testBit k <;> simp_all
 · exact (r7 true (w.getD i 0) (w.getD j 0) FULL).trans (by rw [hget i,hget j];rfl)
lemma N2 (w:List ℕ) (g:Gate) (hg:Q1 g) (k:ℕ) (hk:k < a8):step (w.map (X5 k)) g=(w++[A4 w g]).map (X5 k):=by
 obtain ⟨op,args⟩:=g;obtain ⟨hop,cap⟩:=hg
 change op=.and\/op=.or at hop;change args.length ≤ 2 at cap
 rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;>
  simp only [step,map_cons,map_nil,K9,List.map_append] <;>
  simp only [A4,GateOp.eval,foldr_cons,List.foldr_nil,List.all_cons,List.all_nil,
   List.any_cons,List.any_nil,map_cons,map_nil,id_eq,Bool.and_true,
   Bool.or_false,X5,testBit_and,testBit_or,zero_testBit,J8 k hk]
lemma za3 (gs:List Gate) (out:ℕ) (hg:∀ g∈gs,Q1 g) (hTsub:T&&&FULL=T) (w:List ℕ) (S:Set ℕ) (h0:0∈S) (hF:FULL∈S) (hw:∀ u∈w,u∈S/\u&&&FULL=u) (he:∀ k < a8,(gs.foldl step (w.map (X5 k))).getD out false=T.testBit k):Sol Z0 FULL T gs.length S:=by
 induction gs generalizing w S with
 | nil =>
  have hv:w.getD out 0=T:=by
   have hout_sub:w.getD out 0&&&FULL=w.getD out 0:=by
    by_cases h:out < w.length
    · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).2
    · rw [getD_eq_default _ _ (Nat.le_of_not_gt h)];simp
   apply eq_of_testBit_eq;intro k
   by_cases hk:k < a8
   · simpa only [List.foldl_nil,K9,X5] using he k hk
   · have h1:(w.getD out 0).testBit k=false:=by
      rw [← hout_sub,testBit_and,B7 k (by omega),Bool.and_false]
     have h2:T.testBit k=false:=by
      rw [← hTsub,testBit_and,B7 k (by omega),Bool.and_false]
     rw [h1,h2]
  refine .done ?_
  rw [← hv]
  by_cases h:out < w.length
  · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).1
  · rw [getD_eq_default _ _ (Nat.le_of_not_gt h)];exact h0
 | cons g gs ih =>
  let z:=A4 w g
  have hgl:=hg g (by simp)
  have hget:∀ i,w.getD i 0∈S/\w.getD i 0&&&FULL=w.getD i 0:=fun i=>by
   by_cases h:i < w.length
   · exact hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])
   · rw [getD_eq_default _ _ (Nat.le_of_not_gt h)];exact ⟨h0,by simp⟩
  have hz_sub:z&&&FULL=z:=P4 w g hgl (fun u hu=>(hw u hu).2)
  have hnext:∀ k < a8,(gs.foldl step ((w++[z]).map (X5 k))).getD out false=T.testBit k:=fun k hk=>by
   simpa only [List.foldl_cons,N2 w g hgl k hk] using he k hk
  have cont:∀ {S':Set ℕ},S ⊆ S'->z∈S'->Sol Z0 FULL T gs.length S':=fun {S'} hsub hz' =>
   ih (fun t ht=>hg t (by simp [ht])) (w++[z]) S' (hsub h0) (hsub hF) (fun u hu=>by
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨hsub (hw u hu).1,(hw u hu).2⟩
    · rw [List.mem_singleton.1 hu];exact ⟨hz',hz_sub⟩) hnext
  obtain ⟨opg,args⟩:=g;obtain ⟨hop,cap⟩:=hgl
  change opg=.and\/opg=.or at hop;change args.length ≤ 2 at cap
  rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
  · rcases hop with rfl | rfl
    · exact (cont subset_rfl hF).mono (le_succ _) subset_rfl
    · exact (cont subset_rfl h0).mono (le_succ _) subset_rfl
  · rcases hop with rfl | rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0&&&FULL=w.getD i 0;exact (hget i).2
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (le_succ _) subset_rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0|||0=w.getD i 0;simp
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (le_succ _) subset_rfl
  · rcases hop with rfl | rfl
    · have hz_eq:z=op false (w.getD i 0) (w.getD j 0):=by
       change w.getD i 0&&&(w.getD j 0&&&FULL)=w.getD i 0&&&w.getD j 0;rw [(hget j).2]
      exact .bi (d:=false) (hget i).1 (hget j).1 (E5 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq];simp))
    · have hz_eq:z=op true (w.getD i 0) (w.getD j 0):=by
       simp [z,A4,op]
      exact .bi (d:=true) (hget i).1 (hget j).1 (E5 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq];simp))
lemma H8:∀ (u:Fin NR) (v:Fin NC),
 rawP.map (X5 (NC * u.val + v.val))=PEqualNP.Represents.oneEach u v:=by decide
lemma L0:∀ w∈rawP,w&&&FULL=w:=by decide
lemma za7:T&&&FULL=T:=by decide
theorem no_rep (s:ℕ) (hi:Imp FULL (s + 1)):¬ (∃ C:Circuit,Monotone2 C/\C.size ≤ s/\PEqualNP.Represents.Represents (fun (u:Fin NR) (v:Fin NC)=>T.testBit (NC * u.val + v.val)) C):=by
 rintro ⟨Cir,hmono,hsize,hrep⟩
 have hg:∀ g∈Cir.gates,Q1 g:=fun g hgm=>by
  obtain ⟨hop,hlen⟩:=hmono g hgm;exact ⟨by simpa using hop,hlen⟩
 have he:∀ k < a8,(Cir.gates.foldl step (rawP.map (X5 k))).getD Cir.output false=T.testBit k:=by
  intro k hk
  have hu:k / NC < NR:=by unfold NR NC a8 at *;omega
  have hv:k % NC < NC:=mod_lt k (by decide)
  have hidx:NC * (k / NC) + k % NC=k:=by unfold NC at *;omega
  have h:=hrep ⟨k / NC,hu⟩ ⟨k % NC,hv⟩
  rw [← H8 ⟨k / NC,hu⟩ ⟨k % NC,hv⟩] at h
  dsimp only at h
  rw [hidx] at h
  exact h
 have hw:∀ u∈rawP,u∈C FULL (WZ FULL)/\u&&&FULL=u:=fun u hu =>
  ⟨inl ⟨u,hu,L0 u hu⟩,L0 u hu⟩
 have hsol:=za3 Cir.gates Cir.output hg za7 rawP (C FULL (WZ FULL)) (inr (inl rfl)) (inr (inr rfl)) hw he
 have himp:=hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize;omega)
 rw [za7] at himp
 exact himp hsol
end Bridge
end PEqualNP.Outside.V_meta_124337__k17_aux

namespace PEqualNP.Outside.V_meta_124337__k17_aux
private theorem cutMap {m t q n : Nat} {S : Set Nat} (h : Sol Z0 m t q S) :
    Sol Z0 n (t &&& n) q ((fun x => x &&& n) '' S) := by
  induction h with
  | done h => exact .done ⟨_,h,rfl⟩
  | @bi q S d a b ha hb _ _ ih =>
    apply Sol.bi (d:=d) (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) (E5 _ _ _)
    simpa [Set.image_insert_eq,r7] using ih

private theorem prependWire {n t p : Nat} {U : Set Nat} (hw : Sol Z0 n t p U) :
    ∀ {k g}, Sol Z0 n g k (insert t U) → Sol Z0 n g (p+k) U := by
  induction hw with
  | done ht => intro k g h; exact h.mono (by omega) (Set.insert_subset ht (fun _ h=>h))
  | @bi p U d a b ha hb hal _ ih =>
    intro k g h
    have h' := h.mono le_rfl (Set.insert_subset_insert (Set.subset_insert (op d a b) U))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Sol.bi ha hb hal (ih h')

def canPay (cost : Nat → Nat) (n : Nat) : List W → Nat → Bool
 | [], _ => true
 | w::ws, cap => let q:=cost (w.tt&&&n); q ≤ cap && canPay cost n ws (cap-q)

private theorem payWires {n cap k lo tg : Nat} {U : Set Nat} {cost : Nat → Nat} {v : List W}
 (hw : ∀ x, cost x < lo → Sol Z0 n x (cost x) U) (hc : cap < lo)
 (hp : canPay cost n v cap = true)
 (hs : Sol Z0 n tg k (U ∪ {x | ∃ w∈v, w.tt&&&n=x})) : Sol Z0 n tg (cap+k) U := by
 induction v generalizing U cap with
 | nil => exact hs.mono (by omega) (by simpa)
 | cons w ws ih =>
  simp only [canPay,Bool.and_eq_true,decide_eq_true_eq] at hp
  let y:=w.tt&&&n
  have hy:=hw y (by dsimp [y];omega)
  have ht : Sol Z0 n tg k (insert y U ∪ {x | ∃ z∈ws,z.tt&&&n=x}) := by
   apply hs.mono le_rfl
   rintro x (hu | ⟨z,hz,rfl⟩)
   · exact inl (inr hu)
   · rcases List.mem_cons.mp hz with rfl | hz
     · exact inl (inl rfl)
     · exact inr ⟨z,hz,rfl⟩
  have h' := ih (U:=insert y U) (fun x hx => (hw x hx).mono le_rfl (Set.subset_insert ..)) (by omega) hp.2 ht
  exact (prependWire hy h').mono (by dsimp [y];omega) (fun _ h=>h)

def oneMaskCut [Bank] {scope n lo : Nat} (sub : n&&&scope=n) (bound : Imp n lo)
 (cost : Nat → Nat) (ok : ∀ x,cost x < lo → Sol Z0 n x (cost x) (C n (WZ n))) : LiveCut where
 blocked tm fm k v := tm==T&&&scope && fm==(scope^^^(T&&&scope)) && k<lo && canPay cost n v (lo-k-1)
 sound := by
  intro m tm fm k v he h hs
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨rfl,hf⟩,hk⟩,hp⟩
  have hm:=congrArg (fun x=>x^^^(T&&&scope)) (he.symm.trans hf)
  simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at hm
  subst m
  have h' := cutMap (n:=n) hs
  rw [Nat.and_assoc,Nat.and_comm scope n,sub] at h'
  apply bound.2.2 (lo-k-1+k) (by omega)
  apply payWires ok (by omega) hp
  apply h'.mono le_rfl
  rintro x ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact inr ⟨w,hw,rfl⟩
private def wires [Bank] (n : Nat) := 0::n::rawP.map (fun x=>x&&&n)
private def pairs (L : List Nat) := L.flatMap fun a=> L.flatMap fun b=>[a&&&b,a|||b]
inductive CostTree where
 | nil
 | bin : Nat → Nat → CostTree → CostTree → CostTree
def CostTree.find : CostTree → Nat → Nat
 | .nil, _ => 32
 | .bin w c l r, x => if x<w then l.find x else if x=w then c else r.find x
private def CostTree.valid (L A : List Nat) : CostTree → Bool
 | .nil => true
 | .bin w c l r => ((c==0 && L.contains w) || (c==1 && A.contains w)) && l.valid L A && r.valid L A
private theorem CostTree.cert [Bank] (n : Nat) {t : CostTree}
 (ht : t.valid (wires n) (pairs (wires n))=true) :
 ∀ x,t.find x < 32 → Sol Z0 n x (t.find x) (C n (WZ n)) := by
 have raw : ∀ a∈wires n,a∈C n (WZ n) := by
  intro a h
  simp only [wires,List.mem_cons,List.mem_map] at h
  rcases h with rfl | rfl | ⟨u,hu,rfl⟩
  · exact inr (inl rfl)
  · exact inr (inr rfl)
  · exact inl ⟨_,hu,rfl⟩
 induction t with
 | nil => intro x hx; simp [CostTree.find] at hx
 | bin w c l r il ir =>
  simp only [CostTree.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ht
  intro x; simp only [CostTree.find]; split
  · exact il ht.1.2 x
  · split
    · intro _; subst x
      rcases ht.1.1 with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact .done (raw _ h)
      · simp only [pairs,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
        obtain ⟨a,ha,b,hb,h⟩:=h
        rcases h with rfl | rfl
        · exact .bi (d:=false) (raw _ ha) (raw _ hb) (E5 ..) (.done (inl rfl))
        · exact .bi (d:=true) (raw _ ha) (raw _ hb) (E5 ..) (.done (inl rfl))
    · exact ir ht.2 x

variable [LiveCut]
deriving instance DecidableEq for W
structure ReplayFrame where
 mode : Bool
 dom : Nat
 tm : Nat
 fm : Nat
 g : Nat
 K : Nat
 bits : List Nat
 fuel : Nat
 k : Nat
 lb : Nat
 z : Nat
 v : List W
 deriving DecidableEq
noncomputable def kFrameValue (h3 : Nat) (t : ReplayFrame) : Bool :=
 K6 t.mode t.dom t.tm t.fm t.g t.K h3 1 t.bits t.k t.lb t.z t.v
noncomputable def patchKFrames (h3 : Nat) (frames : List ReplayFrame) (t : ReplayFrame) : Bool :=
 if t∈frames then false else kFrameValue h3 t
theorem patchKFrames_eq {h3 : Nat} {frames : List ReplayFrame} (h : ∀ t∈frames, kFrameValue h3 t = false) :
 patchKFrames h3 frames = kFrameValue h3 := by
 funext t
 by_cases ht : t∈frames
 · simpa [patchKFrames,ht] using (h t ht).symm
 · simp [patchKFrames,ht]
noncomputable section
variable [bank : Bank]
def kReplayK7 (F : ReplayFrame → Bool) (mode:Bool) (dom tm fm g K H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (k lb z:ℕ) (v:List W):Bool :=
 withFrontier mode dom bits k v (fun k1 e n v1 v2 xs =>
   @Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false
        (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
        (Nat.beq ph2 1))
       true
       (o6 mode dom tm fm bits lb H2
        (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
         (fun lb z v => F ⟨mode,dom,tm,fm,g,K,bits,K,k1,lb,z,v⟩)
         (A0 mode dom tm fm g K bits K k1)
         (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
        g e n v1 v2 z v xs))
def kReplayY4 (F : ReplayFrame → Bool) (mode:Bool) (dom tm fm g K H1 H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (z:ℕ) (v:List W):Bool :=
 withFrontier mode dom bits K v (fun k1 e n v1 v2 xs =>
   o6 mode dom tm fm bits 0 H1 (kReplayK7 F mode dom tm fm g K H2 ph2 H3 ph3 bits k1) g e n v1 v2 z v xs)
def kReplaychk (F : ReplayFrame → Bool) (Q:List (ℕ×ℕ)) (mz K H1 H2 ph2 H3 ph3:ℕ):Bool :=
 let tm:=Nat.land T mz
 let fm:=Nat.xor mz tm
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (let tBits:=a6 tm
     let fBits:=a6 fm
     let mode:=false
     let dom:=bif mode then tm else fm
     let bits:=bif mode then fBits else tBits
     let P:=Q.map Prod.fst
     let g:=pL (Q.map fun _=>8)
     let B:=pL (Q.map fun e=>8 + (K - e.2))
     let v:=Q5 mode dom P mz rawP
     za0 v fun v=>za2 bits fun bits=>st dom fun dom=>st tm fun tm=>st fm fun fm=>st g fun g=>st B fun B =>
      i7 mode dom bits v fun xs =>
       g6 g K xs 0 B (fun z acc=>kReplayY4 F mode dom tm fm g K H1 H2 ph2 H3 ph3 bits z acc))
    true (u7 rawP mz tm))
   true (Nat.beq tm mz))
  true (Nat.beq tm 0)

theorem kReplaychk_eq (Q : List (ℕ×ℕ)) (mz K H1 H2 ph2 H3 : ℕ) :
 kReplaychk (kFrameValue H3) Q mz K H1 H2 ph2 H3 1 = chk Q mz K H1 H2 ph2 H3 1 := by rfl
theorem kReplaychk_false {frames : List ReplayFrame} {Q : List (ℕ×ℕ)} {mz K H1 H2 ph2 H3 : ℕ}
 (h : ∀ t∈frames, kFrameValue H3 t = false)
 (ev : kReplaychk (patchKFrames H3 frames) Q mz K H1 H2 ph2 H3 1 = false) :
 chk Q mz K H1 H2 ph2 H3 1 = false := by
 rwa [patchKFrames_eq h,kReplaychk_eq] at ev
end
end PEqualNP.Outside.V_meta_124337__k17_aux

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
def gateMask10 : Nat := 0x100000e00000000000000000000
def gateMask18 : Nat := 0x1c000000fc0000000000000000000000000000000000000000000
def gateMask41 : Nat := 0x300000003c0000003f0000003fc000003fc00000000000000000000000000
def gateMask43 : Nat := 0x3000000fe00000000000000000000000000000000000
def gateMask44 : Nat := 0x3000000ffc00000fc000000000000000000000000000
def gateMask46 : Nat := 0x3000003ffc00003fff000000000
def gateMask54 : Nat := 0x3f00000fffc0000ffff000000000
def gateMask111 : Nat := 0xc0000000f0000000e0000000000000000000000000000000000000000000000000000
def gateMask112 : Nat := 0xc0000000f0000000fc000000fc0000000000000000000000000000000000000000000
def gateMask114 : Nat := 0xc0000000f0000000fc000000ff000000ffc00000fc000000000000000000000000000
def gateMask115 : Nat := 0xc0000000f0000000fc000000ff000000ffc00000fff00000fffc0000ffff000000000
def gateMask117 : Nat := 0xc0000ffff000000000
def gateMask119 : Nat := 0xffffffffffffffffffffffffff3fffffff0fffffff03ffffff00ffffff003fffff000fffff0003ffff0000fffffffff
def gateMask120 : Nat := 0xffffffffffffffffffffffffffffffffffcfffffffc3ffffffc0ffffffc03fffffc00fffffc003ffffc000fffffffff
open PEqualNP.Outside.V_meta_124337__k17_aux

def phaseMask1 : Nat := gateMask120
def phaseMask2 : Nat := gateMask119
def phaseMask3 : Nat := gateMask114
def phaseMask7 : Nat := gateMask43
def phaseMask8 : Nat := 0x80000000000000000000000000000
def phaseMask9 : Nat := 0x2000000000000000000000000000
def phaseMask10 : Nat := gateMask54
def phaseMask11 : Nat := gateMask10
def phaseMask12 : Nat := 0x20000000000000000000
def phaseMask13 : Nat := 0x2000000000000000000

def embedRow (x : BitVec 25) (start : Nat) : BitVec 6 :=
  x.extractLsb' (start+4) 1 ++ (0 : BitVec 1) ++ x.extractLsb' start 4
def scatter (x : BitVec 25) : BitVec 36 :=
  embedRow x 20 ++ (0 : BitVec 6) ++ embedRow x 15 ++ embedRow x 10 ++ embedRow x 5 ++ embedRow x 0
def embed (x : Nat) : Nat := (scatter (BitVec.ofNat 25 x)).toNat
def scope : Nat := 0xbc0befbef
private def Hom25 {n : Nat} (f : BitVec 25 → BitVec n) : Prop :=
  (∀ x y, f (x &&& y) = f x &&& f y) ∧ (∀ x y, f (x ||| y) = f x ||| f y)
private theorem homAppend {m n} {f : BitVec 25 → BitVec m} {g : BitVec 25 → BitVec n}
    (hf : Hom25 f) (hg : Hom25 g) : Hom25 (fun x => f x ++ g x) := by
  constructor
  · intro x y
    change f (x &&& y) ++ g (x &&& y) = (f x ++ g x) &&& (f y ++ g y)
    rw [hf.1,hg.1]
    exact (BitVec.and_append (x₁:=f x) (y₁:=g x) (x₂:=f y) (y₂:=g y)).symm
  · intro x y
    change f (x ||| y) ++ g (x ||| y) = (f x ++ g x) ||| (f y ++ g y)
    rw [hf.2,hg.2]
    exact (BitVec.or_append (x₁:=f x) (y₁:=g x) (x₂:=f y) (y₂:=g y)).symm
private theorem homZero (n : Nat) : Hom25 (fun _ => (0 : BitVec n)) :=
  ⟨fun _ _ => BitVec.and_zero.symm, fun _ _ => BitVec.or_zero.symm⟩
private theorem homExtract (a n : Nat) : Hom25 (fun x => x.extractLsb' a n) :=
  ⟨fun _ _ => BitVec.extractLsb'_and, fun _ _ => BitVec.extractLsb'_or⟩
private theorem homRow (a : Nat) : Hom25 (fun x => embedRow x a) :=
  homAppend (homAppend (homExtract (a+4) 1) (homZero 1)) (homExtract a 4)
private theorem homScatter : Hom25 scatter :=
  homAppend (homAppend (homAppend (homAppend (homAppend (homRow 20) (homZero 6))
    (homRow 15)) (homRow 10)) (homRow 5)) (homRow 0)
theorem embedOp (d : Bool) (a b : Nat) : embed (op d a b) = op d (embed a) (embed b) := by
  cases d
  · simp only [op,Bool.cond_false,embed,BitVec.ofNat_and,homScatter.1,BitVec.toNat_and]
  · simp only [op,Bool.cond_true,embed,BitVec.ofNat_or,homScatter.2,BitVec.toNat_or]

theorem embedSol {m t q : Nat} {S : Set Nat} (h : Sol Z0 m t q S) :
    Sol Z0 scope (embed t) q (embed '' S) := by
  induction h with
  | done hit => exact .done ⟨_,hit,rfl⟩
  | @bi q S d a b ha hb _ _ ih =>
    refine .bi (d:=d) (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) (E5 _ _ _) ?_
    simpa only [Set.image_insert_eq,embedOp] using ih

theorem exclusion {words : List Nat} {k : Nat} [bank : Bank]
    (fit : bank.words = words.map embed)
    (support : words.all (fun w => embed w &&& scope == embed w) = true)
    (proof : Imp scope (k+1)) :
    ¬ Sol Z0 33554431 9550709 k (C 33554431 {w | w ∈ words}) := by
  intro h
  have mapped := embedSol h
  have target : embed 9550709 = V_meta_124337__k17_aux.T &&& scope := by decide +kernel
  rw [target] at mapped
  apply proof.2.2 k (by omega)
  apply mapped.mono le_rfl
  rintro w ⟨u,hu,rfl⟩
  rcases hu with raw | (rfl | rfl)
  · left
    refine ⟨embed u,?_,?_⟩
    · change embed u ∈ bank.words
      rw [fit]
      exact List.mem_map_of_mem raw
    · exact beq_iff_eq.mp (List.all_eq_true.mp support u raw)
  · exact inr (inl (by decide))
  · exact inr (inr (by decide))
end PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
namespace PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
open PEqualNP.Outside.V_meta_124337__k17_aux
abbrev checkedLeaf [Bank] [LiveCut] (hints : List (Nat × Nat)) (m k : Nat) (s : Shard) : Prop :=
  chk hints m k s.h1 s.h2 s.ph2 s.h3 s.ph3 = false
noncomputable def testShard [Bank] [LiveCut] (h : List (Nat × Nat)) (m k : Nat) (p : Shard) : Bool :=
  !chk h m k p.h1 p.h2 p.ph2 p.h3 p.ph3
abbrev CheckedGroup [Bank] [LiveCut] (h : List (Nat × Nat)) (m k : Nat) :=
  {ps : List Shard // ∀ p ∈ ps, checkedLeaf h m k p}
def tested [Bank] [LiveCut] {h : List (Nat × Nat)} {m k : Nat} (ps : List Shard)
    (ok : ps.all (testShard h m k) = true) : CheckedGroup h m k :=
  ⟨ps, fun p hp => by simpa [testShard, checkedLeaf] using List.all_eq_true.mp ok p hp⟩
def checkedCase [Bank] [LiveCut] {h : List (Nat × Nat)} {m k : Nat} (p : Shard)
    (ok : checkedLeaf h m k p) : CheckedGroup h m k :=
  ⟨[p], by simpa using ok⟩
theorem inGroups [Bank] [LiveCut] {h : List (Nat × Nat)} {m k : Nat} (xs : List (CheckedGroup h m k)) :
    ∀ p ∈ xs.flatMap Subtype.val, checkedLeaf h m k p := by
  intro p hp
  obtain ⟨g, _, h⟩ := List.mem_flatMap.mp hp
  exact g.property p h
def firstKeys (h : Nat) : Shard := ⟨h,FF,1,FF,1⟩
def keyBit (i : Nat) : Nat := 1 <<< i
def keyRange (i n : Nat) : Nat := ((1 <<< n) - 1) <<< i

end PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
namespace PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
open PEqualNP.Outside.V_meta_124337__k17_aux
namespace Q15
def words : List Nat := [31, 992, 1113121, 9412872, 32573506, 4329604, 17318416]
private instance : Bank := ⟨words.map embed,by decide +kernel,by decide +kernel⟩
private theorem h50478382016 : Imp 50478382016 9 := impE (by decide) (by decide) (by decide +kernel)
private theorem h50478379055 : Imp 50478379055 9 := impE (by decide) (by decide) (by decide +kernel)
private theorem h46182349547 : Imp 46182349547 8 := impE (by decide) (by decide) (by decide +kernel)
private theorem h16110121935 : Imp 16110121935 10 := impE (by decide) (by decide) (by decide +kernel)
private def certHints : List (Nat × Nat) := [(50478382016, 9), (50478379055, 9), (46182349547, 8), (16110121935, 10)]
abbrev certTest := @tested inferInstance inferInstance certHints 0xbc0befbef 11
def part0 := certTest [firstKeys 0xc0000000f0000000fc000000ff00000080000000000000000000] (by decide +kernel)
def part1 := certTest [firstKeys 0x1c00000c00000000000] (by decide +kernel)
def part2 := certTest [firstKeys 0x3000000000] (by decide +kernel)
def part3 := certTest [firstKeys 0x300000000000] (by decide +kernel)
def part4 := certTest [firstKeys 0x1c000000000] (by decide +kernel)
def part5 := certTest [firstKeys (keyBit 43)] (by decide +kernel)
def certCases0 := [part0, part1, part2, part3, part4, part5]
def part6 := certTest [firstKeys (keyRange 73 6)] (by decide +kernel)
def part7 := certTest [firstKeys 0x60000000000] (by decide +kernel)
def part8 := certTest [firstKeys 0xfffffffffffffffffffffffffffffffffffffffffff3fffffff0fffffff03ffffff00ffffff003fffff000fffffffff] (by decide +kernel)
def certCases1 := [part6, part7, part8]
private def shardscertGroups := certCases0 ++ certCases1
private def shardscert : List Shard := shardscertGroups.flatMap Subtype.val
private theorem cert : Imp 0xbc0befbef 12 := by
  apply imp_of_chk (M:=shardscert) (Q:=certHints) (by decide) (by decide) (by decide)

  · intro e he
    simp only [certHints,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h50478382016
    · exact h50478379055
    · exact h46182349547
    · exact h16110121935
  · decide +kernel
  · exact inGroups shardscertGroups
theorem excluded : ¬ Sol Z0 33554431 9550709 11 (C 33554431 {w | w ∈ words}) :=
  exclusion rfl (by decide +kernel) cert
end Q15
end PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
namespace PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
open PEqualNP.Outside.V_meta_124337__k17_aux
namespace Q21
def words : List Nat := [2164831, 992, 31744, 5214340, 32505856, 1082401, 8659208, 17318416]
private instance : Bank := ⟨words.map embed,by decide +kernel,by decide +kernel⟩
private theorem sub1 : Imp 0xbc0bef02f 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub2 : Imp 0xbc0bc0bef 9 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub3 : Imp 0xbc002fbef 11 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub4 : Imp 0xbefbef 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub5 : Imp 0xb80baebae 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub8 : Imp 0x9c09e79e7 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub9 : Imp 0x3c03cf3cf 11 := impE (by decide) (by decide) (by decide +kernel)
private def hintscert : List (Nat × Nat) := [(50478379055, 10), (50478189551, 9), (50466061295, 11), (12516335, 10), (49404373934, 10), (41886317031, 10), (16110121935, 11)]
abbrev certTest := @tested inferInstance inferInstance hintscert 0xbc0befbef 12
def part9 := certTest [⟨keyBit 47, gateMask46, 0, FF, 1⟩] (by decide +kernel)
def part10 := certTest [⟨keyBit 73, gateMask41, 0, FF, 1⟩] (by decide +kernel)
def part11 := certTest [⟨keyBit 47, gateMask41, 0, FF, 1⟩] (by decide +kernel)
def part12 := certTest [firstKeys 0x3000003e0000000000000000000] (by decide +kernel)
def part13 := certTest [firstKeys 0x18000000000] (by decide +kernel)
def part14 := certTest [⟨phaseMask9, 0x300000003c0000003f0000003fc000003ff000003ffc00003fff000000000, 0, FF, 1⟩] (by decide +kernel)
def certCases0 := [part9, part10, part11, part12, part13, part14]
def part15 := certTest [⟨phaseMask9, phaseMask1, 1, FF, 1⟩] (by decide +kernel)
def part16 := certTest [⟨keyBit 37, gateMask41, 0, FF, 1⟩] (by decide +kernel)
def part17 := certTest [⟨keyBit 43, gateMask46, 0, FF, 1⟩] (by decide +kernel)
def part18 := certTest [⟨keyBit 73, gateMask46, 0, FF, 1⟩] (by decide +kernel)
def part19 := certTest [firstKeys (keyRange 75 2)] (by decide +kernel)
def part20 := certTest [⟨keyBit 37, gateMask46, 0, FF, 1⟩] (by decide +kernel)
def certCases1 := [part15, part16, part17, part18, part19, part20]
def part21 := certTest [⟨keyBit 43, gateMask41, 0, FF, 1⟩] (by decide +kernel)
def part22 := certTest [firstKeys 0x300000000000] (by decide +kernel)
def part23 := certTest [firstKeys (keyRange 70 3), firstKeys phaseMask1, ⟨keyBit 37, gateMask120, 1, FF, 1⟩, firstKeys (keyBit 46), firstKeys 0x3000000000000, firstKeys (keyBit 110)] (by decide +kernel)
def part24 := certTest [firstKeys 0xfc0000020000000000000000000000000000, firstKeys (keyRange 106 3), firstKeys 0x60000000000] (by decide +kernel)
def part25 := certTest [firstKeys 0x300000003c0000003f0000003000000000000000000000000000000000000, firstKeys (keyBit 38), ⟨keyBit 73, gateMask120, 1, FF, 1⟩, firstKeys (keyRange 111 2), firstKeys (keyBit 36), ⟨keyBit 43, gateMask120, 1, FF, 1⟩, ⟨keyBit 47, phaseMask1, 1, FF, 1⟩] (by decide +kernel)
def part26 := certTest [firstKeys (keyBit 74)] (by decide +kernel)
def certCases2 := [part21, part22, part23, part24, part25, part26]
private def shardscertGroups := certCases0 ++ certCases1 ++ certCases2
private def shardscert : List Shard := shardscertGroups.flatMap Subtype.val
private theorem cert : Imp 0xbc0befbef 13 := by
  apply imp_of_chk (M:=shardscert) (Q:=hintscert) (by decide) (by decide) (by decide)

  · intro e he; simp only [hintscert,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sub1
    · exact sub2
    · exact sub3
    · exact sub4
    · exact sub5
    · exact sub8
    · exact sub9
  · decide +kernel
  · exact inGroups shardscertGroups
theorem excluded : ¬ Sol Z0 33554431 9550709 12 (C 33554431 {w | w ∈ words}) :=
  exclusion rfl (by decide +kernel) cert
end Q21
end PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
namespace PEqualNP.Outside.V_meta_124337__k17_aux.Quotients
open PEqualNP.Outside.V_meta_124337__k17_aux
namespace Q17
def words : List Nat := [31, 4330468, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
private instance : Bank := ⟨words.map embed,by decide +kernel,by decide +kernel⟩
private theorem h48330365760 : Imp 48330365760 9 := impE (by decide) (by decide) (by decide +kernel)
private theorem h16110121920 : Imp 16110121920 10 := impE (by decide) (by decide) (by decide +kernel)
private def sub0Hints : List (Nat × Nat) := [(48330365760, 9), (16110121920, 10)]
abbrev sub0Test := @tested inferInstance inferInstance sub0Hints 0xbc0befbc0 11
def part0 := sub0Test [⟨keyBit 109, gateMask44, 0, FF, 1⟩] (by decide +kernel)
def part1 := sub0Test [firstKeys phaseMask3] (by decide +kernel)
def part2 := sub0Test [⟨keyBit 109, gateMask112, 0, FF, 1⟩] (by decide +kernel)
def part3 := sub0Test [firstKeys (keyRange 72 2)] (by decide +kernel)
def part4 := sub0Test [firstKeys (keyRange 76 5)] (by decide +kernel)
def part5 := sub0Test [firstKeys phaseMask11] (by decide +kernel)
def sub0Cases0 := [part0, part1, part2, part3, part4, part5]
def part6 := sub0Test [firstKeys (keyRange 74 2)] (by decide +kernel)
def part7 := sub0Test [⟨keyBit 109, gateMask119, 1, FF, 1⟩, firstKeys gateMask117, firstKeys (keyBit 107), firstKeys phaseMask2, firstKeys (keyRange 105 2), firstKeys (keyBit 108), ⟨keyBit 109, gateMask54, 0, FF, 1⟩] (by decide +kernel)
def sub0Cases1 := [part6, part7]
private def shardssub0Groups := sub0Cases0 ++ sub0Cases1
private def shardssub0 : List Shard := shardssub0Groups.flatMap Subtype.val
private theorem sub0 : Imp 0xbc0befbc0 12 := by
  apply imp_of_chk (M:=shardssub0) (Q:=sub0Hints) (by decide) (by decide) (by decide)

  · intro e he
    simp only [sub0Hints,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact h48330365760
    · exact h16110121920
  · decide +kernel
  · exact inGroups shardssub0Groups
private theorem sub2 : Imp 0xbc0bc0bef 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub3 : Imp 0xbc002fbef 11 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub4 : Imp 0xbefbef 11 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub5 : Imp 0xb80baebae 10 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub6 : Imp 0xb40b6db6d 11 := impE (by decide) (by decide) (by decide +kernel)
private theorem sub8 : Imp 0x9c09e79e7 11 := impE (by decide) (by decide) (by decide +kernel)
private theorem h16106189775 : Imp 16106189775 9 := impE (by decide) (by decide) (by decide +kernel)
private def sub9Hints : List (Nat × Nat) := [(16110121920, 10), (16106189775, 9)]
abbrev sub9Test := @tested inferInstance inferInstance sub9Hints 0x3c03cf3cf 11
def part8 := sub9Test [firstKeys (keyRange 72 9)] (by decide +kernel)
def part9 := sub9Test [firstKeys 0x3f00000e00000000000000000000] (by decide +kernel)
def part10 := sub9Test [⟨keyBit 49, keyRange 72 9, 0, FF, 1⟩] (by decide +kernel)
def part11 := sub9Test [⟨keyBit 47, 0x3f00000e00000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part12 := sub9Test [⟨keyBit 47, keyRange 72 9, 0, FF, 1⟩] (by decide +kernel)
def part13 := sub9Test [⟨keyBit 49, 0x3f00000e00000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def sub9Cases0 := [part8, part9, part10, part11, part12, part13]
def part14 := sub9Test [firstKeys 0x1ff000000000, firstKeys phaseMask3, ⟨keyBit 49, gateMask119, 1, FF, 1⟩, firstKeys phaseMask2, firstKeys 0x600000000000, firstKeys (keyBit 48), firstKeys (keyBit 50)] (by decide +kernel)
def part15 := sub9Test [⟨keyBit 47, gateMask117, 0, FF, 1⟩, ⟨keyBit 47, gateMask114, 0, FF, 1⟩, ⟨keyBit 49, gateMask114, 0, FF, 1⟩, ⟨keyBit 49, gateMask117, 0, FF, 1⟩] (by decide +kernel)
def part16 := sub9Test [⟨keyBit 47, gateMask119, 1, FF, 1⟩, firstKeys 0xc00008000000000000] (by decide +kernel)
def sub9Cases1 := [part14, part15, part16]
private def shardssub9Groups := sub9Cases0 ++ sub9Cases1
private def shardssub9 : List Shard := shardssub9Groups.flatMap Subtype.val
private theorem sub9 : Imp 0x3c03cf3cf 12 := by
  apply imp_of_chk (M:=shardssub9) (Q:=sub9Hints) (by decide) (by decide) (by decide)

  · intro e he
    simp only [sub9Hints,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact h16110121920
    · exact h16106189775
  · decide +kernel
  · exact inGroups shardssub9Groups
private def hintscert : List (Nat × Nat) := [(50478382016, 12), (50478189551, 10), (50466061295, 11), (12516335, 11), (49404373934, 10), (48330365805, 11), (41886317031, 11), (16110121935, 12)]
private def rules : CostTree := (.bin 4296211396 1 (.bin 12513280 1 (.bin 32768 1 (.bin 64 1 (.bin 4 0 (.bin 0 0 .nil .nil) .nil) (.bin 16384 1 (.bin 8192 1 .nil .nil) .nil)) (.bin 524288 1 (.bin 262144 1 (.bin 192512 0 .nil .nil) .nil) (.bin 12320768 0 (.bin 2097152 1 .nil .nil) .nil))) (.bin 2148016260 1 (.bin 1074196544 1 (.bin 1074008128 0 (.bin 1073741824 1 .nil .nil) .nil) (.bin 2148016256 0 (.bin 2147483648 1 .nil .nil) .nil)) (.bin 3222024384 1 (.bin 2159812736 1 (.bin 2148200576 1 .nil .nil) .nil) (.bin 4296035268 0 .nil .nil)))) (.bin 12888099780 1 (.bin 8592065028 1 (.bin 6444051396 1 (.bin 5370043332 1 (.bin 4307307460 1 .nil .nil) .nil) (.bin 8592065024 0 (.bin 8589934592 1 .nil .nil) .nil)) (.bin 9666073152 1 (.bin 8602288640 1 (.bin 8592224768 1 .nil .nil) .nil) (.bin 10740081280 1 .nil .nil))) (.bin 50466398336 1 (.bin 35442268224 1 (.bin 34368321536 1 (.bin 34368260096 0 .nil .nil) .nil) (.bin 50466058240 1 (.bin 50465865728 0 .nil .nil) .nil)) (.bin 50478186496 1 (.bin 50467996160 1 (.bin 50466933700 1 .nil .nil) .nil) (.bin 50478382020 0 .nil .nil)))))
private theorem smallBound : Imp 50478382020 13 := by
 apply imp0 (K:=12) (Q:=[(0xbc0befbc0,12)]) (by decide) (by decide) (by decide)
 · intro e he; simp only [List.mem_cons,List.not_mem_nil,or_false] at he; subst e; exact sub0
 · decide +kernel
private theorem validRules : rules.valid (wires 50478382020) (pairs (wires 50478382020))=true := by decide +kernel
private instance : LiveCut := oneMaskCut (scope:=0xbc0befbef) (by decide) smallBound rules.find
 (fun x hx=>CostTree.cert 50478382020 validRules x (by omega))
private def s49 : Shard := ⟨0x800000000000,phaseMask9,0,phaseMask2,1⟩
namespace Atom49
private def ws : List W := [⟨0xbc0000000,0xb2110a,0x1000,0x0,0x1000,5⟩,⟨0x800820820,0x18030110a,0x10000000,0x0,0x10000000,9⟩,⟨0x200208208,0x980921102,0x1000000,0x0,0x1000000,8⟩,⟨0x100104bc4,0x880a2100a,0x0,0x0,0x0,2⟩,⟨0x800820af,0x900b21100,0x0,0x0,0x0,0⟩,⟨0x80082082,0x900b21108,0x100000,0x0,0x100000,7⟩,⟨0x4006f041,0x980b0010a,0x0,0x0,0x0,0⟩,⟨0x40041041,0x980b2010a,0x10000,0x0,0x10000,6⟩,⟨0xbc0000,0x98002110a,0x100,0x0,0x100,4⟩,⟨0x2f000,0x980b0010a,0x10,0x0,0x10,3⟩]
private def frame (z mask : Nat) : ReplayFrame := ⟨false,0x980b2110a,0x2400ceae5,0x980b2110a,0x88888888,13,[1,4,32,64,128,0x200,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x40000000,0x200000000],13,11,110,z,((ws.zipIdx.filter fun e=> mask.testBit e.2).map Prod.fst)⟩
private def f0 := frame 0x899a99a8 0x15f
private theorem ok0 : kFrameValue s49.h3 f0 = false := by decide +kernel
private def f1 := frame 0x899999a8 0x1df
private theorem ok1 : kFrameValue s49.h3 f1 = false := by decide +kernel
private def f2 := frame 0x899a9998 0x35f
private theorem ok2 : kFrameValue s49.h3 f2 = false := by decide +kernel
private def f3 := frame 0x89999998 0x3df
private theorem ok3 : kFrameValue s49.h3 f3 = false := by decide +kernel
private def f4 := frame 0x898a99a8 0x17f
private theorem ok4 : kFrameValue s49.h3 f4 = false := by decide +kernel
private def f5 := frame 0x898999a8 0x1ff
private theorem ok5 : kFrameValue s49.h3 f5 = false := by decide +kernel
private def f6 := frame 0x898a9998 0x37f
private theorem ok6 : kFrameValue s49.h3 f6 = false := by decide +kernel
private def f7 := frame 0x89899998 0x3ff
private theorem ok7 : kFrameValue s49.h3 f7 = false := by decide +kernel
theorem checked :checkedLeaf hintscert 0xbc0befbef 13 s49:=by
 apply kReplaychk_false (frames:=[f0,f1,f2,f3,f4,f5,f6,f7])
 · intro t h
   simp only [List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok0
   · exact ok1
   · exact ok2
   · exact ok3
   · exact ok4
   · exact ok5
   · exact ok6
   · exact ok7
 · decide +kernel
end Atom49



abbrev certTest := @tested inferInstance inferInstance hintscert 0xbc0befbef 13
def part18 := certTest [⟨keyBit 47, keyBit 73, 0, keyBit 109, 0⟩] (by decide +kernel)
def part19 := certTest [⟨keyBit 47, phaseMask8, 0, phaseMask2, 1⟩] (by decide +kernel)
def part21 := certTest [⟨keyBit 47, keyBit 73, 0, keyBit 75, 0⟩] (by decide +kernel)
def part23 := certTest [⟨keyBit 47, keyBit 81, 0, keyBit 109, 0⟩] (by decide +kernel)
def part25 := certTest [⟨keyBit 73, keyRange 108 2, 0, FF, 1⟩] (by decide +kernel)
def part26 := certTest [⟨keyBit 115, 0xf0000000cc000000000000000000000000000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part27 := certTest [⟨keyBit 47, phaseMask12, 0, phaseMask10, 0⟩] (by decide +kernel)
def part28 := certTest [⟨keyBit 47, keyBit 81, 0, gateMask114, 0⟩] (by decide +kernel)
def part29 := certTest [⟨keyBit 47, keyBit 109, 0, 0x1c00000fc000000000000000000000000000, 0⟩] (by decide +kernel)
def part33 := certTest [⟨keyBit 47, keyBit 71, 0, gateMask115, 0⟩] (by decide +kernel)
def part34 := certTest [⟨keyBit 47, keyBit 109, 0, 0x10000000e0000000000000000000000000000000000000000000000000000, 0⟩] (by decide +kernel)
def part35 := certTest [⟨keyBit 47, 0x1000000080000000000000000000000000000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part37 := certTest [⟨keyBit 109, keyRange 141 7, 0, FF, 1⟩] (by decide +kernel)
def part43 := certTest [firstKeys (keyBit 71)] (by decide +kernel)
def part44 := certTest [⟨phaseMask12, 0xf0000000cc00000000000000ffc00000cc000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part45 := certTest [⟨keyBit 47, keyBit 77, 0, gateMask44, 0⟩] (by decide +kernel)
def part46 := certTest [⟨phaseMask12, 0x3300000cf3c0000cf3f000000000, 0, FF, 1⟩] (by decide +kernel)
def part47 := certTest [⟨keyBit 109, 0x1c00000cc000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part48 := certTest [⟨keyBit 115, 0xffc00000cc000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part50 := certTest [⟨keyBit 73, keyBit 75, 0, gateMask54, 0⟩] (by decide +kernel)
def part51 := certTest [⟨keyBit 47, phaseMask2, 1, FF, 1⟩] (by decide +kernel)
def part52 := certTest [⟨keyBit 47, keyBit 109, 0, gateMask43, 0⟩] (by decide +kernel)
def part53 := certTest [⟨phaseMask9, phaseMask2, 1, FF, 1⟩] (by decide +kernel)
def part54 := certTest [⟨keyBit 109, keyRange 206 2, 0, FF, 1⟩] (by decide +kernel)
def part55 := certTest [⟨keyBit 47, keyBit 75, 0, keyRange 105 5, 0⟩] (by decide +kernel)
def part56 := certTest [⟨keyBit 47, keyBit 109, 0, gateMask18, 0⟩] (by decide +kernel)
def part58 := certTest [⟨phaseMask13, phaseMask3, 0, FF, 1⟩] (by decide +kernel)
def part60 := certTest [⟨keyBit 79, phaseMask10, 0, FF, 1⟩] (by decide +kernel)
def part61 := certTest [⟨keyBit 47, keyBit 73, 0, gateMask44, 0⟩] (by decide +kernel)
def part62 := certTest [⟨keyBit 47, keyRange 78 3, 0, FF, 1⟩] (by decide +kernel)
def part65 := certTest [⟨keyBit 109, 0xf0000000c0000000000000000000000000000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part68 := certTest [⟨phaseMask13, keyRange 76 5, 0, FF, 1⟩] (by decide +kernel)
def part69 := certTest [⟨keyBit 79, phaseMask3, 0, FF, 1⟩] (by decide +kernel)
def part71 := certTest [⟨keyBit 47, keyBit 75, 0, gateMask114, 0⟩] (by decide +kernel)
def part74 := certTest [⟨keyBit 47, gateMask18, 0, FF, 1⟩] (by decide +kernel)
def part77 := certTest [firstKeys (keyRange 141 7)] (by decide +kernel)
def part78 := certTest [⟨keyBit 47, keyBit 115, 0, gateMask44, 0⟩] (by decide +kernel)
def part79 := certTest [⟨keyBit 47, keyBit 115, 0, gateMask111, 0⟩] (by decide +kernel)
def part81 := certTest [⟨keyBit 47, keyRange 209 2, 0, FF, 1⟩] (by decide +kernel)
def part82 := certTest [firstKeys 0xf0000000c0000000000000000000000000000000000000000000000000000] (by decide +kernel)
def part83 := certTest [⟨keyBit 47, keyBit 115, 0, gateMask18, 0⟩] (by decide +kernel)
def part86 := certTest [firstKeys (keyRange 206 2)] (by decide +kernel)
def part87 := certTest [⟨keyBit 47, phaseMask7, 0, FF, 1⟩] (by decide +kernel)
def part88 := certTest [⟨keyBit 73, keyBit 75, 0, gateMask114, 0⟩] (by decide +kernel)
def part89 := certTest [⟨keyBit 47, phaseMask13, 0, phaseMask2, 1⟩, firstKeys phaseMask2, firstKeys 0x13f000000000, firstKeys 0x600000000000, ⟨keyBit 47, 0x1ff000000000, 0, FF, 1⟩, ⟨keyBit 47, 0x6000000000000, 0, FF, 1⟩, ⟨keyBit 47, keyBit 51, 0, FF, 1⟩, ⟨keyBit 47, keyBit 72, 0, FF, 1⟩, ⟨keyBit 47, phaseMask13, 0, gateMask117, 0⟩, ⟨keyBit 47, keyBit 73, 0, keyRange 72 2, 0⟩, ⟨keyBit 47, keyBit 73, 0, keyBit 74, 0⟩, ⟨keyBit 47, keyBit 73, 0, keyBit 108, 0⟩] (by decide +kernel)
def part90 := certTest [⟨keyBit 47, keyBit 73, 0, keyRange 76 5, 0⟩, ⟨keyBit 47, keyBit 74, 0, FF, 1⟩, ⟨keyBit 47, keyBit 75, 0, gateMask117, 0⟩, ⟨keyBit 47, keyBit 81, 0, gateMask117, 0⟩, ⟨keyBit 47, keyBit 81, 0, keyRange 72 9, 0⟩, ⟨keyBit 47, keyBit 81, 0, gateMask10, 0⟩, ⟨keyBit 47, keyBit 81, 0, keyRange 105 2, 0⟩, ⟨keyBit 47, keyBit 81, 0, keyBit 107, 0⟩, ⟨keyBit 47, keyBit 81, 0, keyBit 108, 0⟩, ⟨keyBit 47, keyBit 82, 0, FF, 1⟩, ⟨keyBit 47, 0x100000800000000000000000000, 0, FF, 1⟩, ⟨keyBit 47, keyBit 108, 0, FF, 1⟩] (by decide +kernel)
def part91 := certTest [⟨keyBit 47, phaseMask9, 0, phaseMask10, 0⟩, ⟨keyBit 47, keyBit 114, 0, FF, 1⟩, ⟨keyBit 47, keyBit 115, 0, gateMask54, 0⟩] (by decide +kernel)
def part93 := certTest [⟨keyBit 47, 0x1e00000000000, 0, FF, 1⟩, firstKeys (keyBit 50), firstKeys (keyBit 51), firstKeys (keyBit 72), ⟨phaseMask13, gateMask117, 0, FF, 1⟩, ⟨keyBit 73, keyRange 72 2, 0, FF, 1⟩, ⟨keyBit 73, keyBit 74, 0, FF, 1⟩] (by decide +kernel)
def part94 := certTest [firstKeys (keyBit 78), firstKeys (keyBit 82), firstKeys 0x100000800000000000000000000, firstKeys (keyBit 108), ⟨phaseMask9, 0x3300000cf3c0000cf3f000000000, 0, FF, 1⟩, firstKeys (keyBit 114), ⟨keyBit 115, 0x3300000cf3c0000cf3f000000000, 0, FF, 1⟩] (by decide +kernel)
def part95 := certTest [⟨phaseMask8, phaseMask2, 1, FF, 1⟩, ⟨keyBit 47, keyBit 73, 0, keyRange 105 2, 0⟩] (by decide +kernel)
def part96 := certTest [⟨keyBit 47, keyBit 75, 0, gateMask10, 0⟩, ⟨keyBit 47, 0xc0000000e000000000000000000000000000000000000000000000000000000000000, 0, FF, 1⟩] (by decide +kernel)
def part97 := certTest [⟨keyBit 47, keyBit 77, 0, gateMask112, 0⟩, ⟨keyBit 73, gateMask10, 0, FF, 1⟩] (by decide +kernel)
def part98 := certTest [⟨keyBit 47, keyBit 107, 0, FF, 1⟩, ⟨keyBit 73, keyBit 107, 0, FF, 1⟩] (by decide +kernel)
def part99 := certTest [firstKeys (keyBit 70)] (by decide +kernel)
def part101 := certTest [firstKeys (keyRange 110 2), ⟨keyBit 73, keyRange 105 2, 0, FF, 1⟩, ⟨phaseMask12, phaseMask2, 1, FF, 1⟩] (by decide +kernel)
def part102 := certTest [⟨keyBit 47, keyBit 73, 0, gateMask112, 0⟩, ⟨keyBit 47, keyRange 105 2, 0, FF, 1⟩] (by decide +kernel)
def part103 := certTest [⟨keyBit 47, phaseMask12, 0, phaseMask2, 1⟩] (by decide +kernel)
def part104 := certTest [⟨keyBit 47, keyRange 110 4, 0, FF, 1⟩, ⟨keyBit 79, phaseMask2, 1, FF, 1⟩] (by decide +kernel)
def part105 := certTest [⟨keyBit 47, keyBit 75, 0, gateMask119, 1⟩, ⟨keyBit 47, keyBit 71, 0, gateMask119, 1⟩] (by decide +kernel)
def part106 := certTest [⟨keyBit 47, phaseMask13, 0, phaseMask11, 0⟩] (by decide +kernel)
def part107 := certTest [⟨keyBit 47, keyBit 76, 0, FF, 1⟩] (by decide +kernel)
def part109 := certTest [⟨keyBit 47, keyBit 70, 0, FF, 1⟩, ⟨keyBit 47, keyBit 73, 0, keyBit 107, 0⟩] (by decide +kernel)
def part110 := certTest [⟨keyBit 47, keyBit 75, 0, keyRange 72 9, 0⟩, ⟨keyBit 47, keyRange 138 3, 0, FF, 1⟩] (by decide +kernel)
def part112 := certTest [⟨keyBit 47, keyBit 109, 0, 0xc0000000e000000000000000000000000000000000000000000000000000000000000, 0⟩, ⟨keyBit 47, keyBit 81, 0, phaseMask2, 1⟩] (by decide +kernel)
def part114 := certTest [firstKeys (keyBit 76)] (by decide +kernel)
def part115 := certTest [⟨keyBit 73, keyBit 75, 0, gateMask119, 1⟩, firstKeys (keyRange 138 3)] (by decide +kernel)
def part116 := certTest [firstKeys (keyBit 105)] (by decide +kernel)
def part117 := certTest [⟨phaseMask13, phaseMask2, 1, FF, 1⟩] (by decide +kernel)
private def shardscertGroups := [checkedCase s49 Atom49.checked, part18, part19, part21, part23, part25, part26, part27, part28, part29, part33, part34, part35, part37, part43, part44, part45, part46, part47, part48, part50, part51, part52, part53, part54, part55, part56, part58, part60, part61, part62, part65, part68, part69, part71, part74, part77, part78, part79, part81, part82, part83, part86, part87, part88, part89, part90, part91, part93, part94, part95, part96, part97, part98, part99, part101, part102, part103, part104, part105, part106, part107, part109, part110, part112, part114, part115, part116, part117]
private def shardscert : List Shard := shardscertGroups.flatMap Subtype.val
private def cells (i : Nat) : Nat :=
  (match i / 6 with | 3 => 5 | 5 => 3 | r => r) * 6 +
  (match i % 6 with | 1 => 3 | 3 => 1 | c => c)
private def ranks (i : Nat) : Nat := match i with
  | 4 => 5 | 5 => 4 | 7 => 8 | 8 => 7 | r => r
private theorem cert : Imp 0xbc0befbef 14 := by
  apply imp_of_chk_sym (σ := cells) (π := ranks) (M := shardscert) (Q := hintscert)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

  · intro e he; simp only [hintscert,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sub0
    · exact sub2
    · exact sub3
    · exact sub4
    · exact sub5
    · exact sub6
    · exact sub8
    · exact sub9
  · decide
  · decide +kernel
  · exact inGroups shardscertGroups
theorem excluded : ¬ Sol Z0 33554431 9550709 13 (C 33554431 {w | w ∈ words}) :=
  exclusion rfl (by decide +kernel) cert
end Q17
end PEqualNP.Outside.V_meta_124337__k17_aux.Quotients

namespace PEqualNP.Outside.V_meta_124337__k17_aux
instance (priority := high) : Bank := regularBank
end PEqualNP.Outside.V_meta_124337__k17_aux

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan

namespace Group4.Fanout

open Finset
open Relation
open scoped BigOperators

structure OrderedCircuit (N : Nat) where
  input : Finset (Fin N)
  parents : Fin N → Finset (Fin N)
  isOr : Fin N → Bool
  inputParents : ∀ w ∈ input, parents w = ∅
  parentsCard : ∀ w ∉ input, (parents w).card = 2
  earlier : ∀ {w v}, v ∈ parents w → v < w
  value : Finset (Fin N) → Fin N → Bool
  inputValue : ∀ P w, w ∈ input → value P w = decide (w ∈ P)
  gateValue : ∀ P w, w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w, value P v = true)
    else decide (∀ v ∈ parents w, value P v = true)

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

def users (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => x ∈ D.parents w

def outdeg (x : Fin N) : Nat := (D.users x).card

theorem mem_users {v w : Fin N} : w ∈ D.users v ↔ v ∈ D.parents w := by
  simp [users]

def orStep (v w : Fin N) : Prop :=
  D.users v = {w} ∧ D.isOr w = true

abbrev orPath := ReflTransGen D.orStep

def OrEnd (v w : Fin N) : Prop :=
  D.orPath v w ∧ ¬ ∃ z, D.orStep w z

theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
    z = w := by
  have h := (D.mem_users).mpr hz
  rwa [hx, mem_singleton] at h

theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
  D.earlier (D.successor_parent h)

theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
  D.unique_user hw.1 (D.successor_parent hz)

theorem find_end (v : Fin N) : ∃ w, D.OrEnd v w := by
  induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next : ∃ z, D.orStep v z
    · obtain ⟨z, hz⟩ := next
      have lt := D.successor_lt hz
      have hlt : N - z.val < N - v.val := by
        have hzN := z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w, hp, hf⟩ := ih z hlt
      exact ⟨w, hp.head hz, hf⟩
    · exact ⟨v, .refl, next⟩

theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → a = w ∨ ∃ b, D.orStep a b := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · exact inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact inr ⟨_, hst⟩
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → D.orPath a w := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst htail ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact htail.head hst
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (h : ∀ v ∈ D.parents w, D.value P v = D.value Q v) :
    D.value P w = D.value Q w := by
  rw [D.gateValue P w hw, D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])

theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
    D.value P w = true → D.value Q w = true := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw : w ∈ D.input
    · simp only [D.inputValue _ _ hw, decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form : D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v, hv, hv'⟩ := yes
        exact ⟨v, hv, ih v (D.earlier hv) hv'⟩

theorem value_zero (w : Fin N) : D.value ∅ w = false := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw : w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a, ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
      cases form : D.isOr w
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true, decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)

theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
    (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm := D.successor_parent hs
    have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw, if_pos hs.2]
    exact decide_eq_true ⟨_, hm, ih⟩

theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) :
    ∀ w, ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source : w ∈ D.input
    · rw [D.inputValue P _ source, D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach : D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b, hab⟩
        · exact stop
        · have hb := D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach

theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) (hw : ¬ D.orPath x w) :
    D.value P w = D.value Q w := D.stable_outside h differ stop w hw

end OrderedCircuit

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

noncomputable def endWire (x : Fin N) : Fin N :=
  Classical.choose (D.find_end x)

theorem end_spec (x : Fin N) : D.OrEnd x (D.endWire x) :=
  Classical.choose_spec (D.find_end x)

theorem paths_join_at_end {x y w : Fin N}
    (hx : D.orPath x w) (hy : D.orPath y w) :
    D.endWire x = D.endWire y := by
  have hyToX := hy.trans (D.suffix_to_end (D.end_spec x) w hx)
  rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
  · exact endEq
  · exact False.elim ((D.end_spec x).2 next)

structure Sparse where
  output : Fin N
  outputNoUsers : D.users output = ∅
  everyWireUsed : ∀ w, w ≠ output → 0 < D.outdeg w
  singletonFalse : ∀ x ∈ D.input, D.value {x} output = false

namespace Sparse

variable {D} (S : D.Sparse)

def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true

theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
  simpa [Adj, Finset.pair_comm] using h

theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
  simp [Adj, S.singletonFalse _ hx]

theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)

theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
  intro ht
  have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction

theorem support_dominates {x y} (hx : x ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) :
    ∀ z, S.Adj x z → S.Adj y z := by
  intro z h
  let P : Finset (Fin N) := {y,z}
  let Q : Finset (Fin N) := insert x P
  have hboth : D.value P (D.endWire x) = D.value Q (D.endWire x) :=
    (D.value_mono (P := {y}) (Q := P) (by simp [P]) _ signal).trans
      (D.value_mono (P := {y}) (Q := Q) (by simp [P,Q]) _ signal).symm
  have e := D.stable_off_end (D.end_spec x)
    (P := P) (Q := Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
  have positive : D.value Q S.output = true :=
    D.value_mono (P := {x,z}) (Q := Q) (by simp [P,Q,insert_subset_iff]) _ h
  exact e.trans positive

theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)

theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (eq : D.endWire x = D.endWire y) : ∀ z, S.Adj x z ↔ S.Adj y z := by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
    rw [← eq]
    exact S.own_end hx

theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
    D.endWire x ≠ D.endWire y :=
  fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)

def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 ≤ D.outdeg (D.endWire x)

end Sparse

def AndExit (x g : Fin N) : Prop :=
  D.users (D.endWire x) = {g} ∧ D.isOr g = false

theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem exit_not_input {x g} (h : D.AndExit x g) : g ∉ D.input := by
  intro hn
  have hp := D.exit_parent h
  simp [D.inputParents _ hn] at hp

theorem other_parent {x g} (h : D.AndExit x g) :
    ∃ z ∈ D.parents g, z ≠ D.endWire x := by
  have H := card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩

theorem no_path_to_partner {x g z} (h : D.AndExit x g)
    (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) : ¬ D.orPath x z := by
  intro path
  rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
  · exact hne he
  · have hg := D.unique_user hw.1 hz
    have eq : D.isOr g = true := hg.symm ▸ hw.2
    rw [h.2] at eq
    contradiction

theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region : Fin N → Prop)
    (earlierRegion : ∀ {w v}, region w → v ∈ D.parents w → region v)
    (gateEqual : region g → D.value P g = D.value Q g) :
    ∀ w, region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi : w ∈ D.input
    · rw [D.inputValue P _ wi, D.inputValue Q _ wi, decide_eq_decide]
      exact diff w wi (fun e => hpath (e ▸ .refl))
    · by_cases he : w = g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach : D.orPath x a
        · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
          · subst a
            exact False.elim (he (D.unique_user h.1 ha))
          · have eb := D.unique_user hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.earlier ha) (earlierRegion hw ha) reach

theorem stable_before_and {x g z} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (earlier : z < g) (hpath : ¬ D.orPath x z) :
    D.value P z = D.value Q z :=
  D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
    (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath

theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
    D.value {x} w = true ↔ D.orPath x w := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩ := D.other_parent h
    have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
        a ∈ (∅ : Finset (Fin N))) := by
      intro a _ ha
      simp [ha]
    have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff : D.value {x} g = false := by
      rw [D.gateValue {x} g (D.exit_not_input h), if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame : D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero, ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)

namespace Sparse

variable {D} (S : D.Sparse)

theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
    (hy : y ∈ D.input) (adj : S.Adj x y) :
    ∃ g, D.AndExit x g := by
  have pos : 0 < D.outdeg (D.endWire x) := by
    by_contra! dead
    have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w : Fin N) : ¬ D.orPath x w → D.value {x,y} w = D.value {y} w := by
      induction w using (measure (fun v : Fin N => v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw : w ∈ D.input
        · have ne : w ≠ x := fun e => off (e ▸ .refl)
          simp [D.inputValue _ _ hw, ne]
        · apply D.gate_congr hw
          intro a ha
          apply ih a (D.earlier ha)
          intro path
          rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
          · have mem := D.mem_users.mpr ha
            rw [eq,empty] at mem
            exact Finset.notMem_empty _ mem
          · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
    exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
  have one : (D.users (D.endWire x)).card = 1 := by
    unfold Branch outdeg at hb
    unfold outdeg at pos
    omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have hop : D.isOr g = false := by
    cases e : D.isOr g
    · rfl
    · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
    D.value {y} z = true := by
  by_contra! no
  let P : Finset (Fin N) := {y}
  let Q : Finset (Fin N) := {x,y}
  have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q) := by
    intro a _ ha
    simp [P,Q,ha]
  have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
  have hzQ : D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
    rw [D.gateValue R g (D.exit_not_input he), if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy, adj] at e
  contradiction

theorem matching_exits {x y g h} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) (ey : D.AndExit y h) : g = h := by
  obtain ⟨z,hz,hne⟩ := D.other_parent ex
  have ht := S.exit_guard hx hy adj ex hz hne
  have walk := (D.unbranch_singleton hy ey z).mp ht
  rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
  · subst z
    exact D.unique_user ey.1 hz
  · have same := D.unique_user step.1 hz
    have e : D.isOr g = true := same ▸ step.2
    rw [ex.2] at e
    contradiction

theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
    (diff : D.endWire x ≠ D.endWire y) :
    D.parents g = {D.endWire x, D.endWire y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact D.exit_parent ex
    · exact D.exit_parent ey
  · rw [D.parentsCard g (D.exit_not_input ex)]
    simp [diff]

theorem unbranch_neighbors_same_end {x y z gx gy gz}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (hxy : S.Adj x y) (hxz : S.Adj x z)
    (xx : D.AndExit x gx) (yy : D.AndExit y gy) (zz : D.AndExit z gz) :
    D.endWire y = D.endWire z := by
  have gxy := S.matching_exits hx hy hxy xx yy
  have gxz := S.matching_exits hx hz hxz xx zz
  subst gy
  subst gz
  have p := parents_pair (D := D) xx zz (S.pos_distinct_ends hx hz hxz)
  have em := D.exit_parent yy
  rw [p, mem_insert, mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm

theorem unbranch_neighbors_cross {x y gx gy : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input)
    (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
    ∀ {a b}, a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
  intro a b ha _ hxa hyb
  have same := S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner := D.exit_parent yy
  have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb

theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g, D.value {y} z = true := by
  obtain ⟨z,hz,hd⟩ := D.other_parent ex
  have no : D.value {y} (D.endWire x) = false := by
    cases e : D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_, z, hz, S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex), if_neg (by simp [ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))

theorem single_exit_injective {a x y g} (ha : a ∈ D.input) (hx : x ∈ D.input)
    (hy : y ∈ D.input) (hax : S.Adj a x) (hay : S.Adj a y)
    (ex : D.AndExit x g) (ey : D.AndExit y g) : D.endWire x = D.endWire y := by
  by_contra distinct
  have px := D.exit_parent ex
  have py := D.exit_parent ey
  have yes := S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
  exact S.support_not_adj hy ha yes (S.adj_symm hay)

theorem first_meet {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (h : S.Adj x y) :
    ∃ g, D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true := by
  classical
  let interesting := univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem : ∀ (w : Fin N), w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
    simp [interesting]
  have nonempty : interesting.Nonempty :=
    ⟨S.output, (hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g := interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
  have input : g ∉ D.input := by
    intro hg
    rw [D.inputValue _ _ hg, decide_eq_true_eq, mem_insert, mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex, D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey, D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on : ∀ a ∈ D.parents g, D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true := by
    intro a ha hpair
    by_contra! hn
    have amem := (hmem a).mpr ⟨hpair, Bool.eq_false_iff.mpr hn.1, Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate : D.isOr g = false := by
    cases f : D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input, if_pos f, decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩ := gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop : ¬ D.isOr g = true := by simp [andGate]
  rw [D.gateValue _ _ input, if_neg aop, decide_eq_true_eq] at gxy
  have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
      ∃ a ∈ D.parents g, D.value P a = false := by
    rw [D.gateValue _ _ input, if_neg aop, decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv => by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩ := some_fails {y} gy
  obtain ⟨b,bh,bx⟩ := some_fails {x} gx
  have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
  have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
  have ab : a ≠ b := by
    rintro rfl
    rw [atx] at bx
    contradiction
  exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Fanout.OrderedBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_init [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)

abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

private def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
  univ.filter fun w => w.val < n

private def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
  gateAt C (w.val - n)

private def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs

private def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false

def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
  List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)

private def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false

private theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
  simp [raw]

private theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
    w.val - n < C.gates.length := by
  have hw : w.val < n + C.gates.length := w.isLt
  omega

private theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
    ∃ a b : Wire n C, (actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
  obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
  have hxw : x < w.val := by omega
  have hyw : y < w.val := by omega
  let a : Wire n C := ⟨x, hxw.trans w.isLt⟩
  let b : Wire n C := ⟨y, hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents, actualGate, Nat.not_lt_of_ge hw, hxy, a,b,Fin.ext_iff]

private theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
    (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
  have small := raw_iff.mp hw
  have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs, List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
  rw [eq]

private theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
    (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a, circuitValue n C P b] := by
  let j := w.val - n
  have hj : j < C.gates.length := gate_index w hw
  have hwj : w.val = n + j := by dsimp [j]; omega
  have hlen : (fromInputs n C P).length = n := by simp [fromInputs]
  have hg : C.gates[j]'hj = actualGate n C w := by
    unfold actualGate gateAt
    exact (List.getD_eq_getElem _ _ hj).symm
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false =
    (actualGate n C w).op.eval
      [(run C.gates (fromInputs n C P)).getD a.val false,
        (run C.gates (fromInputs n C P)).getD b.val false]
  have ix : w.val = (fromInputs n C P).length + j :=
    hwj.trans (congrArg (· + j) hlen.symm)
  rw [ix, run_gate _ _ j hj, hg, inp]
  simp [← ix, show a.val < w.val from ha, show b.val < w.val from hb]

def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input := raw n C
  parents := parents n C
  isOr := isOr n C
  inputParents := by
    intro w hw
    simp [parents, raw_iff.mp hw]
  parentsCard := by
    intro w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
    simp [he, hne]
  earlier := by
    intro w v hv
    by_cases less : w.val < n
    · simp [parents, less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
      rw [he, mem_insert, mem_singleton] at hv
      exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  value := circuitValue n C
  inputValue := value_of_input
  gateValue := by
    intro P w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,inp,ha,hb,hne,he⟩ := two_parents sh after
    have hgc : actualGate n C w ∈ C.gates := by
      unfold actualGate gateAt
      rw [List.getD_eq_getElem _ _ (gate_index w after)]
      exact List.getElem_mem (gate_index w after)
    have hop := (hmono (actualGate n C w) hgc).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp, he]
    rcases hop with hop | hop <;> simp [isOr, hop, GateOp.eval]

def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i

def rowLift (C : Circuit) (r : Fin 5) : Wire 10 C := inputLift C (Fin.castAdd 5 r)

def colLift (C : Circuit) (r : Fin 5) : Wire 10 C := inputLift C (Fin.natAdd 5 r)

theorem same_pair (C : Circuit) (i j : Fin 5) :
    fromInputs 10 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 5) (m := 5)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 5 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn] <;> omega
  · congr 1
    funext a
    have hn : (a.val + 5) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn] <;> omega

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 10 C)
    (ho : C.output < 10+C.size) (r c : Fin 5) :
    (toOrdered 10 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 10 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 5 → Fin 5 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 10 C) (ho : C.output < 10 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 10 C hm hs).input,
      (toOrdered 10 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 10 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 5
  · let r : Fin 5 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 5 := ⟨v.val-5,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

end Group4.Fanout.OrderedBridge

namespace Group4.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
    (valid : Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step := gateBit k roots (valid g (by simp))
    have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]

def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws

inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
  | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)

inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
  | base : Built roots 0 roots
  | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact inl (inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact inl (inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact inl (inr (inr ha))
    · exact inr (.conj ha hb)

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact inl (inr (inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact inl (inr (inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact inl (inr (inl rfl))
    · exact inr (.disj ha hb)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact inl h
  · exact inr (inl h)
  · exact inr (inr (List.mem_append_left _ h))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩ := ih
    obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
    obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
    have oldLength := builtLength prior
    have different : i ≠ j := by
      intro same
      subst j
      have swap : a = b := v_i.symm.trans v_j
      have eqW : w = a := by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (inr (inr (eqW.symm ▸ am)))
    let op : GateOp := if mode then .or else .and
    let g : Gate := ⟨op,[i,j]⟩
    let grown : Circuit := ⟨C.gates ++ [g],0⟩
    have evaluated : gateWord ws g = w := by
      have argI : ws.getD i 0 = a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ : ws.getD j 0 = b := by
        rw [List.getD_eq_getElem _ _ hj]
        exact v_j
      rw [equation]
      cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
        if_false,if_true,argI,argJ]
    refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

end Group4.Sized

namespace PEqualNP.CircuitMoves

open PEqualNP.CircuitLowerBounds

end PEqualNP.CircuitMoves

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

end Group4.Fanout.NoDeadWire

namespace Group4.Fanout

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def uses (pred : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v ∈ pred w

def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires, v ∈ pred w

theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
    (∑ v ∈ wires, (uses pred v).card) =
      ∑ w : V, (pred w ∩ wires).card := by
  classical
  calc
    _ = ∑ v ∈ wires, ∑ w : V, if v ∈ pred w then 1 else 0 := by
      simp [uses, sum_boole]
    _ = ∑ w : V, ∑ v ∈ wires, if v ∈ pred w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]

theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
    (hs : source ∈ wires)
    (reachable : ∀ v ∈ wires, v ≠ source → (pred v ∩ wires).Nonempty)
    :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires, ((uses pred v).card - 1) := by
  classical
  let boundary := leaving pred wires
  have dis : Disjoint wires boundary := by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard : boundary.card ≤ ∑ v ∈ boundary, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a', mem_inter.mpr ⟨hpred, ha'⟩⟩)
    simpa using h
  have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
      (g := fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis, ← sum_uses pred wires] at both
  have outSum : (∑ v ∈ wires, (uses pred v).card) ≤
      (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end Group4.Fanout

namespace Group4.Fanout

open Finset
open scoped BigOperators

private theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred : V → Finset V} {A : Finset V} {w : V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A, v ∈ pred w := by
  simp [leaving]

namespace OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N}

theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
    (hb : b ∈ D.parents g) (hne : a ≠ b) :
    D.parents g = {a,b} := by
  have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · rw [D.parentsCard _ hgi]
    simp [hne]

namespace Sparse

variable (S : D.Sparse)

noncomputable def excess (_S : D.Sparse) : Nat :=
  ∑ w : Fin N, (D.outdeg w - 1)

theorem excess_count (hn : 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card) := by
  classical
  have hsum := sum_uses D.parents (univ : Finset (Fin N))
  change (∑ w : Fin N, D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec : ∀ w, (D.parents w).card = if w ∈ D.input then 0 else 2 := by
    intro w
    by_cases hw : w ∈ D.input
    · simp [hw, D.inputParents _ hw]
    · simp [hw, D.parentsCard _ hw]
  have totalOut : (∑ w : Fin N, D.outdeg w) = 2 * (N - D.input.card) := by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  let nonoutput : Finset (Fin N) := univ.erase S.output
  have output0 : D.outdeg S.output = 0 := by simp [outdeg, S.outputNoUsers]
  have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0, Nat.zero_sub, Nat.add_zero] at hrem1 hrem2
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput, D.outdeg x := by
    rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos := S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, hs, hrem2, totalOut]

def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true

theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
  simp [active]

theorem active_parent {x} (hx : x ∈ D.input) :
    ∀ w ∈ S.active x, w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
  intro w hw hne
  have val := S.active_eq.mp hw
  have hin : w ∉ D.input := by
    intro q
    simpa [D.inputValue _ _ q, hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p : D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v, hv, yes⟩ := val
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr yes⟩⟩

theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
    (ht : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card) := by
  classical
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx)
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x, (D.outdeg w - 1) at general
  let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
  let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
  have split (A : Finset (Fin N)) :
      (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, remainder w := by
    have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
      by_cases hT : w ∈ T
      · have pos := ht w hT
        simp only [fee, hT, ite_true, remainder]
        omega
      · simp [fee, hT, remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check : A.filter (fun w => w ∈ T) = A ∩ T := by
      ext w
      simp
    congr 1
    simp only [fee, sum_boole, check, Nat.cast_id]
  have limits := sum_le_sum_of_subset (f := remainder) (subset_univ (S.active x))
  have total := split univ
  change S.excess = _ at total
  rw [univ_inter] at total
  rw [split] at general
  omega

instance decidableAdj (v w) : Decidable (S.Adj v w) := by
  unfold Adj
  infer_instance

noncomputable instance decidableBranch (w) : Decidable (S.Branch w) := by
  unfold Branch
  infer_instance

noncomputable def branchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter S.Branch

noncomputable def unbranchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun w => ¬ S.Branch w

def dominates (R : Finset (Fin N)) (v w : Fin N) : Prop :=
  ∀ z ∈ R, S.Adj w z → S.Adj v z

instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
  unfold dominates
  infer_instance

noncomputable def dominated (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  ((S.branchReps R).erase v).filter (S.dominates R v)

noncomputable def unbranchNbrs (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)

noncomputable def branchWires (R : Finset (Fin N)) : Finset (Fin N) :=
  (S.branchReps R).image D.endWire

theorem branch_count_le_excess {R : Finset (Fin N)}
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess := by
  classical
  let T := S.branchWires R
  have same : T.card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid : T.card ≤ ∑ w ∈ T, (D.outdeg w - 1) := by
    rw [card_eq_sum_ones T]
    apply sum_le_sum
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have take : 2 ≤ D.outdeg (D.endWire v) := (mem_filter.mp hv).2
    omega
  rw [←same]
  exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))

theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
    (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card := by
  classical
  have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    have vi : v ∈ D.input := sub ((mem_filter.mp hv).1)
    have sig := S.active_eq.mp (mem_inter.mp hw).1
    have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
    apply mem_image.mpr
    refine ⟨v, ?_,rfl⟩
    by_cases e : v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩, dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
    {v : Fin N} (hv : v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
  have hT : ∀ w ∈ S.branchWires R, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi := S.boundary_le_branch_excess (sub hv) _ hT
  have hc := S.active_branch_card sub (x := v)
  omega

def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
  ∃ p ∈ S.branchReps R, S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v, ¬ S.dominates R p u

noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance

theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      (leaving D.parents (S.active v)).card := by
  classical
  let U := S.unbranchNbrs R v
  let L := leaving D.parents (S.active v)
  have hvI := sub hv
  have parts (u : Fin N) (hu : u ∈ U) : u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨hu,hn⟩ := mem_filter.mp h₁
    exact ⟨hu,hn,h₂⟩
  have found (u : Fin N) (hu : u ∈ U) : ∃ g, D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
  let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
  have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
    simp only [ex, dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub : U.image ex ⊆ L := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have hi := parts u hu
    obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_, z, S.active_eq.mpr on, hz⟩
    intro yes
    exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
  have hsame : (U.image ex).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have hA := parts a ha
    have hB := parts b hb
    apply separate hA.1 hB.1
    have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb
    exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
  by_cases need : S.needsNewExit R v
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩ := need
    have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
    have hg : g ∈ L := by
      apply mem_leaving_iff.mpr
      refine ⟨?_, a, S.active_eq.mpr ona, ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh : g ∉ U.image ex := by
      intro same
      obtain ⟨u,hu,eq⟩ := mem_image.mp same
      have exit : D.AndExit u g := eq ▸ hx u hu
      have m := D.exit_parent exit
      rw [parent_pair_of_card ha hb diff, mem_insert, mem_singleton] at m
      have uh := parts u hu
      rcases m with ea | eb
      · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct := card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh, hsame] at ct
    exact ct
  · have facts := card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts

theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
  have hi := S.branch_exit_requirement sub separate hv
  have hc := S.branch_compact_capacity sub hv
  have eq : (S.branchWires R).card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw [eq] at hc
  exact hi.trans hc

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Finite

abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat

def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit

def members (n w : Nat) : List Nat := (List.range n).filter w.testBit

def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0

def full (n : Nat) : Nat := (1 <<< n)-1

def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0

def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)

def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0

def pays (g z : Graph) (u limit : Nat) : Bool :=
  let n := g.length
  let b := full n ^^^ u
  let bCount := countBits n b
  bCount ≤ limit && (members n b).all fun v =>
    let peers := ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
    let demand := members n (neighborhoods g v &&& u)
    let branchEdge := (members n (neighborhoods g v &&& b)).any (fun w =>
      demand.all (fun j => !possibleDominates g z w j))
    demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers

def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)

def complement (g : Graph) : Graph :=
  g.map (fun mask => full g.length ^^^ mask)

end Group4.Finite
namespace Group4.Finite

theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
  simp [members]

theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
  simp [members, countBits, List.countP_eq_length_filter]

private theorem maskFold_bit (l : List Nat) (i acc : Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, one_shift_test]
    simp [Bool.or_assoc]

theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, maskFold_bit]

private def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc

private def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)

private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance

private theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁ : a = i
  · have eq : (j=b) ↔ endpoints i j (a,b) := by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
  · by_cases h₂ : b = i
    · have eq : (j=a) ↔ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁, if_pos h₂, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
    · have neq : ¬ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]

private theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih, touch_bit, Bool.or_assoc, List.any_cons]

theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g, arcs_fold_bit, endpoints]

end Group4.Finite

namespace Group4.Finite

def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q

def pairConflict (g z : Graph) (p q : Nat) : Bool :=
  arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
    (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)

def conflictMasks (g z : Graph) : Graph :=
  (List.range g.length).map fun p =>
    maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)

def canAdd (g forbidden : Graph) (p chosen : Nat) : Bool :=
  let ns := neighborhoods g p &&& chosen
  (neighborhoods forbidden p &&& chosen) == 0 &&
    (ns == 0 ||
      ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))

def grow (g forbidden : Graph) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)

def passingFast (g z : Graph) (cap : Nat) : List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)

end Group4.Finite

namespace Group4.Finite

theorem and_mask_zero {m : Nat} {l : List Nat}
    (h : ∀ i ∈ l, m.testBit i = false) : m &&& maskOf l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p : i ∈ l
  · simp [p,h i p]
  · simp [p]

theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
    (hq : q ∈ l) (on : m.testBit q = true)
    (unique : ∀ i ∈ l, m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩

theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
    (compatible : ∀ q ∈ selected, (neighborhoods forbidden p).testBit q = false)
    (oneNbr : ∀ q ∈ selected, ∀ r ∈ selected, arc g p q = true → arc g p r = true → q=r)
    (disconnected : ∀ q ∈ selected, arc g p q = true → ∀ r ∈ selected, arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true := by
  have noBad := and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h : ∃ q ∈ selected, arc g p q = true
  · obtain ⟨q,hq,hx⟩ := h
    have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq, Nat.log2_two_pow]
    have qnone := and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero : neighborhoods g p &&& maskOf selected = 0 := by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]

theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]

theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
  simp [maskOf]

theorem maskOf_members {n u : Nat} (outside : ∀ i, n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih : i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction

theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
    (outside : ∀ i, g.length ≤ i → u.testBit i = false)
    (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
    (can : ∀ p, p < g.length → u.testBit p = true →
      ∀ known : List Nat, (∀ q ∈ known, q < p ∧ q < g.length ∧ u.testBit q = true) →
        canAdd g (conflictMasks g z) p (maskOf known) = true)
    (payment : pays g z u cap = true) :
    u ∈ passingFast g z cap := by
  let missing := full g.length ^^^ u
  have step (r p skip : Nat) (size : p+r = g.length)
      (bound : countBits g.length missing ≤ countBits p missing + skip) :
      u ∈ grow g (conflictMasks g z) r p skip (maskOf (members p u)) := by
    induction r generalizing p skip with
    | zero => simp_all [grow,maskOf_members outside]
    | succ r ih =>
      have hp : p < g.length := by omega
      have bit : missing.testBit p = !(u.testBit p) := by
        simp [missing,full,Nat.testBit_xor,Nat.shiftLeft_eq,hp]
      have next := ih (p+1) 
      rw [grow]
      by_cases on : u.testBit p = true
      · have ok := can p hp on _ (fun q h => by
          obtain ⟨lt,yes⟩ := members_mem.mp h
          exact ⟨lt,lt.trans hp,yes⟩)
        rw [if_pos ok]
        apply List.mem_append_left
        have branch := next skip (by omega) (by simpa [countBits,List.range_succ,bit,on] using bound)
        simpa [members,List.range_succ,on,maskOf_append,maskOf_singleton] using branch
      · have off := Bool.eq_false_iff.mpr on
        have debt : countBits (p+1) missing = countBits p missing + 1 := by
          simp [countBits,List.range_succ,bit,off]
        have le : countBits (p+1) missing ≤ countBits g.length missing := by
          apply List.Sublist.countP_le
          exact List.range_sublist.mpr hp
        have hs : skip ≠ 0 := by omega
        rw [if_neg hs]
        apply List.mem_append_right
        have branch := next (skip-1) (by omega) (by omega)
        simpa [members,List.range_succ,off] using branch
  exact List.mem_filter.mpr ⟨by simpa [members,maskOf] using step g.length 0 cap (by simp) (by simpa [countBits] using budget),payment⟩

end Group4.Finite

namespace Group4.Finite

theorem pairConflict_false {g z : Graph} {p q : Nat}
    (rowBound : ∀ j, g.length ≤ j → arc g q j = false)
    (compatible : arc g p q = true →
      ∀ a b, a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false := by
  by_cases hit : arc g p q = true
  · have all :
        (members g.length (neighborhoods g p)).all
          (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨hr,onA⟩ := members_mem.mp ha
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
      by_cases hb : b < g.length
      · by_cases onB : arc g q b = true
        · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
          have bne : b ≠ a := fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off, bne]
        · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
          simp [no]
      · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no := Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]

theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
    (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]

end Group4.Finite

namespace Group4.Finite

theorem possibleDominates_relax {g z G Z : Graph}
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {v r : Nat} (strong : possibleDominates G Z v r = true) :
    possibleDominates g z v r = true := by
  have final : neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bad
  have L := keptTrue r bit left
  unfold arc at L
  have R : ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true := by
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
  rw [← Nat.testBit_or, ← Nat.testBit_and, final, Nat.zero_testBit] at truth
  contradiction

theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
  let n := G.length
  let b := full n ^^^ u
  let bCount := countBits n b
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
  refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
  intro v vb
  have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
  let d := members n (neighborhoods g v &&& u)
  let D := members n (neighborhoods G v &&& u)
  let p := (members n (b &&& others n v)).filter (possibleDominates g z v)
  let P := (members n (b &&& others n v)).filter (possibleDominates G Z v)
  let extra (g z : Graph) (l : List Nat) :=
    (members n (neighborhoods g v &&& b)).any fun w =>
      l.all fun j => !possibleDominates g z w j
  have adjSubset (mask : Nat) :
      members n (neighborhoods g v &&& mask) ⊆
        members n (neighborhoods G v &&& mask) := by
    intro a ha
    rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds : d ⊆ D := adjSubset u
  have nd : d.Nodup := members_nodup _ _
  have bigNodup : D.Nodup := members_nodup _ _
  have pNodup : P.Nodup := (members_nodup _ _).filter _
  have peer_included : P ⊆ p := by
    intro a ha
    obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
  have peer_count := pNodup.length_le_of_subset peer_included
  have deg_count := nd.length_le_of_subset ds
  have strictCount :
      d.length + (if extra g z d then 1 else 0) ≤
        D.length + (if extra G Z D then 1 else 0) := by
    by_cases eq : d.length = D.length
    · have memEq : ∀ a ∈ D, a ∈ d := by
        have inc : d.toFinset ⊆ D.toFinset := fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card : D.toFinset.card ≤ d.toFinset.card := by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF := Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset, eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh : extra g z d = true
      · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
        have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no := List.all_eq_true.mp yes j (memEq j hj)
          cases e : possibleDominates G Z w j
          · rfl
          · have := possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt : d.length < D.length := by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega

end Group4.Finite

namespace Group4.Fanout

open Finset OrderedCircuit
open Group4.Finite

structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
  classWire : Fin n → Fin N
  classWire_raw : ∀ q, classWire q ∈ D.input
  classWire_end_injective : Function.Injective (D.endWire ∘ classWire)

namespace Numbered

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)

set_option maxHeartbeats 1500000 in
abbrev Class (_K : Numbered S n) := Fin n

set_option maxHeartbeats 1500000 in
noncomputable def classBank : Finset (Fin N) := Finset.univ.image K.classWire

set_option maxHeartbeats 1500000 in
theorem classBank_subset : K.classBank ⊆ D.input := by
  intro w hw
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact K.classWire_raw q

set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w : Fin N} (hv : v ∈ K.classBank) (hw : w ∈ K.classBank)
    (eq : D.endWire v = D.endWire w) : v = w := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact congrArg K.classWire (K.classWire_end_injective eq)

set_option maxHeartbeats 1500000 in
abbrev classAdj (v w : K.Class) : Prop :=
  S.Adj (K.classWire v) (K.classWire w)

set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v : K.Class) : List Nat :=
  ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val

set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w : K.Class) : w.val ∈ K.neighbors v ↔ K.classAdj v w := by
  unfold neighbors
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h := List.mem_filter.mp hc
    exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
  List.ofFn fun v : K.Class => maskOf (K.neighbors v)

set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
  simp [actualGraph]

set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph, List.getElem_ofFn, maskOf_bit, decide_eq_true_eq]
  exact K.neighbor_mem v w

set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
  ⟨S.adj_symm,S.adj_symm⟩

set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
  S.not_loop (K.classWire_raw v)

set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
  maskOf (((List.finRange n).filter
    fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)

set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
    K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
  simp only [unbranchMask, maskOf_bit, decide_eq_true_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
  fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)

set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec : ∀ v : K.Class, mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card := by
  let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
  let integers := members n mask
  have equalFirst : integers.toFinset = chosen.image Fin.val := by
    ext w
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩ := members_mem.mp hw
      let v : Fin n := ⟨w,hi⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
    ext w
    change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
  calc
    countBits n mask = integers.length := (members_count _ _).symm
    _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
    _ = (chosen.image Fin.val).card := by rw [equalFirst]
    _ = chosen.card := card_image_of_injective _ Fin.val_injective
    _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
    _ = (K.classBank.filter pred).card := by rw [equalLast]

set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
    ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
      S.Branch (K.classWire v) := by
  have hi : (full n).testBit v.val = true := by
    simp [full, Nat.shiftLeft_eq, v.isLt]
  rw [Nat.testBit_xor, hi, Bool.true_xor]
  calc
    _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
      cases K.unbranchMask.testBit v.val <;> decide
    _ ↔ _ := by simp [K.unbranch_mask_bit]

set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
    countBits n
        (full n ^^^ K.unbranchMask) =
      (S.branchReps K.classBank).card :=
  K.count_class_predicate _ S.Branch K.branch_mask_bit

set_option maxHeartbeats 1500000 in
private theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
  simp [full,Nat.shiftLeft_eq,h]

set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
    (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
  have hv : v.val < K.actualGraph.length := by rw [K.graph_length]; exact v.isLt
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
  simp only [complement,List.getElem_map]
  rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
  have hx := K.graph_bit v w
  unfold neighborhoods at hx
  rw [List.getD_eq_getElem _ _ hv] at hx
  cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
  · exact hx
  · simp [hx]

set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n ≤ w) :
    (neighborhoods K.actualGraph v.val).testBit w = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
  intro hit
  obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
  have lt := w'.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem actual_possible_iff (v r : K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r) := by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    have yes := (K.graph_bit r w).mpr hrq
    have bad := congrArg (fun x : Nat => x.testBit w.val) e
    rw [Nat.testBit_and, Nat.testBit_or, yes, Bool.true_and, Nat.zero_testBit] at bad
    have off := (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope : w < n
    · let q : K.Class := ⟨w,inScope⟩
      by_cases hit : K.classAdj r q
      · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
        have neq : w ≠ v.val := by
          intro e
          have E : q = v := Fin.ext e
          rw [E] at h
          exact K.not_class_loop v h
        simp [no,neq]
      · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
        simp [off]
    · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]

set_option maxHeartbeats 1500000 in
private theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
    {n : Nat} (scope : ∀ w ∈ l, w<n) : countBits n (maskOf l) = l.length := by
  let p := members n (maskOf l)
  have eq : ∀ w, w ∈ p ↔ w ∈ l := by
    intro w
    change w ∈ members n (maskOf l) ↔ w ∈ l
    rw [members_mem,maskOf_bit,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
  have np : p.Nodup := (List.nodup_range (n := n)).filter _
  have len : p.length = l.length := Nat.le_antisymm
    (np.length_le_of_subset fun w h => (eq w).mp h)
    (nodup.length_le_of_subset fun w h => (eq w).mpr h)
  exact (members_count n (maskOf l)).symm.trans len

set_option maxHeartbeats 1500000 in
private theorem demand_count (v : K.Class) :
    (members n
      (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
      (S.unbranchNbrs K.classBank (K.classWire v)).card := by
  rw [members_count]
  have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
    (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
      rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
  rw [e]
  simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]

set_option maxHeartbeats 1500000 in
private theorem other_bit (v w : K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v := by
  have hi := full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h : w = v
  · simp [h]
  · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h,h']

set_option maxHeartbeats 1500000 in
private theorem peer_count (v : K.Class) (b : Nat)
    (branch : ∀ w : K.Class, b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card := by
  let list := (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
  have scope : ∀ w ∈ list, w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
  have count := count_of_nodup list nd scope
  have matchesBit (w : K.Class) : (maskOf list).testBit w.val = true ↔
      (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
      S.dominates K.classBank (K.classWire v) (K.classWire w) := by
    rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
    have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
      ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
    rw [one]
    exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
  change list.length = _
  rw [←count,K.count_class_predicate _ (fun w =>
    (S.Branch w ∧ w ≠ K.classWire v) ∧ S.dominates K.classBank (K.classWire v) w) matchesBit]
  congr 1
  ext w
  simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
    fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩

set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess ≤ cap) :
    pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true := by
  classical
  let b := full n ^^^ K.unbranchMask
  have bcount : countBits n b = (S.branchReps K.classBank).card := K.count_branch_mask
  have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch := S.branch_count_le_excess K.classBank_end_unique
  simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
  intro index hi
  let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
  let demand := members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  let peers := ((members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
  let extra := (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
    demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
  apply decide_eq_true
  change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
  have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
  have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
    obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex
    obtain ⟨hj',hit⟩ := members_mem.mp hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    let w : K.Class := ⟨j,hj'⟩
    refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
      (K.graph_bit v w).mp hit.1,?_⟩
    intro u hu dom
    obtain ⟨hu,huAdj⟩ := mem_filter.mp hu
    obtain ⟨hu,huBranch⟩ := mem_filter.mp hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    have amem : a.val ∈ demand := by
      apply members_mem.mpr
      refine ⟨a.isLt,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
    have fail := List.all_eq_true.mp yes a.val amem
    have success := (K.actual_possible_iff w a).mpr dom
    change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
    simp [success] at fail
  have extra_le : (if extra then (1 : Nat) else 0) ≤
      (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
    by_cases h : extra = true
    · simp [h,extra_necessary h]
    · simp [h]
  have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
    K.peer_count v b K.branch_mask_bit
  rw [bcount,K.demand_count v,peerEq]
  omega

set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n ≤ i) :
    K.unbranchMask.testBit i = false := by
  unfold unbranchMask
  rw [maskOf_bit,decide_eq_false_iff_not]
  intro h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  have lt := v.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_unique {v w r : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r))
    (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) {a b : K.Class}
    (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb

set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
    (outside : ∀ (v : K.Class) j, g.length ≤ j → arc g v.val j = false)
    (on : ∀ v w : K.Class, arc g v.val w.val = true → K.classAdj v w)
    (off : ∀ v w : K.Class, arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
    K.unbranchMask ∈ passingFast g z cap := by
  apply passingFast_of_cap _ _ _ payment
  · intro i h
    rw [width] at h
    exact K.unbranch_outside i h
  · rw [width,K.count_branch_mask]
    exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
  · intro p hp useP selected prior
    let v : K.Class := ⟨p,width ▸ hp⟩
    have vUn := (K.unbranch_mask_bit v).mp useP
    have idx (q : Nat) (hq : q ∈ selected) : q < n :=
      width ▸ (prior q hq).2.1
    let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
    have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
      (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
    have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
        (bUn : ¬ S.Branch (K.classWire b)) : pairConflict g z a.val b.val = false := by
      apply pairConflict_false (outside b)
      intro hab i j hi hj hai hbj
      let x : K.Class := ⟨i,width ▸ hi⟩
      let y : K.Class := ⟨j,width ▸ hj⟩
      have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
      refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
      intro eq
      have coincide : y = x := Fin.ext eq.symm
      rw [coincide] at hxy
      exact K.not_class_loop x hxy
    apply canAdd_of_relation
    · intro q hq
      exact conflict_mask_bit_false hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr
      intro hqr
      have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
        ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
      have earlier := (prior r hr).1
      omega

end Numbered

end Group4.Fanout

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def certificateCap : Nat := 5

def table : Nat := 9550709

def bitEdge (r c : Nat) : Bool := table.testBit (5*r+c)

def rowRange : List Nat := List.range 5

def colRange : List Nat := List.range 5

def range12 : List Nat := List.range 10

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 5 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (5+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  rowRange.flatMap (fun r => colRange.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (5+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def compatiblePair (left right : Nat × Nat) : Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2

def ready (lo span : Nat) (past future : Matching) : Prop :=
  (∀ a ∈ future, lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 5 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past, ∀ b ∈ future, compatiblePair a b

theorem matchingsFrom_complete (span lo : Nat) (past future : Matching)
    (valid : ready lo span past future) : past ++ future ∈ matchingsFrom span lo past := by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil => simp [matchingsFrom]
    | cons a tail =>
      have needs := valid.1 a (by simp)
      omega
  | succ span ih =>
    rcases future with _ | ⟨head, tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec := valid.1 head (by simp)
      have split := List.pairwise_cons.mp valid.2.1
      by_cases atHead : head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2, List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible := fun a m => valid.2.2 a m head (by simp)
        have good : matchingExtension past lo head.2 = true := by
          simp only [matchingExtension, Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩ := oldCompatible a m
          simpa [Bool.and_eq_true, ← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
        apply ih (lo+1) (past ++ [head]) tail
        refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h := valid.1 b (List.mem_cons_of_mem _ hb)
          have strict := (split.1 b hb).1
          exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old | hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl := List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h := valid.1 b mb
        have bottom : lo+1 ≤ b.1 := by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict := (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩

theorem allMatchings {pairs : Matching} (valid : ready 0 5 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 5 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 5+p.2) || (w == p.1 && v == 5+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 10) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 10) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 10) (hw : w < 10) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 5+p.2) ∨ (w = p.1 ∧ v = 5+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 10 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 5, ∃ c < 5, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (5+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (5+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩

theorem forcedGraph_length (m : Matching) (label : Bool) :
    (forcedGraph m label).length = (classes m).length := by
  simp [forcedGraph,arcMasks]

theorem forcedGraph_outside {m : Matching} (hm : m ∈ matchings) {label i j}
    (hi : i < (classes m).length) (hj : (classes m).length ≤ j) :
    (neighborhoods (forcedGraph m label) i).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨⟨a,b⟩, he, side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx : locate (classes m) (5+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
    have idx : locate (classes m) r < (classes m).length :=
      class_index_lt hm (by omega)
    rw [ea,x] at idx
    omega

theorem forcedGraph_scope {m : Matching} (hm : m ∈ matchings) {label i j}
    (on : (neighborhoods (forcedGraph m label) i).testBit j = true) :
    i < (classes m).length ∧ j < (classes m).length := by
  have hi : i < (classes m).length := by
    by_contra! h
    unfold neighborhoods at on
    have o := List.getD_eq_default (forcedGraph m label) 0 (n := i)
      (by simpa [forcedGraph_length] using h)
    rw [o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw [forcedGraph_outside hm hi hj] at on
  contradiction

section EndMatching

variable {α : Type}

noncomputable def mateInEnds (left : Fin 5 → α) (right : Fin 5 → α) (r : Fin 5) : Option (Fin 5) := by
  classical
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 5 → α) (right : Fin 5 → α) (r : Fin 5) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 5 → α) (right : Fin 5 → α) : Matching :=
  (List.finRange 5).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 5 → α} {right : Fin 5 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 5 → α} {right : Fin 5 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 5 → α} {right : Fin 5 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 5, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 5 → α} {right : Fin 5 → α} (inj : Function.Injective right)
    (r : Fin 5) (c : Fin 5) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩ := entry_sound hr
    have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
    have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r, by simp, ?_⟩
    simp [entryFromEnds, mate_complete inj h]

theorem matching_ready {left : Fin 5 → α} {right : Fin 5 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 5 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 5)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩ := entry_sound hp
    obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh : c' = c := Fin.ext same
    have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 5 → Fin N} {right : Fin 5 → Fin N}
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 5, r ≠ r' → ∃ c : Fin 5, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 5, c ≠ c' → ∃ r : Fin 5, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
  decide +kernel

include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
  intro r r' same
  by_contra ne
  obtain ⟨c, bad⟩ := rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)

include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
  intro c c' same
  by_contra ne
  obtain ⟨r, bad⟩ := cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r c']
  have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
  exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
    fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩

include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 5) (c : Fin 5) (eq : D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq

include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 5) (c c' : Fin 5)
    (eq : D.endWire (left r) = D.endWire (right c))
    (eq' : D.endWire (left r') = D.endWire (right c')) :
    bitEdge r.val c'.val = bitEdge r'.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c', ← agreesPairs r' c]
  have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
  have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
  exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
    fun h => a.mpr (S.adj_symm (b.mp h))⟩

include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 5 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)

include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 5) (c : Fin 5) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c

end EndMatching

structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
  wire : Fin 10 → Fin N
  wire_input : ∀ v, wire v ∈ D.input
  table_agreement : ∀ (r : Fin 5) (c : Fin 5),
    S.Adj (wire (Fin.castAdd 5 r)) (wire (Fin.natAdd 5 c)) ↔ bitEdge r.val c.val = true

namespace Realization

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

abbrev row (r : Fin 5) : Fin N := K.wire (Fin.castAdd 5 r)
abbrev col (c : Fin 5) : Fin N := K.wire (Fin.natAdd 5 c)

noncomputable def matching : Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)

theorem matching_ready : ready 0 5 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement

theorem matching_mem (r : Fin 5) (c : Fin 5) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c

theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement

theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement

theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready

private theorem row_of_raw (v : Fin 10) (hv : v.val < 5) :
    v = Fin.castAdd 5 (⟨v.val,hv⟩ : Fin 5) := Fin.ext rfl

private theorem col_of_raw (v : Fin 10) (hv : ¬ v.val < 5) :
    v = Fin.natAdd 5 (⟨v.val-5,by have := v.isLt; omega⟩ : Fin 5) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 10) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 5+p.2) ∨ (w.val = p.1 ∧ v.val = 5+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 5 <;> by_cases wR : w.val < 5
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 5 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-5,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-5),yes,inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-5,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-5),yes,inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 5 = w.val - 5 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 5 := ⟨p.1, by simpa using pr⟩
      let c : Fin 5 := ⟨p.2, pc⟩
      have same := (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1 : v = Fin.castAdd 5 r := Fin.ext rv
        have eq2 : w = Fin.natAdd 5 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1 : w = Fin.castAdd 5 r := Fin.ext wv
        have eq2 : v = Fin.natAdd 5 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm

theorem endpoints_class_eq (v w : Fin 10) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 10) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

noncomputable def classRaw (q : K.Class) : Fin 10 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩

theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2

theorem classRaw_end (v : Fin 10) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))

noncomputable def numbered : Numbered S (classes K.matching).length where
  classWire q := K.wire (K.classRaw q)
  classWire_raw q := K.wire_input (K.classRaw q)
  classWire_end_injective := by
    intro p q eq
    have same := (K.endpoints_class_eq _ _).mp eq
    have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

theorem class_adj_on_original (v w : Fin 10) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w) := by
  have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩

theorem graph_sample_bit (r : Fin 5) (c : Fin 5) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 5 r)).val).testBit
        (K.classIndex (Fin.natAdd 5 c)).val = bitEdge r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)

theorem forced_arc_correct {label : Bool} {v w : K.Class}
    (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
  obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
  let rr : Fin 5 := ⟨r,hr⟩
  let cc : Fin 5 := ⟨c,hc⟩
  have aidx : (K.classIndex (Fin.castAdd 5 rr)).val = a := ea
  have bidx : (K.classIndex (Fin.natAdd 5 cc)).val = b := eb
  have direct := K.graph_sample_bit rr cc
  rw [aidx,bidx] at direct
  have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
  rcases side with ⟨x,y⟩ | ⟨x,y⟩
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev, K.numbered.graph_bit, K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _

theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
  have width := forcedGraph_length K.matching true
  have htrue : ∀ a b, arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  have hfalse : ∀ a b, arc (forcedGraph K.matching false) a b = true →
      arc (complement K.numbered.actualGraph) a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction
  have payment := pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
    (K.numbered.actual_pays bound)
  apply K.numbered.passing_of_arcs width _ _ _ bound payment
  · intro v j hj
    rw [width] at hj
    exact forcedGraph_outside K.matching_listed v.isLt hj
  · intro v w h
    exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)

end Realization
open Group4.Finite
def family (m : Matching) : Bool :=
  decide (([(2, 0), (3, 3), (4, 1)] : Matching) ⊆ m ∨ ([(1, 2)] : Matching) ⊆ m ∨ ([(0, 1), (3, 2)] : Matching) ⊆ m ∨ ([(0, 3), (4, 2)] : Matching) ⊆ m)
def chunk0 : List Matching := [[], [(4, 1)], [(4, 2)], [(4, 4)], [(3, 2)], [(3, 2), (4, 4)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk0 : chunk0.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk6 : List Matching := [[(3, 3)], [(3, 3), (4, 1)], [(3, 4)], [(3, 4), (4, 2)], [(2, 0)], [(2, 0), (4, 1)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk6 : chunk6.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk12 : List Matching := [[(2, 0), (4, 2)], [(2, 0), (3, 2)], [(2, 0), (3, 3)], [(2, 0), (3, 3), (4, 1)], [(2, 4)], [(1, 2)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk12 : chunk12.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk18 : List Matching := [[(1, 2), (2, 0)], [(1, 2), (2, 4)], [(0, 1)], [(0, 1), (3, 2)], [(0, 1), (3, 4)], [(0, 1), (2, 0)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk18 : chunk18.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk24 : List Matching := [[(0, 1), (2, 0), (3, 2)], [(0, 1), (2, 4)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2), (2, 4)], [(0, 3)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk24 : chunk24.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk30 : List Matching := [[(0, 3), (4, 2)], [(0, 3), (4, 4)], [(0, 3), (2, 0)], [(0, 3), (2, 0), (4, 2)], [(0, 3), (2, 4)], [(0, 3), (1, 2)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk30 : chunk30.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunk36 : List Matching := [[(0, 3), (1, 2), (2, 0)], [(0, 3), (1, 2), (2, 4)]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hchunk36 : chunk36.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by decide +kernel
def chunks : List Matching := chunk0 ++ chunk6 ++ chunk12 ++ chunk18 ++ chunk24 ++ chunk30 ++ chunk36
set_option maxHeartbeats 0 in
private theorem listed_chunks : matchings = chunks := by decide +kernel
private theorem screen : chunks.all (fun m => family m || (passingFast (forcedGraph m true) (forcedGraph m false) certificateCap).isEmpty) = true := by simp only [chunks,List.all_append,Bool.and_self,hchunk0,hchunk6,hchunk12,hchunk18,hchunk24,hchunk30,hchunk36]
theorem Realization.family_of_cap {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (h : S.excess ≤ certificateCap) : family K.matching = true := by
  have listed := K.matching_listed
  rw [listed_chunks] at listed
  have pass := List.all_eq_true.mp screen K.matching listed
  have hit := K.forced_passing h
  cases hx : family K.matching
  · cases hp : passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) certificateCap with
    | nil => simp [hp] at hit
    | cons a as => simp [hx,hp] at pass
  · rfl

end Target
namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev Table (i j : Fin 5) : Bool := Nat.testBit 9550709 (5 * i.val + j.val)

private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 10 C}
    {w : Wire 10 C} : w ∈ (toOrdered 10 C mono binary).input ↔ w.val < 10 := by
  change w ∈ univ.filter (fun x : Wire 10 C => x.val < 10) ↔ _
  simp

theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 10 C}
    (v : Fin 10) : inputLift C v ∈ (toOrdered 10 C mono binary).input :=
  raw_iff.mpr v.isLt

def targetWord : BitVec 25 := 9550709

def roots : List (BitVec 25) :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def atSample (p : Fin 25) (i : Fin 10) : Bool :=
  decide (i.val = p.val / 5 ∨ i.val = 5 + p.val % 5)

private def sample (r c : Fin 5) : Fin 25 :=
  ⟨5*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 5),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel

private theorem filters_at : ∀ (r c : Fin 5), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

theorem rootsRead : ∀ p : Fin 25,
    roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel

private theorem sampleHits (p : Fin 25) : ∃ (r c : Fin 5), sample r c = p := by
  let r : Fin 5 := ⟨p.val / 5,by omega⟩
  let c : Fin 5 := ⟨p.val % 5,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 5*(p.val/5)+p.val % 5 = p.val
  omega

theorem exactSamples {C : Circuit} :
    Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

end Target
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout
namespace OrderedCircuit
open Finset Relation
variable {N : Nat} {D : OrderedCircuit N}

theorem path_to_input_eq {x w : Fin N} (hw : w ∈ D.input) (p : D.orPath x w) : x = w := by
  cases p with
  | refl => rfl
  | tail _ st =>
    have mem := D.successor_parent st
    rw [D.inputParents _ hw] at mem
    exact False.elim (Finset.notMem_empty _ mem)

theorem first_of_twins {x y : Fin N} (hy : y ∈ D.input) (ne : x ≠ y)
    (eq : D.endWire x = D.endWire y) : ∃ w, D.orStep y w := by
  rcases (D.end_spec y).1.cases_head with endEq | ⟨w,hw,_⟩
  · have path := (D.end_spec x).1
    rw [eq, ← endEq] at path
    exact False.elim (ne (path_to_input_eq hy path))
  · exact ⟨w,hw⟩

theorem saved_gates {I : Type*} [Fintype I] (x y : I → Fin N)
    (hy : ∀ i, y i ∈ D.input) (diff : ∀ i, x i ≠ y i)
    (eq : ∀ i, D.endWire (x i) = D.endWire (y i))
    (distinct : Function.Injective (fun i => D.endWire (y i))) :
    ∃ g : I ↪ Fin N, ∀ i, D.orStep (y i) (g i) ∧ g i ∉ D.input := by
  classical
  choose g hg using fun i => first_of_twins (hy i) (diff i) (eq i)
  have inj : Function.Injective g := by
    intro i j same
    apply distinct
    apply D.paths_join_at_end (w := g j)
    · rw [← same]
      exact .single (hg i)
    · exact .single (hg j)
  refine ⟨⟨g,inj⟩, fun i => ⟨hg i,?_⟩⟩
  intro input
  change g i ∈ D.input at input
  have mem := D.successor_parent (hg i)
  rw [D.inputParents _ input] at mem
  exact Finset.notMem_empty _ mem

theorem pair_redirect (S : D.Sparse) {x y x' y' : Fin N}
    (hx : x ∈ D.input) (hx' : x' ∈ D.input) (hy : y ∈ D.input) (hy' : y' ∈ D.input)
    (ex : D.endWire x = D.endWire x') (ey : D.endWire y = D.endWire y') :
    D.value {x,y} S.output = D.value {x',y'} S.output := by
  apply Bool.eq_iff_iff.mpr
  change S.Adj x y ↔ S.Adj x' y'
  exact (S.same_end_twins hx hx' ex y).trans
    ((Iff.intro (fun h => S.adj_symm h) (fun h => S.adj_symm h)).trans
    ((S.same_end_twins hy hy' ey x').trans
    (Iff.intro (fun h => S.adj_symm h) (fun h => S.adj_symm h))))

end OrderedCircuit
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout
namespace OrderedCircuit
open Finset
variable {N : Nat} {D : OrderedCircuit N} {U : Type} [Fintype U] [DecidableEq U]

def sampleWord (P : U → Finset (Fin N)) (w : Fin N) : Finset U :=
  univ.filter fun u => D.value (P u) w

def combine (form : Bool) (a b : Finset U) : Finset U := if form then a ∪ b else a ∩ b

theorem sample_gate (P : U → Finset (Fin N)) {w a b : Fin N} (hw : w ∉ D.input)
    (par : D.parents w = {a,b}) : sampleWord (D:=D) P w =
    combine (D.isOr w) (sampleWord (D:=D) P a) (sampleWord (D:=D) P b) := by
  ext u
  cases form : D.isOr w <;> simp [sampleWord,combine,D.gateValue (P u) w hw,par,form]

inductive Program (initial : Finset (Finset U)) : Nat → Finset (Finset U) → Prop
  | nil : Program initial 0 initial
  | gate {k bank a b} (prior : Program initial k bank) (ha : a ∈ bank) (hb : b ∈ bank)
      (form : Bool) : Program initial (k+1) (insert (combine form a b) bank)

theorem Program.keeps {W B : Finset (Finset U)} {k} (h : Program W k B) : W ⊆ B := by
  induction h with
  | nil => exact Subset.rfl
  | gate _ _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem replay {P : U → Finset (Fin N)} (W : Finset (Finset U)) (saved : Finset (Fin N))
    (primary : ∀ w ∈ D.input, sampleWord (D:=D) P w ≠ ∅ → sampleWord (D:=D) P w ∈ W)
    (redundant : ∀ w ∈ saved, ∃ z ∈ D.parents w, sampleWord (D:=D) P z = ∅) :
    ∃ k B, Program W k B ∧ k ≤ (univ \ (D.input ∪ saved)).card ∧
      ∀ w, sampleWord (D:=D) P w ≠ ∅ → sampleWord (D:=D) P w ∈ B := by
  classical
  let V := sampleWord (D:=D) P
  let C := (univ : Finset (Fin N)) \ (D.input ∪ saved)
  have build (n : Nat) (bound : n ≤ N) :
      ∃ k B, Program W k B ∧ k ≤ (C.filter fun w => w.val < n).card ∧
        ∀ w : Fin N, w.val < n → V w ≠ ∅ → V w ∈ B := by
    induction n with
    | zero => exact ⟨0,W,.nil,Nat.zero_le _,fun w h => by omega⟩
    | succ n ih =>
      obtain ⟨k,B,prog,hk,prev⟩ := ih (by omega)
      let w : Fin N := ⟨n,by omega⟩
      have low : C.filter (fun v => v.val < n) ⊆ C.filter (fun v => v.val < n+1) :=
        by
          intro v h
          obtain ⟨hv,lt⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hv,by omega⟩
      have same (val : V w ≠ ∅ → V w ∈ B) :
          ∃ k B, Program W k B ∧ k ≤ (C.filter fun w => w.val < n+1).card ∧
            ∀ v : Fin N, v.val < n+1 → V v ≠ ∅ → V v ∈ B := by
        refine ⟨k,B,prog,hk.trans (card_le_card low),?_⟩
        intro v hv nz
        by_cases e : v.val = n
        · have h : v=w := Fin.ext e
          exact h ▸ val (h ▸ nz)
        · exact prev v (by omega) nz
      by_cases inp : w ∈ D.input
      · apply same
        intro nz
        have base : V w ∈ W := primary w inp nz
        exact prog.keeps base
      by_cases none : V w = ∅
      · exact same (fun h => (h none).elim)
      obtain ⟨a,b,ne,par⟩ := Finset.card_eq_two.mp (D.parentsCard w inp)
      have ha : a ∈ D.parents w := by simp [par]
      have hb : b ∈ D.parents w := by simp [par]
      have va := prev a (D.earlier ha) 
      have vb := prev b (D.earlier hb) 
      have val : V w = combine (D.isOr w) (V a) (V b) := sample_gate P inp par
      by_cases za : V a = ∅
      · apply same
        intro nz
        cases form : D.isOr w <;> simp [form,combine,za] at val
        · contradiction
        · rw [val]; exact vb (val ▸ nz)
      by_cases zb : V b = ∅
      · apply same
        intro nz
        cases form : D.isOr w <;> simp [form,combine,zb] at val
        · contradiction
        · rw [val]; exact va (val ▸ nz)
      have ns : w ∉ saved := by
        intro h
        obtain ⟨z,hz,zero⟩ := redundant w h
        simp [par] at hz
        rcases hz with rfl | rfl
        · exact za zero
        · exact zb zero
      have hcw : w ∈ C := by simp [C,inp,ns]
      have fresh : w ∉ C.filter (fun v => v.val < n) := by simp [w]
      have sub : insert w (C.filter fun v => v.val < n) ⊆ C.filter (fun v => v.val < n+1) :=
        insert_subset (by simp [hcw,w]) low
      have len := card_le_card sub
      rw [card_insert_of_notMem fresh] at len
      refine ⟨k+1,insert (V w) B,?_,by omega,?_⟩
      · rw [val]; exact .gate prog (va za) (vb zb) _
      · intro v hv nz
        by_cases e : v.val = n
        · have h : v=w := Fin.ext e
          simp [h]
        · exact mem_insert_of_mem (prev v (by omega) nz)
  obtain ⟨k,B,p,hk,all⟩ := build N le_rfl
  exact ⟨k,B,p,hk.trans (card_le_card (filter_subset _ _)),fun w => all w w.isLt⟩
end OrderedCircuit
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout
namespace OrderedCircuit
open Finset
variable {N : Nat} {D : OrderedCircuit N}
abbrev Cell := Fin 5 × Fin 5
abbrev row (r : Fin 5) : Fin 10 := Fin.castAdd 5 r
abbrev col (c : Fin 5) : Fin 10 := Fin.natAdd 5 c

def quotientWord (f : Fin 5 → Fin 10) (j : Fin 10) : Finset Cell :=
  univ.filter fun u => j = row u.1 ∨ j = f u.2

def quotientBank (f : Fin 5 → Fin 10) : Finset (Finset Cell) :=
  (univ.image (quotientWord f)).erase ∅

theorem quotient_program {I : Type} [Fintype I] (S : D.Sparse)
    (wire : Fin 10 ↪ Fin N) (raw : ∀ j, wire j ∈ D.input)
    (f : Fin 5 → Fin 10) (deleted : I → Fin 5)
    (ends : ∀ c, D.endWire (wire (col c)) = D.endWire (wire (f c)))
    (different : ∀ i, f (deleted i) ≠ col (deleted i))
    (absent : ∀ i c, f c ≠ col (deleted i))
    (distinct : Function.Injective (fun i => D.endWire (wire (col (deleted i)))))
    (target : Finset Cell) (nonzero : target.Nonempty)
    (rep : ∀ u : Cell, D.value {wire (row u.1),wire (col u.2)} S.output = decide (u ∈ target)) :
    ∃ k B, Program (quotientBank f) k B ∧ target ∈ B ∧
      k + Fintype.card I ≤ N - D.input.card := by
  classical
  let P := fun u : Cell => ({wire (row u.1),wire (f u.2)} : Finset (Fin N))
  have src (j : Fin 10) : sampleWord (D:=D) P (wire j) = quotientWord f j := by
    ext u
    simp [sampleWord,D.inputValue _ _ (raw j),P,quotientWord]
  have primary (w : Fin N) (hw : w ∈ D.input) (nz : sampleWord (D:=D) P w ≠ ∅) :
      sampleWord (D:=D) P w ∈ quotientBank f := by
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr nz
    have hits : w = wire (row u.1) ∨ w = wire (f u.2) := by
      simpa [sampleWord,D.inputValue _ _ hw,P] using hu
    rcases hits with h | h
    · rw [h, src] at nz ⊢
      exact mem_erase.mpr ⟨nz,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
    · rw [h, src] at nz ⊢
      exact mem_erase.mpr ⟨nz,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  obtain ⟨g,ginfo⟩ := saved_gates (D:=D)
    (fun i => wire (f (deleted i))) (fun i => wire (col (deleted i)))
    (fun _ => raw _) (fun i h => different i (wire.injective h))
    (fun i => (ends (deleted i)).symm) distinct
  let saved := univ.map g
  have redundant (w : Fin N) (hw : w ∈ saved) :
      ∃ z ∈ D.parents w, sampleWord (D:=D) P z = ∅ := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    refine ⟨_,D.successor_parent (ginfo i).1,?_⟩
    rw [src]
    apply eq_empty_iff_forall_notMem.mpr
    intro u h
    have h' : col (deleted i) = row u.1 ∨ col (deleted i) = f u.2 := (mem_filter.mp h).2
    rcases h' with bad | bad
    · have hv := congrArg Fin.val bad
      simp [Fin.val_natAdd,Fin.val_castAdd] at hv
      omega
    · exact absent i u.2 bad.symm
  obtain ⟨k,B,prog,budget,cover⟩ := replay (P:=P) _ saved primary redundant
  have out : sampleWord (D:=D) P S.output = target := by
    ext u
    have e := pair_redirect S (raw (row u.1)) (raw (row u.1)) (raw (col u.2))
      (raw (f u.2)) rfl (ends u.2)
    simp only [sampleWord,mem_filter,mem_univ,true_and]
    rw [← e,rep,decide_eq_true_eq]
  refine ⟨k,B,prog,?_,?_⟩
  · rw [← out]
    exact cover _ (out ▸ nonzero.ne_empty)
  · have dis : Disjoint D.input saved := by
      rw [Finset.disjoint_left]
      intro w hw hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      exact (ginfo i).2 hw
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis] at budget
    have sc : saved.card = Fintype.card I := by simp [saved]
    have bound := card_le_card (s:=D.input ∪ saved) (t:=univ) (subset_univ _)
    rw [card_union_of_disjoint dis,sc] at bound
    simp only [card_univ,Fintype.card_fin,sc] at bound budget
    omega
end OrderedCircuit
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout
namespace OrderedCircuit
open Finset
variable {N : Nat} {D : OrderedCircuit N}

def matchedRow (m : List (Nat × Nat)) (c : Fin 5) : Option (Fin 5) :=
  (List.finRange 5).find? (fun r => decide ((r.val,c.val) ∈ m))

def matchedLabel (m : List (Nat × Nat)) (c : Fin 5) : Fin 10 :=
  (matchedRow m c).elim (col c) row

def matchedCols (m : List (Nat × Nat)) : Finset (Fin 5) :=
  univ.filter fun c => (matchedRow m c).isSome

private theorem row_ne_col (r c : Fin 5) : row r ≠ col c := by
  intro eq
  have hv := congrArg Fin.val eq
  simp [Fin.val_castAdd] at hv
  omega

theorem matched_program (S : D.Sparse) (wire : Fin 10 ↪ Fin N)
    (raw : ∀ j, wire j ∈ D.input) (m : List (Nat × Nat))
    (ends : ∀ (r c : Fin 5), (r.val,c.val) ∈ m →
      D.endWire (wire (row r)) = D.endWire (wire (col c)))
    (ce : Function.Injective (fun c => D.endWire (wire (col c))))
    (target : Finset Cell) (nonzero : target.Nonempty)
    (rep : ∀ u : Cell, D.value {wire (row u.1),wire (col u.2)} S.output = decide (u ∈ target)) :
    ∃ k B, Program (quotientBank (matchedLabel m)) k B ∧ target ∈ B ∧
      k + (matchedCols m).card ≤ N - D.input.card := by
  classical
  have present (i : ↥(matchedCols m)) : (matchedRow m i.val).isSome := (mem_filter.mp i.property).2
  obtain ⟨k,B,prog,z,bound⟩ := quotient_program S wire raw (matchedLabel m)
    (fun i : ↥(matchedCols m) => i.val) (by
      intro c
      cases h : matchedRow m c with
      | none => simp [matchedLabel,h]
      | some r =>
        have mem : (r.val,c.val) ∈ m := of_decide_eq_true (List.find?_some (p := fun q : Fin 5 => decide ((q.val,c.val) ∈ m)) h)
        simpa [matchedLabel,h] using (ends r c mem).symm) (by
      intro i
      have hi := present i
      cases h : matchedRow m i.val with
      | none => simp [h] at hi
      | some r => simpa [matchedLabel,h] using row_ne_col r i.val) (by
      intro i c
      cases h : matchedRow m c with
      | some r => simpa [matchedLabel,h] using row_ne_col r i.val
      | none =>
        intro eq
        have e : col c = col i.val := by simpa [matchedLabel,h] using eq
        have num := congrArg Fin.val e
        have ci : c = i.val := Fin.ext (by simpa using num)
        have hi := present i
        rw [← ci,h] at hi
        contradiction) (fun _ _ eq => Subtype.ext (ce eq)) target nonzero rep
  exact ⟨k,B,prog,z,by simpa using bound⟩
end OrderedCircuit
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit
open Finset
open PEqualNP.Outside.V_meta_124337__k17_aux

def packAt (A : Finset Cell) : List Cell → Nat
  | [] => 0
  | c :: cs => Nat.bit (decide (c ∈ A)) (packAt A cs)

def cells : List Cell := (List.finRange 5).flatMap fun r => (List.finRange 5).map (r,·)

def pack (A : Finset Cell) : Nat := packAt A cells

theorem pack_op (d : Bool) (a b : Finset Cell) : pack (combine d a b) = op d (pack a) (pack b) := by
  unfold pack
  generalize cells = xs
  induction xs with
  | nil => cases d <;> simp [packAt,op]
  | cons i xs ih =>
    cases d <;> simp_all [combine,packAt,op,Nat.land_bit,Nat.lor_bit]

def packedBank (m : List (Nat × Nat)) : Finset Nat := (quotientBank (matchedLabel m)).image pack

theorem Program.prepend {W B : Finset (Finset Cell)} {k : Nat} (prog : Program W k B)
    {mask target : Nat} : ∀ q, Sol Z0 mask target q (pack '' (B : Set (Finset Cell))) →
      Sol Z0 mask target (q+k) (pack '' (W : Set (Finset Cell))) := by
  induction prog with
  | nil => intro q h; simpa using h
  | @gate k B a b prior ha hb d ih =>
    intro q tail
    have cond : Al Z0 d (pack a) (pack b) := inl rfl
    have body : Sol Z0 mask target (q+1) (pack '' (B : Set (Finset Cell))) := by
      apply Sol.bi (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) cond
      simpa [Finset.coe_insert,Set.image_insert_eq,pack_op] using tail
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih _ body

def targetCells : Finset Cell := univ.filter fun p => Nat.testBit 9550709 (5*p.1.val+p.2.val)

theorem packed_target : pack targetCells = 9550709 := by decide +kernel

theorem numeric_quotient {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (wire : Fin 10 ↪ Fin N)
    (raw : ∀ j, wire j ∈ D.input) (m : List (Nat × Nat))
    (ends : ∀ (r c : Fin 5), (r.val,c.val) ∈ m →
      D.endWire (wire (row r)) = D.endWire (wire (col c)))
    (ce : Function.Injective (fun c => D.endWire (wire (col c))))
    (rep : ∀ u : Cell, D.value {wire (row u.1),wire (col u.2)} S.output = decide (u ∈ targetCells))
    (cap : N - D.input.card ≤ 14) :
    Sol Z0 33554431 9550709 (14-(matchedCols m).card) (C 33554431 (packedBank m : Set Nat)) := by
  have nz : targetCells.Nonempty := by decide +kernel
  obtain ⟨k,B,prog,z,bound⟩ := matched_program S wire raw m ends ce _ nz rep
  have tz : 9550709 ∈ pack '' (B : Set (Finset Cell)) := ⟨targetCells,z,packed_target⟩
  have start := prog.prepend 0 (Sol.done (m:=33554431) (R:=Z0) tz)
  apply start.mono (by omega)
  intro a ha
  exact inl (Finset.mem_image.mpr ha)
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem bank_15 : packedBank [(2,0),(3,3),(4,1)] = ([31, 992, 1113121, 9412872, 32573506, 4329604, 17318416] : List Nat).toFinset ∧
    14 - (matchedCols [(2,0),(3,3),(4,1)]).card = 11 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem bank_17 : packedBank [(1,2)] = ([31, 4330468, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] : List Nat).toFinset ∧
    14 - (matchedCols [(1,2)]).card = 13 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem bank_21 : packedBank [(0,1),(3,2)] = ([2164831, 992, 31744, 5214340, 32505856, 1082401, 8659208, 17318416] : List Nat).toFinset ∧
    14 - (matchedCols [(0,1),(3,2)]).card = 12 := by decide +kernel
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit
namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target
open Group4.Fanout Group4.Fanout.OrderedCircuit Group4.Finite Finset
open PEqualNP.Outside.V_meta_124337__k17_aux

def q15 : Matching := [(2,0),(3,3),(4,1)]
def q17 : Matching := [(1,2)]
def q21 : Matching := [(0,1),(3,2)]
def q30 : Matching := [(0,3),(4,2)]
def prohibited (m : Matching) :=
  ¬ Sol Z0 33554431 9550709 (14-(matchedCols m).card) (C 33554431 (packedBank m : Set Nat))

private def pr : Fin 5 → Fin 5 := ![0,1,2,4,3]
private def pc : Fin 5 → Fin 5 := ![0,3,2,1,4]
private def pm : Fin 10 ↪ Fin 10 := ⟨![0,1,2,4,3,5,8,7,6,9],by decide +kernel⟩
private theorem pmr : ∀ r, pm (OrderedCircuit.row r) = OrderedCircuit.row (pr r) := by decide +kernel
private theorem pmc : ∀ c, pm (OrderedCircuit.col c) = OrderedCircuit.col (pc c) := by decide +kernel
private theorem symTable : ∀ (r c : Fin 5), bitEdge (pr r).val (pc c).val = bitEdge r.val c.val :=
  by decide +kernel
private theorem sampleTarget : ∀ u : Cell, bitEdge u.1.val u.2.val = decide (u ∈ targetCells) :=
  by decide +kernel
private theorem sym21 : ∀ (r c : Fin 5), (r.val,c.val) ∈ q21 → ((pr r).val,(pc c).val) ∈ q30 :=
  by decide +kernel

theorem Realization.no_small {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (inj : Function.Injective K.wire) (hc : S.excess ≤ certificateCap)
    (size : N - D.input.card ≤ 14) (x15 : prohibited q15) (x17 : prohibited q17)
    (x21 : prohibited q21) : False := by
  let wire : Fin 10 ↪ Fin N := ⟨K.wire,inj⟩
  have rep (r c : Fin 5) : D.value {K.row r,K.col c} S.output = bitEdge r.val c.val :=
    Bool.eq_iff_iff.mpr (K.table_agreement r c)
  have general (m : Matching) (sub : m ⊆ K.matching) : ¬ prohibited m := by
    intro no
    apply no
    apply numeric_quotient S wire K.wire_input m ?_ K.endpoints_cols_injective ?_ size
    · intro r c h
      exact (K.matching_mem r c).mp (sub h)
    · intro u
      exact (rep u.1 u.2).trans (sampleTarget u)
  have fam := K.family_of_cap hc
  change decide (q15 ⊆ K.matching ∨ q17 ⊆ K.matching ∨ q21 ⊆ K.matching ∨ q30 ⊆ K.matching) = true at fam
  rcases of_decide_eq_true fam with h|h|h|h
  · exact general _ h x15
  · exact general _ h x17
  · exact general _ h x21
  · apply x21
    apply numeric_quotient S (pm.trans wire) (fun j => K.wire_input (pm j)) q21 ?_ ?_ ?_ size
    · intro r c hp
      change D.endWire (K.wire (pm (OrderedCircuit.row r))) = D.endWire (K.wire (pm (OrderedCircuit.col c)))
      rw [pmr,pmc]
      exact (K.matching_mem (pr r) (pc c)).mp (h (sym21 r c hp))
    · intro c c' e
      change D.endWire (K.wire (pm (OrderedCircuit.col c))) =
        D.endWire (K.wire (pm (OrderedCircuit.col c'))) at e
      rw [pmc,pmc] at e
      exact (show Function.Injective pc by decide +kernel) (K.endpoints_cols_injective e)
    · intro u
      change D.value {K.wire (pm (OrderedCircuit.row u.1)), K.wire (pm (OrderedCircuit.col u.2))} S.output = _
      rw [pmr,pmc]
      exact (rep (pr u.1) (pc u.2)).trans ((symTable u.1 u.2).trans (sampleTarget u))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Group4.Fanout.OrderedBridge

end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target

namespace PEqualNP.Outside.V_meta_124337__k17_aux
private theorem cutSave {m t q : Nat} {S : Set Nat} (h : Sol Z0 m t q S) (u n : Nat)
    (ut : t ≠ u) (zero : u &&& n = 0) (base : 0 ∈ S) :
    Sol Z0 m t q (S \ {u}) ∨ ∃ j < q, Sol Z0 n (t &&& n) j ((fun x => x &&& n) '' S) := by
  induction h with
  | done mem => exact inl (.done ⟨mem,ut⟩)
  | @bi q S d a b ha hb _ tail ih =>
    by_cases hit : a = u ∨ b = u
    · right
      refine ⟨q,by omega,(cutMap (n:=n) tail).mono le_rfl ?_⟩
      rw [Set.image_insert_eq,r7]
      apply Set.insert_subset_iff.mpr
      refine ⟨?_,Set.Subset.rfl⟩
      have z : 0 ∈ (fun x => x &&& n) '' S := ⟨0,base,by simp⟩
      rcases hit with rfl | rfl <;> cases d <;> simp [op,zero]
      all_goals first | exact z | exact ⟨_,ha,rfl⟩ | exact ⟨_,hb,rfl⟩
    · have aok : a ≠ u := fun e => hit (inl e)
      have bok : b ≠ u := fun e => hit (inr e)
      rcases ih (Set.mem_insert_of_mem _ base) with skip | ⟨j,bnd,run⟩
      · left
        apply Sol.bi (S:=S \ {u}) (d:=d) (a:=a) (b:=b) ⟨ha,aok⟩ ⟨hb,bok⟩ (E5 _ _ _)
        apply skip.mono le_rfl
        intro v hv
        rcases hv.1 with e | h
        · exact inl e
        · exact inr ⟨h,hv.2⟩
      · right
        refine ⟨j+1,by omega,Sol.bi (d:=d) (a:=a &&& n) (b:=b &&& n)
          ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (E5 _ _ _) ?_⟩
        simpa [Set.image_insert_eq,r7] using run

private theorem orderSol {m t q p n : Nat} {S : Set Nat} (h : Sol Z0 m t q S)
    (ord : ∀ v ∈ S, v.testBit p = true → v.testBit n = true) :
    t.testBit p = true → t.testBit n = true := by
  induction h with
  | done mem => exact ord _ mem
  | @bi q S d a b ha hb _ _ ih =>
    apply ih
    intro v hv
    rcases hv with rfl | h
    · have oa := ord _ ha
      have ob := ord _ hb
      cases d <;> simp [op,Nat.testBit_and,Nat.testBit_or] <;> tauto
    · exact ord _ h

private theorem liftOne {m n u p z L : Nat} (sub : n &&& m = n) (zero : u &&& n = 0)
    (ut : T &&& m ≠ u) (pos : (T &&& m).testBit p = true) (neg : (T &&& m).testBit z = false)
    (maskOrd : m.testBit p = true → m.testBit z = true)
    (prior : rawP.all (fun w => decide (w &&& m ≠ u →
      (w &&& m).testBit p = true → (w &&& m).testBit z = true)) = true)
    (child : Imp n L) (nz : T &&& m ≠ 0) (nm : T &&& m ≠ m) : Imp m (L+1) := by
  refine ⟨nz,nm,?_⟩
  intro q small h
  have base : 0 ∈ C m (WZ m) := inr (inl rfl)
  rcases cutSave h u n ut zero base with skip | ⟨j,lt,run⟩
  · have ord (v : Nat) (h : v ∈ C m (WZ m) \ {u}) :
        v.testBit p = true → v.testBit z = true := by
      have ne : v ≠ u := h.2
      rcases h.1 with ⟨w,hw,rfl⟩ | (rfl | rfl)
      · exact (of_decide_eq_true (List.all_eq_true.mp prior w hw)) ne
      · simp
      · exact maskOrd
    exact Bool.false_ne_true (neg.symm.trans (orderSol skip ord pos))
  · have cut (v : Nat) : (v &&& m) &&& n = v &&& n := by
      rw [Nat.and_assoc,Nat.and_comm m n,sub]
    rw [cut T] at run
    apply child.2.2 j (by omega) (run.mono le_rfl ?_)
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with ⟨w,hw,rfl⟩ | (rfl | rfl)
    · exact inl ⟨w,hw,(cut w).symm⟩
    · exact inr (inl (by simp))
    · exact inr (inr ((Nat.and_comm _ _).trans sub))
theorem full_of_core (small : Imp 0xbc0befbef 15) : Imp FULL 17 := by
  have middle : Imp 0xfc0ffffff 16 :=
    liftOne (u:=0x400410410) (p:=16) (z:=12) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) small (by decide) (by decide)
  exact liftOne (u:=0x3f000000) (p:=24) (z:=12) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) middle (by decide) (by decide)
end PEqualNP.Outside.V_meta_124337__k17_aux

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit
open Finset Relation
variable {N : Nat} (D : OrderedCircuit N)
def arc (x y : Fin N) : Prop := x ∈ D.parents y
abbrev walk (x y : Fin N) := ReflTransGen D.arc x y
theorem walk_le {x y : Fin N} (h : D.walk x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (D.earlier h).le
theorem outsideValue (x z : Fin N) : ∀ w, ¬ D.walk x w → D.value {x,z} w = D.value {z} w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro no
    by_cases hw : w ∈ D.input
    · have ne : w ≠ x := fun eq => no (eq ▸ .refl)
      simp [D.inputValue _ _ hw,ne]
    · apply D.gate_congr hw
      intro p hp
      exact ih p (D.earlier hp) (fun e => no (e.tail hp))
theorem needed {o x z : Fin N} (yes : D.value {x,z} o = true)
    (no : D.value {z} o = false) : D.walk x o := by
  by_contra h
  exact Bool.false_ne_true ((no.symm.trans (D.outsideValue x z o h).symm).trans yes)

noncomputable def cone (o : Fin N) : Finset (Fin N) := by
  classical exact univ.filter (fun v => D.walk v o)
theorem cone_mem (o v : Fin N) : v ∈ D.cone o ↔ D.walk v o := by classical simp [cone]
noncomputable abbrev ix (o : Fin N) := (D.cone o).orderIsoOfFin rfl
noncomputable def fwd (o : Fin N) : Fin (D.cone o).card ↪ Fin N :=
  (D.ix o).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
noncomputable def back (o : Fin N) (x : Fin N) (h : D.walk x o) : Fin (D.cone o).card :=
  (D.ix o).symm ⟨x,(D.cone_mem _ _).mpr h⟩
theorem fwd_back (o x : Fin N) (h : D.walk x o) : D.fwd o (D.back o x h) = x :=
  congrArg Subtype.val ((D.ix o).apply_symm_apply _)
theorem fwd_walk {o} (w : Fin (D.cone o).card) : D.walk (D.fwd o w) o :=
  (D.cone_mem _ _).mp ((D.ix o) w).property
theorem parent_walk {o} {w : Fin (D.cone o).card} {v} (hv : v ∈ D.parents (D.fwd o w)) :
    D.walk v o := (D.fwd_walk w).head hv
noncomputable def subParents {o} (w : Fin (D.cone o).card) : Finset (Fin (D.cone o).card) :=
  univ.filter fun p => D.fwd o p ∈ D.parents (D.fwd o w)
theorem mem_sub {o} (v w : Fin (D.cone o).card) :
    v ∈ D.subParents w ↔ D.fwd o v ∈ D.parents (D.fwd o w) := by simp [subParents]
theorem image_parents {o} (w : Fin (D.cone o).card) :
    (D.subParents w).map (D.fwd o) = D.parents (D.fwd o w) := by
  ext v
  constructor
  · rintro hp
    obtain ⟨p,hm,rfl⟩ := mem_map.mp hp
    exact (D.mem_sub _ _).mp hm
  · intro hv
    have back := D.fwd_back o v (D.parent_walk hv)
    refine mem_map.mpr ⟨_,(D.mem_sub _ _).mpr ?_,back⟩
    rw [back]
    exact hv

noncomputable def sub (o : Fin N) : OrderedCircuit (D.cone o).card where
  input := univ.filter (fun v => D.fwd o v ∈ D.input)
  parents := D.subParents
  isOr := fun v => D.isOr (D.fwd o v)
  inputParents := by
    intro w hw
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have e := D.inputParents _ (mem_filter.mp hw).2
    have h := (D.mem_sub _ _).mp hv
    simp [e] at h
  parentsCard := by
    intro w hw
    have old : D.fwd o w ∉ D.input := fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [← card_map (D.fwd o),D.image_parents,D.parentsCard _ old]
  earlier := by
    intro v w hw
    apply (D.ix o).lt_iff_lt.mp
    exact D.earlier ((D.mem_sub _ _).mp hw)
  value := fun p v => D.value (p.map (D.fwd o)) (D.fwd o v)
  inputValue := by
    intro p w hw
    rw [D.inputValue _ _ (mem_filter.mp hw).2]
    simp
  gateValue := by
    intro p w hw
    have old : D.fwd o w ∉ D.input := fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [D.gateValue _ _ old,← D.image_parents w]
    simp

noncomputable def trimSparse (o : Fin N) (neg : ∀ w ∈ D.input, D.value {w} o = false) :
    (D.sub o).Sparse where
  output := D.back o o .refl
  outputNoUsers := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := (D.sub o).mem_users.mp hw
    have lt := D.earlier ((D.mem_sub _ _).mp h)
    rw [D.fwd_back] at lt
    exact (not_lt_of_ge (D.walk_le (D.fwd_walk w))) lt
  everyWireUsed := by
    intro w ne
    apply card_pos.mpr
    have path := D.fwd_walk w
    rcases path.cases_head with e | ⟨z,h,tail⟩
    · exact (ne ((D.fwd o).injective (e.trans (D.fwd_back _ _ _).symm))).elim
    · refine ⟨D.back o z tail,(D.sub o).mem_users.mpr ((D.mem_sub _ _).mpr ?_)⟩
      rw [D.fwd_back]
      exact h
  singletonFalse := by
    intro v hv
    change D.value (({v} : Finset _).map _) (D.fwd o (D.back o o _)) = false
    rw [D.fwd_back,map_singleton]
    exact neg _ (mem_filter.mp hv).2
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit

namespace PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Group4.Fanout Group4.Fanout.OrderedBridge Finset

private theorem coneLower (x15 : prohibited q15) (x17 : prohibited q17) (x21 : prohibited q21)
    {C : Circuit} (mono : Monotone2 C) (bin : earlierBinary 10 C) (ho : C.output < 10+C.size)
    (answer : Represents Table C) : 15 ≤ C.size := by
  by_contra! small
  let D := toOrdered 10 C mono bin
  let o : Fin (10+C.size) := ⟨C.output,ho⟩
  have neg : ∀ v ∈ D.input, D.value {v} o = false :=
    output_singleton_false mono bin ho answer (by decide +kernel) (by decide +kernel)
  have rep (r c : Fin 5) : D.value {rowLift C r,colLift C c} o = Table r c :=
    (output_on_pair mono bin ho r c).trans (answer r c)
  have witness : ∀ v : Fin 10, ∃ (r c : Fin 5), Table r c = true ∧
      (v = OrderedCircuit.row r ∨ v = OrderedCircuit.col c) := by decide +kernel
  have needed (v : Fin 10) : D.walk (inputLift C v) o := by
    obtain ⟨r,c,on,h⟩ := witness v
    have yes := (rep r c).trans on
    rcases h with rfl | rfl
    · exact D.needed yes (neg _ (lifted_input _))
    · rw [pair_comm] at yes
      exact D.needed yes (neg _ (lifted_input _))
  let wire : Fin 10 ↪ Fin (D.cone o).card := {
    toFun := fun i => D.back o (inputLift C i) (needed i)
    inj' := by
      intro i j h
      have e := congrArg (D.fwd o) h
      simp only [D.fwd_back] at e
      exact Fin.ext (congrArg (fun p : Fin (10+C.size) => p.val) e)
  }
  have fw (i : Fin 10) : D.fwd o (wire i) = inputLift C i := D.fwd_back _ _ (needed i)
  let S := D.trimSparse o neg
  have raw (v : Fin 10) : wire v ∈ (D.sub o).input := by
    change wire v ∈ univ.filter _
    exact mem_filter.mpr ⟨mem_univ _,(fw v) ▸ lifted_input v⟩
  let K : Realization S := {
    wire := wire
    wire_input := raw
    table_agreement := by
      intro r c
      change D.value (({wire (OrderedCircuit.row r),wire (OrderedCircuit.col c)} : Finset _).map _) (D.fwd o (D.back o o .refl)) = true ↔ _
      rw [D.fwd_back,map_insert,map_singleton,fw,fw]
      exact (rep r c) ▸ Iff.rfl
  }
  have ten : 10 ≤ (D.sub o).input.card := by
    have sub : (univ : Finset (Fin 10)).map wire ⊆ (D.sub o).input := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact raw i
    simpa using card_le_card sub
  have total : (D.cone o).card ≤ 10+C.size := by
    simpa using card_le_card (subset_univ (D.cone o))
  have positive : 0 < (D.cone o).card := Finset.card_pos.mpr ⟨o,(D.cone_mem _ _).mpr .refl⟩
  have balance := S.excess_count positive
  apply K.no_small wire.injective ?_ ?_ x15 x17 x21
  · unfold certificateCap
    omega
  · omega
theorem lowerBuiltCone (x15 : prohibited q15) (x17 : prohibited q17) (x21 : prohibited q21)
    {k : Nat} {ys : List (BitVec 25)} (built : Group4.Sized.Built roots k ys)
    (avail : Group4.Sized.Available ys targetWord) : 15 ≤ k := by
  have hit := (avail.resolve_left (by decide : targetWord ≠ 0)).resolve_left
    (by decide : targetWord ≠ Group4.Sized.oneWord)
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hit
  obtain ⟨A,len,tab,mono,bin⟩ := Group4.Sized.realizeBuilt built
  let C : Circuit := ⟨A.gates,j⟩
  have hm : Monotone2 C := mono
  have rep : Group4.Sized.represents atSample targetWord C := by
    intro p
    have rr := Group4.Sized.wordRunBit A.gates p roots mono
    rw [tab,rootsRead p] at rr
    have val := congrArg (fun xs : List Bool => xs.getD j false) rr
    change (ys.map (Group4.Sized.readBit p.val)).getD j false = _ at val
    rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,he] at val
    exact val.symm
  have hl := Group4.Sized.builtLength built
  change ys.length = 10+k at hl
  have hc : C.size = k := len
  have hb : earlierBinary 10 C := bin
  have bound := coneLower x15 x17 x21 hm hb (by change j < 10+C.size; omega) (exactSamples.mp rep)
  omega
end PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target

namespace PEqualNP.Outside.V_meta_124337__k17_aux
open PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Sized
open PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target (roots targetWord lowerBuiltCone)

private def part5 (v : BitVec 36) (n : Nat) : BitVec 5 := v.extractLsb' (n+5) 1 ++ v.extractLsb' n 4
private def packBits (v : BitVec 36) : BitVec 25 := part5 v 30 ++ part5 v 18 ++ part5 v 12 ++ part5 v 6 ++ part5 v 0
private def pack15 (x : Nat) : BitVec 25 := packBits (BitVec.ofNat 36 x)

private theorem pack15_and (a b : Nat) : pack15 (a &&& b) = pack15 a &&& pack15 b := by
  unfold pack15
  rw [BitVec.ofNat_and]
  generalize BitVec.ofNat 36 a = x
  generalize BitVec.ofNat 36 b = y
  simp only [packBits,part5, BitVec.extractLsb'_and, ← BitVec.and_append]

private theorem pack15_or (a b : Nat) : pack15 (a ||| b) = pack15 a ||| pack15 b := by
  unfold pack15
  rw [BitVec.ofNat_or]
  generalize BitVec.ofNat 36 a = x
  generalize BitVec.ofNat 36 b = y
  simp only [packBits,part5, BitVec.extractLsb'_or, ← BitVec.or_append]

private theorem coreBuild {m t q : Nat} {S : Set Nat} (h : Sol Z0 m t q S) :
    ∀ {k ws}, Built roots k ws → (∀ x ∈ S, Available ws (pack15 x)) →
      ∃ j ≤ k + q, ∃ ys, Built roots j ys ∧ Available ys (pack15 t) := by
  induction h with
  | done mem =>
    intro k ws built avail
    exact ⟨k,by omega,ws,built,avail _ mem⟩
  | @bi q S d a b ha hb _ _ ih =>
    intro k ws built avail
    have step : Available ws (pack15 (op d a b)) ∨ BuildStep ws (pack15 (op d a b)) := by
      cases d
      · simpa only [op,Bool.cond_false,pack15_and] using available_and (avail a ha) (avail b hb)
      · simpa only [op,Bool.cond_true,pack15_or] using available_or (avail a ha) (avail b hb)
    by_cases old : Available ws (pack15 (op d a b))
    · obtain ⟨j,hj,ys,hy,ht⟩ := ih built (fun x hx => by
        rcases Set.mem_insert_iff.mp hx with rfl | hs
        · exact old
        · exact avail x hs)
      exact ⟨j,by omega,ys,hy,ht⟩
    · have next := Built.add built (step.resolve_left old) old
      obtain ⟨j,hj,ys,hy,ht⟩ := ih next (fun x hx => by
        rcases Set.mem_insert_iff.mp hx with rfl | hs
        · exact inr (inr (by simp))
        · exact available_append (avail x hs))
      exact ⟨j,by omega,ys,hy,ht⟩

theorem fanout_core15_cone (x15 : PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.prohibited PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.q15) (x17 : PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.prohibited PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.q17) (x21 : PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.prohibited PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target.q21) : Imp 0xbc0befbef 15 := by
  refine ⟨by decide,by decide,?_⟩
  intro q hq sol
  have avail : ∀ x ∈ C 0xbc0befbef (WZ 0xbc0befbef), Available roots (pack15 x) := by
    intro x hx
    rcases hx with ⟨w,hw,rfl⟩ | (rfl | rfl)
    · have base : rawP.all (fun w => pack15 (w &&& 0xbc0befbef) == 0 ||
          roots.contains (pack15 (w &&& 0xbc0befbef))) = true := by decide +kernel
      have e := List.all_eq_true.mp base w hw
      rcases (by simpa only [Bool.or_eq_true] using e : _ ∨ _) with zero | mem
      · exact inl (beq_iff_eq.mp zero)
      · exact inr (inr (List.contains_iff_mem.mp mem))
    · exact inl (by decide)
    · exact inr (inl (by decide))
  obtain ⟨j,hj,ys,built,ht⟩ := coreBuild sol Built.base avail
  have target : pack15 (T &&& 0xbc0befbef) = targetWord := by decide +kernel
  rw [target] at ht
  have low := lowerBuiltCone x15 x17 x21 built ht
  omega

end PEqualNP.Outside.V_meta_124337__k17_aux

namespace PEqualNP.Outside.V_meta_124337__k17_aux
open PEqualNP.Outside.V_meta_124337__k17_aux.Quotients PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Target
open PEqualNP.Outside.V_meta_124337__k17_aux.Fan.Group4.Fanout.OrderedCircuit
private theorem yes15 : prohibited q15 := by
  unfold prohibited q15
  rw [bank_15.1,bank_15.2]
  have eq : (Q15.words.toFinset : Set Nat) = {w | w ∈ Q15.words} :=
    Set.ext (fun _ => List.mem_toFinset)
  change ¬ Sol Z0 33554431 9550709 _ (C 33554431 (Q15.words.toFinset : Set Nat))
  rw [eq]
  exact Q15.excluded
private theorem yes21 : prohibited q21 := by
  unfold prohibited q21
  rw [bank_21.1,bank_21.2]
  have eq : (Q21.words.toFinset : Set Nat) = {w | w ∈ Q21.words} :=
    Set.ext (fun _ => List.mem_toFinset)
  change ¬ Sol Z0 33554431 9550709 _ (C 33554431 (Q21.words.toFinset : Set Nat))
  rw [eq]
  exact Q21.excluded
private theorem yes17 : prohibited q17 := by
  unfold prohibited q17
  rw [bank_17.1,bank_17.2]
  have eq : (Q17.words.toFinset : Set Nat) = {w | w ∈ Q17.words} :=
    Set.ext (fun _ => List.mem_toFinset)
  change ¬ Sol Z0 33554431 9550709 _ (C 33554431 (Q17.words.toFinset : Set Nat))
  rw [eq]
  exact Q17.excluded
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9748474597 (6 * i.val + j.val)) C →
    17 ≤ C.size := by
  intro C h1 _ h3
  by_contra hlt
  exact no_rep 16 (full_of_core (fanout_core15_cone yes15 yes17 yes21)) ⟨C, h1, by omega, h3⟩

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [24, 21]⟩, ⟨.or, [23, 25]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [26, 27]⟩], 28⟩

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9748474597 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124337__k17_aux

theorem PEqualNP.Outside.V_meta_124337__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9748474597 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9748474597 (6 * i.val + j.val)) C →
  17 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124337__k17_aux.upper, PEqualNP.Outside.V_meta_124337__k17_aux.lower⟩
